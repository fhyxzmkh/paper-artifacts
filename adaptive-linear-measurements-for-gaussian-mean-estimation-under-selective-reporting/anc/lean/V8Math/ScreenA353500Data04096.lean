import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows04096_04128 : List CellEndpoint := [
  ⟨4062503,4312049⟩,
  ⟨4062389,4311941⟩,
  ⟨4062276,4311833⟩,
  ⟨4062162,4311726⟩,
  ⟨4062048,4311618⟩,
  ⟨4061934,4311510⟩,
  ⟨4061820,4311402⟩,
  ⟨4061706,4311294⟩,
  ⟨4061593,4311187⟩,
  ⟨4061479,4311079⟩,
  ⟨4061365,4310971⟩,
  ⟨4061252,4310863⟩,
  ⟨4061138,4310756⟩,
  ⟨4061024,4310648⟩,
  ⟨4060911,4310541⟩,
  ⟨4060797,4310433⟩,
  ⟨4060684,4310325⟩,
  ⟨4060570,4310218⟩,
  ⟨4060457,4310110⟩,
  ⟨4060343,4310003⟩,
  ⟨4060230,4309895⟩,
  ⟨4060116,4309788⟩,
  ⟨4060003,4309680⟩,
  ⟨4059890,4309573⟩,
  ⟨4059776,4309466⟩,
  ⟨4059663,4309358⟩,
  ⟨4059550,4309251⟩,
  ⟨4059436,4309144⟩,
  ⟨4059323,4309036⟩,
  ⟨4059210,4308929⟩,
  ⟨4059097,4308822⟩,
  ⟨4058984,4308715⟩
]

theorem screenA353500Block04096_04128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary04128 screenA353500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4096 screenA353500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04128_04160 : List CellEndpoint := [
  ⟨4058871,4308608⟩,
  ⟨4058757,4308500⟩,
  ⟨4058644,4308393⟩,
  ⟨4058531,4308286⟩,
  ⟨4058418,4308179⟩,
  ⟨4058305,4308072⟩,
  ⟨4058192,4307965⟩,
  ⟨4058079,4307858⟩,
  ⟨4057966,4307751⟩,
  ⟨4057853,4307644⟩,
  ⟨4057740,4307537⟩,
  ⟨4057628,4307430⟩,
  ⟨4057515,4307323⟩,
  ⟨4057402,4307216⟩,
  ⟨4057289,4307109⟩,
  ⟨4057176,4307003⟩,
  ⟨4057064,4306896⟩,
  ⟨4056951,4306789⟩,
  ⟨4056838,4306682⟩,
  ⟨4056726,4306575⟩,
  ⟨4056613,4306469⟩,
  ⟨4056500,4306362⟩,
  ⟨4056388,4306255⟩,
  ⟨4056275,4306149⟩,
  ⟨4056162,4306042⟩,
  ⟨4056050,4305936⟩,
  ⟨4055937,4305829⟩,
  ⟨4055825,4305722⟩,
  ⟨4055713,4305616⟩,
  ⟨4055600,4305509⟩,
  ⟨4055488,4305403⟩,
  ⟨4055375,4305296⟩
]

theorem screenA353500Block04128_04160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04128 screenA353500Boundary04160 screenA353500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4128 screenA353500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04160_04192 : List CellEndpoint := [
  ⟨4055263,4305190⟩,
  ⟨4055151,4305084⟩,
  ⟨4055038,4304977⟩,
  ⟨4054926,4304871⟩,
  ⟨4054814,4304764⟩,
  ⟨4054701,4304658⟩,
  ⟨4054589,4304552⟩,
  ⟨4054477,4304446⟩,
  ⟨4054365,4304339⟩,
  ⟨4054253,4304233⟩,
  ⟨4054141,4304127⟩,
  ⟨4054029,4304021⟩,
  ⟨4053916,4303914⟩,
  ⟨4053804,4303808⟩,
  ⟨4053692,4303702⟩,
  ⟨4053580,4303596⟩,
  ⟨4053468,4303490⟩,
  ⟨4053356,4303384⟩,
  ⟨4053245,4303278⟩,
  ⟨4053133,4303172⟩,
  ⟨4053021,4303066⟩,
  ⟨4052909,4302960⟩,
  ⟨4052797,4302854⟩,
  ⟨4052685,4302748⟩,
  ⟨4052573,4302642⟩,
  ⟨4052462,4302536⟩,
  ⟨4052350,4302431⟩,
  ⟨4052238,4302325⟩,
  ⟨4052127,4302219⟩,
  ⟨4052015,4302113⟩,
  ⟨4051903,4302008⟩,
  ⟨4051792,4301902⟩
]

theorem screenA353500Block04160_04192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04160 screenA353500Boundary04192 screenA353500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4160 screenA353500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04192_04224 : List CellEndpoint := [
  ⟨4051680,4301796⟩,
  ⟨4051569,4301690⟩,
  ⟨4051457,4301585⟩,
  ⟨4051345,4301479⟩,
  ⟨4051234,4301374⟩,
  ⟨4051122,4301268⟩,
  ⟨4051011,4301162⟩,
  ⟨4050900,4301057⟩,
  ⟨4050788,4300951⟩,
  ⟨4050677,4300846⟩,
  ⟨4050565,4300740⟩,
  ⟨4050454,4300635⟩,
  ⟨4050343,4300529⟩,
  ⟨4050232,4300424⟩,
  ⟨4050120,4300319⟩,
  ⟨4050009,4300213⟩,
  ⟨4049898,4300108⟩,
  ⟨4049787,4300003⟩,
  ⟨4049675,4299897⟩,
  ⟨4049564,4299792⟩,
  ⟨4049453,4299687⟩,
  ⟨4049342,4299582⟩,
  ⟨4049231,4299476⟩,
  ⟨4049120,4299371⟩,
  ⟨4049009,4299266⟩,
  ⟨4048898,4299161⟩,
  ⟨4048787,4299056⟩,
  ⟨4048676,4298951⟩,
  ⟨4048565,4298846⟩,
  ⟨4048454,4298741⟩,
  ⟨4048343,4298636⟩,
  ⟨4048232,4298531⟩
]

theorem screenA353500Block04192_04224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04192 screenA353500Boundary04224 screenA353500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4192 screenA353500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04224_04256 : List CellEndpoint := [
  ⟨4048122,4298426⟩,
  ⟨4048011,4298321⟩,
  ⟨4047900,4298216⟩,
  ⟨4047789,4298111⟩,
  ⟨4047679,4298006⟩,
  ⟨4047568,4297901⟩,
  ⟨4047457,4297796⟩,
  ⟨4047346,4297691⟩,
  ⟨4047236,4297587⟩,
  ⟨4047125,4297482⟩,
  ⟨4047015,4297377⟩,
  ⟨4046904,4297272⟩,
  ⟨4046793,4297168⟩,
  ⟨4046683,4297063⟩,
  ⟨4046572,4296958⟩,
  ⟨4046462,4296854⟩,
  ⟨4046351,4296749⟩,
  ⟨4046241,4296644⟩,
  ⟨4046131,4296540⟩,
  ⟨4046020,4296435⟩,
  ⟨4045910,4296331⟩,
  ⟨4045799,4296226⟩,
  ⟨4045689,4296122⟩,
  ⟨4045579,4296017⟩,
  ⟨4045469,4295913⟩,
  ⟨4045358,4295808⟩,
  ⟨4045248,4295704⟩,
  ⟨4045138,4295600⟩,
  ⟨4045028,4295495⟩,
  ⟨4044918,4295391⟩,
  ⟨4044807,4295287⟩,
  ⟨4044697,4295182⟩
]

theorem screenA353500Block04224_04256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04224 screenA353500Boundary04256 screenA353500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4224 screenA353500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04256_04288 : List CellEndpoint := [
  ⟨4044587,4295078⟩,
  ⟨4044477,4294974⟩,
  ⟨4044367,4294870⟩,
  ⟨4044257,4294766⟩,
  ⟨4044147,4294661⟩,
  ⟨4044037,4294557⟩,
  ⟨4043927,4294453⟩,
  ⟨4043817,4294349⟩,
  ⟨4043707,4294245⟩,
  ⟨4043597,4294141⟩,
  ⟨4043488,4294037⟩,
  ⟨4043378,4293933⟩,
  ⟨4043268,4293829⟩,
  ⟨4043158,4293725⟩,
  ⟨4043048,4293621⟩,
  ⟨4042939,4293517⟩,
  ⟨4042829,4293413⟩,
  ⟨4042719,4293309⟩,
  ⟨4042610,4293205⟩,
  ⟨4042500,4293101⟩,
  ⟨4042390,4292998⟩,
  ⟨4042281,4292894⟩,
  ⟨4042171,4292790⟩,
  ⟨4042062,4292686⟩,
  ⟨4041952,4292583⟩,
  ⟨4041842,4292479⟩,
  ⟨4041733,4292375⟩,
  ⟨4041623,4292271⟩,
  ⟨4041514,4292168⟩,
  ⟨4041405,4292064⟩,
  ⟨4041295,4291961⟩,
  ⟨4041186,4291857⟩
]

theorem screenA353500Block04256_04288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04256 screenA353500Boundary04288 screenA353500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4256 screenA353500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04288_04320 : List CellEndpoint := [
  ⟨4041076,4291753⟩,
  ⟨4040967,4291650⟩,
  ⟨4040858,4291546⟩,
  ⟨4040749,4291443⟩,
  ⟨4040639,4291339⟩,
  ⟨4040530,4291236⟩,
  ⟨4040421,4291133⟩,
  ⟨4040312,4291029⟩,
  ⟨4040202,4290926⟩,
  ⟨4040093,4290822⟩,
  ⟨4039984,4290719⟩,
  ⟨4039875,4290616⟩,
  ⟨4039766,4290512⟩,
  ⟨4039657,4290409⟩,
  ⟨4039548,4290306⟩,
  ⟨4039439,4290203⟩,
  ⟨4039330,4290100⟩,
  ⟨4039221,4289996⟩,
  ⟨4039112,4289893⟩,
  ⟨4039003,4289790⟩,
  ⟨4038894,4289687⟩,
  ⟨4038785,4289584⟩,
  ⟨4038676,4289481⟩,
  ⟨4038568,4289378⟩,
  ⟨4038459,4289275⟩,
  ⟨4038350,4289172⟩,
  ⟨4038241,4289069⟩,
  ⟨4038133,4288966⟩,
  ⟨4038024,4288863⟩,
  ⟨4037915,4288760⟩,
  ⟨4037806,4288657⟩,
  ⟨4037698,4288554⟩
]

theorem screenA353500Block04288_04320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04288 screenA353500Boundary04320 screenA353500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4288 screenA353500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04320_04352 : List CellEndpoint := [
  ⟨4037589,4288451⟩,
  ⟨4037481,4288348⟩,
  ⟨4037372,4288245⟩,
  ⟨4037263,4288143⟩,
  ⟨4037155,4288040⟩,
  ⟨4037046,4287937⟩,
  ⟨4036938,4287834⟩,
  ⟨4036829,4287732⟩,
  ⟨4036721,4287629⟩,
  ⟨4036612,4287526⟩,
  ⟨4036504,4287424⟩,
  ⟨4036396,4287321⟩,
  ⟨4036287,4287218⟩,
  ⟨4036179,4287116⟩,
  ⟨4036071,4287013⟩,
  ⟨4035962,4286911⟩,
  ⟨4035854,4286808⟩,
  ⟨4035746,4286706⟩,
  ⟨4035638,4286603⟩,
  ⟨4035529,4286501⟩,
  ⟨4035421,4286398⟩,
  ⟨4035313,4286296⟩,
  ⟨4035205,4286194⟩,
  ⟨4035097,4286091⟩,
  ⟨4034989,4285989⟩,
  ⟨4034881,4285887⟩,
  ⟨4034773,4285784⟩,
  ⟨4034665,4285682⟩,
  ⟨4034557,4285580⟩,
  ⟨4034449,4285477⟩,
  ⟨4034341,4285375⟩,
  ⟨4034233,4285273⟩
]

theorem screenA353500Block04320_04352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04320 screenA353500Boundary04352 screenA353500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4320 screenA353500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04352_04384 : List CellEndpoint := [
  ⟨4034125,4285171⟩,
  ⟨4034017,4285069⟩,
  ⟨4033909,4284967⟩,
  ⟨4033801,4284864⟩,
  ⟨4033693,4284762⟩,
  ⟨4033586,4284660⟩,
  ⟨4033478,4284558⟩,
  ⟨4033370,4284456⟩,
  ⟨4033262,4284354⟩,
  ⟨4033155,4284252⟩,
  ⟨4033047,4284150⟩,
  ⟨4032939,4284048⟩,
  ⟨4032832,4283946⟩,
  ⟨4032724,4283845⟩,
  ⟨4032616,4283743⟩,
  ⟨4032509,4283641⟩,
  ⟨4032401,4283539⟩,
  ⟨4032294,4283437⟩,
  ⟨4032186,4283335⟩,
  ⟨4032079,4283234⟩,
  ⟨4031971,4283132⟩,
  ⟨4031864,4283030⟩,
  ⟨4031756,4282928⟩,
  ⟨4031649,4282827⟩,
  ⟨4031541,4282725⟩,
  ⟨4031434,4282623⟩,
  ⟨4031327,4282522⟩,
  ⟨4031219,4282420⟩,
  ⟨4031112,4282319⟩,
  ⟨4031005,4282217⟩,
  ⟨4030898,4282115⟩,
  ⟨4030790,4282014⟩
]

theorem screenA353500Block04352_04384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04352 screenA353500Boundary04384 screenA353500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4352 screenA353500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04384_04416 : List CellEndpoint := [
  ⟨4030683,4281912⟩,
  ⟨4030576,4281811⟩,
  ⟨4030469,4281709⟩,
  ⟨4030362,4281608⟩,
  ⟨4030255,4281507⟩,
  ⟨4030147,4281405⟩,
  ⟨4030040,4281304⟩,
  ⟨4029933,4281202⟩,
  ⟨4029826,4281101⟩,
  ⟨4029719,4281000⟩,
  ⟨4029612,4280899⟩,
  ⟨4029505,4280797⟩,
  ⟨4029398,4280696⟩,
  ⟨4029291,4280595⟩,
  ⟨4029185,4280494⟩,
  ⟨4029078,4280392⟩,
  ⟨4028971,4280291⟩,
  ⟨4028864,4280190⟩,
  ⟨4028757,4280089⟩,
  ⟨4028650,4279988⟩,
  ⟨4028544,4279887⟩,
  ⟨4028437,4279786⟩,
  ⟨4028330,4279685⟩,
  ⟨4028223,4279584⟩,
  ⟨4028117,4279483⟩,
  ⟨4028010,4279382⟩,
  ⟨4027903,4279281⟩,
  ⟨4027797,4279180⟩,
  ⟨4027690,4279079⟩,
  ⟨4027584,4278978⟩,
  ⟨4027477,4278877⟩,
  ⟨4027370,4278776⟩
]

theorem screenA353500Block04384_04416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04384 screenA353500Boundary04416 screenA353500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4384 screenA353500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04416_04448 : List CellEndpoint := [
  ⟨4027264,4278675⟩,
  ⟨4027157,4278575⟩,
  ⟨4027051,4278474⟩,
  ⟨4026945,4278373⟩,
  ⟨4026838,4278272⟩,
  ⟨4026732,4278172⟩,
  ⟨4026625,4278071⟩,
  ⟨4026519,4277970⟩,
  ⟨4026413,4277869⟩,
  ⟨4026306,4277769⟩,
  ⟨4026200,4277668⟩,
  ⟨4026094,4277568⟩,
  ⟨4025987,4277467⟩,
  ⟨4025881,4277366⟩,
  ⟨4025775,4277266⟩,
  ⟨4025669,4277165⟩,
  ⟨4025563,4277065⟩,
  ⟨4025456,4276964⟩,
  ⟨4025350,4276864⟩,
  ⟨4025244,4276763⟩,
  ⟨4025138,4276663⟩,
  ⟨4025032,4276563⟩,
  ⟨4024926,4276462⟩,
  ⟨4024820,4276362⟩,
  ⟨4024714,4276262⟩,
  ⟨4024608,4276161⟩,
  ⟨4024502,4276061⟩,
  ⟨4024396,4275961⟩,
  ⟨4024290,4275860⟩,
  ⟨4024184,4275760⟩,
  ⟨4024078,4275660⟩,
  ⟨4023973,4275560⟩
]

theorem screenA353500Block04416_04448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04416 screenA353500Boundary04448 screenA353500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4416 screenA353500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04448_04480 : List CellEndpoint := [
  ⟨4023867,4275460⟩,
  ⟨4023761,4275359⟩,
  ⟨4023655,4275259⟩,
  ⟨4023549,4275159⟩,
  ⟨4023444,4275059⟩,
  ⟨4023338,4274959⟩,
  ⟨4023232,4274859⟩,
  ⟨4023127,4274759⟩,
  ⟨4023021,4274659⟩,
  ⟨4022915,4274559⟩,
  ⟨4022810,4274459⟩,
  ⟨4022704,4274359⟩,
  ⟨4022598,4274259⟩,
  ⟨4022493,4274159⟩,
  ⟨4022387,4274059⟩,
  ⟨4022282,4273959⟩,
  ⟨4022176,4273859⟩,
  ⟨4022071,4273760⟩,
  ⟨4021965,4273660⟩,
  ⟨4021860,4273560⟩,
  ⟨4021755,4273460⟩,
  ⟨4021649,4273360⟩,
  ⟨4021544,4273261⟩,
  ⟨4021439,4273161⟩,
  ⟨4021333,4273061⟩,
  ⟨4021228,4272962⟩,
  ⟨4021123,4272862⟩,
  ⟨4021017,4272762⟩,
  ⟨4020912,4272663⟩,
  ⟨4020807,4272563⟩,
  ⟨4020702,4272464⟩,
  ⟨4020597,4272364⟩
]

theorem screenA353500Block04448_04480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04448 screenA353500Boundary04480 screenA353500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4448 screenA353500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04480_04512 : List CellEndpoint := [
  ⟨4020491,4272265⟩,
  ⟨4020386,4272165⟩,
  ⟨4020281,4272066⟩,
  ⟨4020176,4271966⟩,
  ⟨4020071,4271867⟩,
  ⟨4019966,4271767⟩,
  ⟨4019861,4271668⟩,
  ⟨4019756,4271568⟩,
  ⟨4019651,4271469⟩,
  ⟨4019546,4271370⟩,
  ⟨4019441,4271270⟩,
  ⟨4019336,4271171⟩,
  ⟨4019231,4271072⟩,
  ⟨4019126,4270972⟩,
  ⟨4019021,4270873⟩,
  ⟨4018917,4270774⟩,
  ⟨4018812,4270675⟩,
  ⟨4018707,4270576⟩,
  ⟨4018602,4270476⟩,
  ⟨4018497,4270377⟩,
  ⟨4018393,4270278⟩,
  ⟨4018288,4270179⟩,
  ⟨4018183,4270080⟩,
  ⟨4018079,4269981⟩,
  ⟨4017974,4269882⟩,
  ⟨4017869,4269783⟩,
  ⟨4017765,4269684⟩,
  ⟨4017660,4269585⟩,
  ⟨4017556,4269486⟩,
  ⟨4017451,4269387⟩,
  ⟨4017346,4269288⟩,
  ⟨4017242,4269189⟩
]

theorem screenA353500Block04480_04512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04480 screenA353500Boundary04512 screenA353500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4480 screenA353500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04512_04544 : List CellEndpoint := [
  ⟨4017137,4269090⟩,
  ⟨4017033,4268991⟩,
  ⟨4016929,4268892⟩,
  ⟨4016824,4268794⟩,
  ⟨4016720,4268695⟩,
  ⟨4016615,4268596⟩,
  ⟨4016511,4268497⟩,
  ⟨4016407,4268398⟩,
  ⟨4016302,4268300⟩,
  ⟨4016198,4268201⟩,
  ⟨4016094,4268102⟩,
  ⟨4015989,4268004⟩,
  ⟨4015885,4267905⟩,
  ⟨4015781,4267806⟩,
  ⟨4015677,4267708⟩,
  ⟨4015573,4267609⟩,
  ⟨4015468,4267511⟩,
  ⟨4015364,4267412⟩,
  ⟨4015260,4267313⟩,
  ⟨4015156,4267215⟩,
  ⟨4015052,4267116⟩,
  ⟨4014948,4267018⟩,
  ⟨4014844,4266920⟩,
  ⟨4014740,4266821⟩,
  ⟨4014636,4266723⟩,
  ⟨4014532,4266624⟩,
  ⟨4014428,4266526⟩,
  ⟨4014324,4266428⟩,
  ⟨4014220,4266329⟩,
  ⟨4014116,4266231⟩,
  ⟨4014012,4266133⟩,
  ⟨4013909,4266034⟩
]

theorem screenA353500Block04512_04544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04512 screenA353500Boundary04544 screenA353500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4512 screenA353500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04544_04576 : List CellEndpoint := [
  ⟨4013805,4265936⟩,
  ⟨4013701,4265838⟩,
  ⟨4013597,4265740⟩,
  ⟨4013493,4265641⟩,
  ⟨4013390,4265543⟩,
  ⟨4013286,4265445⟩,
  ⟨4013182,4265347⟩,
  ⟨4013078,4265249⟩,
  ⟨4012975,4265151⟩,
  ⟨4012871,4265053⟩,
  ⟨4012768,4264954⟩,
  ⟨4012664,4264856⟩,
  ⟨4012560,4264758⟩,
  ⟨4012457,4264660⟩,
  ⟨4012353,4264562⟩,
  ⟨4012250,4264464⟩,
  ⟨4012146,4264366⟩,
  ⟨4012043,4264269⟩,
  ⟨4011939,4264171⟩,
  ⟨4011836,4264073⟩,
  ⟨4011732,4263975⟩,
  ⟨4011629,4263877⟩,
  ⟨4011526,4263779⟩,
  ⟨4011422,4263681⟩,
  ⟨4011319,4263584⟩,
  ⟨4011216,4263486⟩,
  ⟨4011112,4263388⟩,
  ⟨4011009,4263290⟩,
  ⟨4010906,4263193⟩,
  ⟨4010802,4263095⟩,
  ⟨4010699,4262997⟩,
  ⟨4010596,4262900⟩
]

theorem screenA353500Block04544_04576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04544 screenA353500Boundary04576 screenA353500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4544 screenA353500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04576_04608 : List CellEndpoint := [
  ⟨4010493,4262802⟩,
  ⟨4010390,4262704⟩,
  ⟨4010287,4262607⟩,
  ⟨4010183,4262509⟩,
  ⟨4010080,4262412⟩,
  ⟨4009977,4262314⟩,
  ⟨4009874,4262216⟩,
  ⟨4009771,4262119⟩,
  ⟨4009668,4262022⟩,
  ⟨4009565,4261924⟩,
  ⟨4009462,4261827⟩,
  ⟨4009359,4261729⟩,
  ⟨4009256,4261632⟩,
  ⟨4009153,4261534⟩,
  ⟨4009050,4261437⟩,
  ⟨4008948,4261340⟩,
  ⟨4008845,4261242⟩,
  ⟨4008742,4261145⟩,
  ⟨4008639,4261048⟩,
  ⟨4008536,4260950⟩,
  ⟨4008433,4260853⟩,
  ⟨4008331,4260756⟩,
  ⟨4008228,4260659⟩,
  ⟨4008125,4260562⟩,
  ⟨4008023,4260464⟩,
  ⟨4007920,4260367⟩,
  ⟨4007817,4260270⟩,
  ⟨4007715,4260173⟩,
  ⟨4007612,4260076⟩,
  ⟨4007509,4259979⟩,
  ⟨4007407,4259882⟩,
  ⟨4007304,4259785⟩
]

theorem screenA353500Block04576_04608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04576 screenA353500Boundary04608 screenA353500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4576 screenA353500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04096_04160 : List CellEndpoint := screenA353500Rows04096_04128++screenA353500Rows04128_04160
theorem screenA353500Block04096_04160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary04160 screenA353500Rows04096_04160 :=
  screenA353500Block04096_04128.append screenA353500Block04128_04160

def screenA353500Rows04160_04224 : List CellEndpoint := screenA353500Rows04160_04192++screenA353500Rows04192_04224
theorem screenA353500Block04160_04224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04160 screenA353500Boundary04224 screenA353500Rows04160_04224 :=
  screenA353500Block04160_04192.append screenA353500Block04192_04224

def screenA353500Rows04096_04224 : List CellEndpoint := screenA353500Rows04096_04160++screenA353500Rows04160_04224
theorem screenA353500Block04096_04224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary04224 screenA353500Rows04096_04224 :=
  screenA353500Block04096_04160.append screenA353500Block04160_04224

def screenA353500Rows04224_04288 : List CellEndpoint := screenA353500Rows04224_04256++screenA353500Rows04256_04288
theorem screenA353500Block04224_04288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04224 screenA353500Boundary04288 screenA353500Rows04224_04288 :=
  screenA353500Block04224_04256.append screenA353500Block04256_04288

def screenA353500Rows04288_04352 : List CellEndpoint := screenA353500Rows04288_04320++screenA353500Rows04320_04352
theorem screenA353500Block04288_04352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04288 screenA353500Boundary04352 screenA353500Rows04288_04352 :=
  screenA353500Block04288_04320.append screenA353500Block04320_04352

def screenA353500Rows04224_04352 : List CellEndpoint := screenA353500Rows04224_04288++screenA353500Rows04288_04352
theorem screenA353500Block04224_04352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04224 screenA353500Boundary04352 screenA353500Rows04224_04352 :=
  screenA353500Block04224_04288.append screenA353500Block04288_04352

def screenA353500Rows04096_04352 : List CellEndpoint := screenA353500Rows04096_04224++screenA353500Rows04224_04352
theorem screenA353500Block04096_04352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary04352 screenA353500Rows04096_04352 :=
  screenA353500Block04096_04224.append screenA353500Block04224_04352

def screenA353500Rows04352_04416 : List CellEndpoint := screenA353500Rows04352_04384++screenA353500Rows04384_04416
theorem screenA353500Block04352_04416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04352 screenA353500Boundary04416 screenA353500Rows04352_04416 :=
  screenA353500Block04352_04384.append screenA353500Block04384_04416

def screenA353500Rows04416_04480 : List CellEndpoint := screenA353500Rows04416_04448++screenA353500Rows04448_04480
theorem screenA353500Block04416_04480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04416 screenA353500Boundary04480 screenA353500Rows04416_04480 :=
  screenA353500Block04416_04448.append screenA353500Block04448_04480

def screenA353500Rows04352_04480 : List CellEndpoint := screenA353500Rows04352_04416++screenA353500Rows04416_04480
theorem screenA353500Block04352_04480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04352 screenA353500Boundary04480 screenA353500Rows04352_04480 :=
  screenA353500Block04352_04416.append screenA353500Block04416_04480

def screenA353500Rows04480_04544 : List CellEndpoint := screenA353500Rows04480_04512++screenA353500Rows04512_04544
theorem screenA353500Block04480_04544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04480 screenA353500Boundary04544 screenA353500Rows04480_04544 :=
  screenA353500Block04480_04512.append screenA353500Block04512_04544

def screenA353500Rows04544_04608 : List CellEndpoint := screenA353500Rows04544_04576++screenA353500Rows04576_04608
theorem screenA353500Block04544_04608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04544 screenA353500Boundary04608 screenA353500Rows04544_04608 :=
  screenA353500Block04544_04576.append screenA353500Block04576_04608

def screenA353500Rows04480_04608 : List CellEndpoint := screenA353500Rows04480_04544++screenA353500Rows04544_04608
theorem screenA353500Block04480_04608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04480 screenA353500Boundary04608 screenA353500Rows04480_04608 :=
  screenA353500Block04480_04544.append screenA353500Block04544_04608

def screenA353500Rows04352_04608 : List CellEndpoint := screenA353500Rows04352_04480++screenA353500Rows04480_04608
theorem screenA353500Block04352_04608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04352 screenA353500Boundary04608 screenA353500Rows04352_04608 :=
  screenA353500Block04352_04480.append screenA353500Block04480_04608

def screenA353500Rows04096_04608 : List CellEndpoint := screenA353500Rows04096_04352++screenA353500Rows04352_04608
theorem screenA353500Block04096_04608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary04608 screenA353500Rows04096_04608 :=
  screenA353500Block04096_04352.append screenA353500Block04352_04608

end V8.RealModel.ScreenGrid
