import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows03072_03104 : List CellEndpoint := [
  ⟨4090930,4339019⟩,
  ⟨4090779,4338876⟩,
  ⟨4090628,4338733⟩,
  ⟨4090477,4338590⟩,
  ⟨4090326,4338447⟩,
  ⟨4090176,4338304⟩,
  ⟨4090025,4338161⟩,
  ⟨4089874,4338019⟩,
  ⟨4089724,4337876⟩,
  ⟨4089573,4337733⟩,
  ⟨4089423,4337590⟩,
  ⟨4089272,4337448⟩,
  ⟨4089122,4337305⟩,
  ⟨4088971,4337162⟩,
  ⟨4088821,4337020⟩,
  ⟨4088671,4336877⟩,
  ⟨4088520,4336735⟩,
  ⟨4088370,4336593⟩,
  ⟨4088220,4336450⟩,
  ⟨4088070,4336308⟩,
  ⟨4087920,4336166⟩,
  ⟨4087770,4336023⟩,
  ⟨4087620,4335881⟩,
  ⟨4087470,4335739⟩,
  ⟨4087320,4335597⟩,
  ⟨4087170,4335455⟩,
  ⟨4087020,4335313⟩,
  ⟨4086871,4335171⟩,
  ⟨4086721,4335029⟩,
  ⟨4086571,4334887⟩,
  ⟨4086422,4334745⟩,
  ⟨4086272,4334603⟩
]

theorem screenA230300Block03072_03104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary03104 screenA230300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3072 screenA230300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03104_03136 : List CellEndpoint := [
  ⟨4086122,4334462⟩,
  ⟨4085973,4334320⟩,
  ⟨4085824,4334178⟩,
  ⟨4085674,4334037⟩,
  ⟨4085525,4333895⟩,
  ⟨4085375,4333753⟩,
  ⟨4085226,4333612⟩,
  ⟨4085077,4333470⟩,
  ⟨4084928,4333329⟩,
  ⟨4084778,4333188⟩,
  ⟨4084629,4333046⟩,
  ⟨4084480,4332905⟩,
  ⟨4084331,4332764⟩,
  ⟨4084182,4332622⟩,
  ⟨4084033,4332481⟩,
  ⟨4083884,4332340⟩,
  ⟨4083736,4332199⟩,
  ⟨4083587,4332058⟩,
  ⟨4083438,4331917⟩,
  ⟨4083289,4331776⟩,
  ⟨4083141,4331635⟩,
  ⟨4082992,4331494⟩,
  ⟨4082843,4331353⟩,
  ⟨4082695,4331212⟩,
  ⟨4082546,4331071⟩,
  ⟨4082398,4330931⟩,
  ⟨4082249,4330790⟩,
  ⟨4082101,4330649⟩,
  ⟨4081953,4330509⟩,
  ⟨4081804,4330368⟩,
  ⟨4081656,4330228⟩,
  ⟨4081508,4330087⟩
]

theorem screenA230300Block03104_03136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03104 screenA230300Boundary03136 screenA230300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3104 screenA230300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03136_03168 : List CellEndpoint := [
  ⟨4081360,4329947⟩,
  ⟨4081211,4329806⟩,
  ⟨4081063,4329666⟩,
  ⟨4080915,4329525⟩,
  ⟨4080767,4329385⟩,
  ⟨4080619,4329245⟩,
  ⟨4080471,4329105⟩,
  ⟨4080324,4328964⟩,
  ⟨4080176,4328824⟩,
  ⟨4080028,4328684⟩,
  ⟨4079880,4328544⟩,
  ⟨4079732,4328404⟩,
  ⟨4079585,4328264⟩,
  ⟨4079437,4328124⟩,
  ⟨4079290,4327984⟩,
  ⟨4079142,4327845⟩,
  ⟨4078994,4327705⟩,
  ⟨4078847,4327565⟩,
  ⟨4078700,4327425⟩,
  ⟨4078552,4327286⟩,
  ⟨4078405,4327146⟩,
  ⟨4078258,4327006⟩,
  ⟨4078110,4326867⟩,
  ⟨4077963,4326727⟩,
  ⟨4077816,4326588⟩,
  ⟨4077669,4326448⟩,
  ⟨4077522,4326309⟩,
  ⟨4077375,4326169⟩,
  ⟨4077228,4326030⟩,
  ⟨4077081,4325891⟩,
  ⟨4076934,4325752⟩,
  ⟨4076787,4325612⟩
]

theorem screenA230300Block03136_03168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03136 screenA230300Boundary03168 screenA230300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3136 screenA230300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03168_03200 : List CellEndpoint := [
  ⟨4076640,4325473⟩,
  ⟨4076493,4325334⟩,
  ⟨4076347,4325195⟩,
  ⟨4076200,4325056⟩,
  ⟨4076053,4324917⟩,
  ⟨4075907,4324778⟩,
  ⟨4075760,4324639⟩,
  ⟨4075613,4324500⟩,
  ⟨4075467,4324361⟩,
  ⟨4075320,4324222⟩,
  ⟨4075174,4324084⟩,
  ⟨4075028,4323945⟩,
  ⟨4074881,4323806⟩,
  ⟨4074735,4323667⟩,
  ⟨4074589,4323529⟩,
  ⟨4074443,4323390⟩,
  ⟨4074296,4323252⟩,
  ⟨4074150,4323113⟩,
  ⟨4074004,4322975⟩,
  ⟨4073858,4322836⟩,
  ⟨4073712,4322698⟩,
  ⟨4073566,4322560⟩,
  ⟨4073420,4322421⟩,
  ⟨4073274,4322283⟩,
  ⟨4073128,4322145⟩,
  ⟨4072983,4322007⟩,
  ⟨4072837,4321869⟩,
  ⟨4072691,4321730⟩,
  ⟨4072545,4321592⟩,
  ⟨4072400,4321454⟩,
  ⟨4072254,4321316⟩,
  ⟨4072109,4321178⟩
]

theorem screenA230300Block03168_03200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03168 screenA230300Boundary03200 screenA230300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3168 screenA230300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03200_03232 : List CellEndpoint := [
  ⟨4071963,4321040⟩,
  ⟨4071818,4320903⟩,
  ⟨4071672,4320765⟩,
  ⟨4071527,4320627⟩,
  ⟨4071382,4320489⟩,
  ⟨4071236,4320351⟩,
  ⟨4071091,4320214⟩,
  ⟨4070946,4320076⟩,
  ⟨4070800,4319939⟩,
  ⟨4070655,4319801⟩,
  ⟨4070510,4319663⟩,
  ⟨4070365,4319526⟩,
  ⟨4070220,4319389⟩,
  ⟨4070075,4319251⟩,
  ⟨4069930,4319114⟩,
  ⟨4069785,4318976⟩,
  ⟨4069640,4318839⟩,
  ⟨4069496,4318702⟩,
  ⟨4069351,4318565⟩,
  ⟨4069206,4318428⟩,
  ⟨4069061,4318290⟩,
  ⟨4068917,4318153⟩,
  ⟨4068772,4318016⟩,
  ⟨4068627,4317879⟩,
  ⟨4068483,4317742⟩,
  ⟨4068338,4317605⟩,
  ⟨4068194,4317468⟩,
  ⟨4068049,4317332⟩,
  ⟨4067905,4317195⟩,
  ⟨4067761,4317058⟩,
  ⟨4067616,4316921⟩,
  ⟨4067472,4316784⟩
]

theorem screenA230300Block03200_03232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03200 screenA230300Boundary03232 screenA230300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3200 screenA230300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03232_03264 : List CellEndpoint := [
  ⟨4067328,4316648⟩,
  ⟨4067184,4316511⟩,
  ⟨4067040,4316375⟩,
  ⟨4066896,4316238⟩,
  ⟨4066751,4316101⟩,
  ⟨4066607,4315965⟩,
  ⟨4066463,4315829⟩,
  ⟨4066319,4315692⟩,
  ⟨4066176,4315556⟩,
  ⟨4066032,4315419⟩,
  ⟨4065888,4315283⟩,
  ⟨4065744,4315147⟩,
  ⟨4065600,4315011⟩,
  ⟨4065457,4314875⟩,
  ⟨4065313,4314738⟩,
  ⟨4065169,4314602⟩,
  ⟨4065026,4314466⟩,
  ⟨4064882,4314330⟩,
  ⟨4064739,4314194⟩,
  ⟨4064595,4314058⟩,
  ⟨4064452,4313922⟩,
  ⟨4064308,4313786⟩,
  ⟨4064165,4313651⟩,
  ⟨4064022,4313515⟩,
  ⟨4063878,4313379⟩,
  ⟨4063735,4313243⟩,
  ⟨4063592,4313108⟩,
  ⟨4063449,4312972⟩,
  ⟨4063306,4312836⟩,
  ⟨4063163,4312701⟩,
  ⟨4063020,4312565⟩,
  ⟨4062877,4312430⟩
]

theorem screenA230300Block03232_03264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03232 screenA230300Boundary03264 screenA230300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3232 screenA230300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03264_03296 : List CellEndpoint := [
  ⟨4062734,4312294⟩,
  ⟨4062591,4312159⟩,
  ⟨4062448,4312024⟩,
  ⟨4062305,4311888⟩,
  ⟨4062162,4311753⟩,
  ⟨4062019,4311618⟩,
  ⟨4061877,4311482⟩,
  ⟨4061734,4311347⟩,
  ⟨4061591,4311212⟩,
  ⟨4061449,4311077⟩,
  ⟨4061306,4310942⟩,
  ⟨4061164,4310807⟩,
  ⟨4061021,4310672⟩,
  ⟨4060879,4310537⟩,
  ⟨4060736,4310402⟩,
  ⟨4060594,4310267⟩,
  ⟨4060452,4310132⟩,
  ⟨4060309,4309997⟩,
  ⟨4060167,4309863⟩,
  ⟨4060025,4309728⟩,
  ⟨4059883,4309593⟩,
  ⟨4059741,4309458⟩,
  ⟨4059598,4309324⟩,
  ⟨4059456,4309189⟩,
  ⟨4059314,4309055⟩,
  ⟨4059172,4308920⟩,
  ⟨4059030,4308786⟩,
  ⟨4058889,4308651⟩,
  ⟨4058747,4308517⟩,
  ⟨4058605,4308382⟩,
  ⟨4058463,4308248⟩,
  ⟨4058321,4308114⟩
]

theorem screenA230300Block03264_03296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03264 screenA230300Boundary03296 screenA230300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3264 screenA230300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03296_03328 : List CellEndpoint := [
  ⟨4058180,4307979⟩,
  ⟨4058038,4307845⟩,
  ⟨4057896,4307711⟩,
  ⟨4057755,4307577⟩,
  ⟨4057613,4307443⟩,
  ⟨4057472,4307309⟩,
  ⟨4057330,4307175⟩,
  ⟨4057189,4307041⟩,
  ⟨4057047,4306907⟩,
  ⟨4056906,4306773⟩,
  ⟨4056765,4306639⟩,
  ⟨4056623,4306505⟩,
  ⟨4056482,4306371⟩,
  ⟨4056341,4306237⟩,
  ⟨4056200,4306104⟩,
  ⟨4056058,4305970⟩,
  ⟨4055917,4305836⟩,
  ⟨4055776,4305703⟩,
  ⟨4055635,4305569⟩,
  ⟨4055494,4305435⟩,
  ⟨4055353,4305302⟩,
  ⟨4055212,4305168⟩,
  ⟨4055072,4305035⟩,
  ⟨4054931,4304902⟩,
  ⟨4054790,4304768⟩,
  ⟨4054649,4304635⟩,
  ⟨4054508,4304501⟩,
  ⟨4054368,4304368⟩,
  ⟨4054227,4304235⟩,
  ⟨4054086,4304102⟩,
  ⟨4053946,4303969⟩,
  ⟨4053805,4303835⟩
]

theorem screenA230300Block03296_03328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03296 screenA230300Boundary03328 screenA230300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3296 screenA230300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03328_03360 : List CellEndpoint := [
  ⟨4053665,4303702⟩,
  ⟨4053524,4303569⟩,
  ⟨4053384,4303436⟩,
  ⟨4053244,4303303⟩,
  ⟨4053103,4303170⟩,
  ⟨4052963,4303037⟩,
  ⟨4052823,4302905⟩,
  ⟨4052682,4302772⟩,
  ⟨4052542,4302639⟩,
  ⟨4052402,4302506⟩,
  ⟨4052262,4302373⟩,
  ⟨4052122,4302241⟩,
  ⟨4051982,4302108⟩,
  ⟨4051842,4301975⟩,
  ⟨4051702,4301843⟩,
  ⟨4051562,4301710⟩,
  ⟨4051422,4301578⟩,
  ⟨4051282,4301445⟩,
  ⟨4051142,4301313⟩,
  ⟨4051003,4301180⟩,
  ⟨4050863,4301048⟩,
  ⟨4050723,4300916⟩,
  ⟨4050584,4300783⟩,
  ⟨4050444,4300651⟩,
  ⟨4050304,4300519⟩,
  ⟨4050165,4300387⟩,
  ⟨4050025,4300255⟩,
  ⟨4049886,4300122⟩,
  ⟨4049746,4299990⟩,
  ⟨4049607,4299858⟩,
  ⟨4049468,4299726⟩,
  ⟨4049328,4299594⟩
]

theorem screenA230300Block03328_03360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03328 screenA230300Boundary03360 screenA230300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3328 screenA230300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03360_03392 : List CellEndpoint := [
  ⟨4049189,4299462⟩,
  ⟨4049050,4299330⟩,
  ⟨4048910,4299199⟩,
  ⟨4048771,4299067⟩,
  ⟨4048632,4298935⟩,
  ⟨4048493,4298803⟩,
  ⟨4048354,4298671⟩,
  ⟨4048215,4298540⟩,
  ⟨4048076,4298408⟩,
  ⟨4047937,4298276⟩,
  ⟨4047798,4298145⟩,
  ⟨4047659,4298013⟩,
  ⟨4047520,4297882⟩,
  ⟨4047381,4297750⟩,
  ⟨4047243,4297619⟩,
  ⟨4047104,4297487⟩,
  ⟨4046965,4297356⟩,
  ⟨4046827,4297225⟩,
  ⟨4046688,4297093⟩,
  ⟨4046549,4296962⟩,
  ⟨4046411,4296831⟩,
  ⟨4046272,4296700⟩,
  ⟨4046134,4296569⟩,
  ⟨4045995,4296437⟩,
  ⟨4045857,4296306⟩,
  ⟨4045718,4296175⟩,
  ⟨4045580,4296044⟩,
  ⟨4045442,4295913⟩,
  ⟨4045304,4295782⟩,
  ⟨4045165,4295651⟩,
  ⟨4045027,4295520⟩,
  ⟨4044889,4295390⟩
]

theorem screenA230300Block03360_03392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03360 screenA230300Boundary03392 screenA230300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3360 screenA230300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03392_03424 : List CellEndpoint := [
  ⟨4044751,4295259⟩,
  ⟨4044613,4295128⟩,
  ⟨4044475,4294997⟩,
  ⟨4044337,4294867⟩,
  ⟨4044199,4294736⟩,
  ⟨4044061,4294605⟩,
  ⟨4043923,4294475⟩,
  ⟨4043785,4294344⟩,
  ⟨4043647,4294213⟩,
  ⟨4043509,4294083⟩,
  ⟨4043372,4293952⟩,
  ⟨4043234,4293822⟩,
  ⟨4043096,4293692⟩,
  ⟨4042959,4293561⟩,
  ⟨4042821,4293431⟩,
  ⟨4042683,4293301⟩,
  ⟨4042546,4293170⟩,
  ⟨4042408,4293040⟩,
  ⟨4042271,4292910⟩,
  ⟨4042134,4292780⟩,
  ⟨4041996,4292650⟩,
  ⟨4041859,4292520⟩,
  ⟨4041721,4292390⟩,
  ⟨4041584,4292260⟩,
  ⟨4041447,4292130⟩,
  ⟨4041310,4292000⟩,
  ⟨4041173,4291870⟩,
  ⟨4041035,4291740⟩,
  ⟨4040898,4291610⟩,
  ⟨4040761,4291480⟩,
  ⟨4040624,4291350⟩,
  ⟨4040487,4291221⟩
]

theorem screenA230300Block03392_03424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03392 screenA230300Boundary03424 screenA230300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3392 screenA230300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03424_03456 : List CellEndpoint := [
  ⟨4040350,4291091⟩,
  ⟨4040213,4290961⟩,
  ⟨4040076,4290832⟩,
  ⟨4039940,4290702⟩,
  ⟨4039803,4290572⟩,
  ⟨4039666,4290443⟩,
  ⟨4039529,4290313⟩,
  ⟨4039392,4290184⟩,
  ⟨4039256,4290054⟩,
  ⟨4039119,4289925⟩,
  ⟨4038983,4289796⟩,
  ⟨4038846,4289666⟩,
  ⟨4038709,4289537⟩,
  ⟨4038573,4289408⟩,
  ⟨4038436,4289279⟩,
  ⟨4038300,4289149⟩,
  ⟨4038164,4289020⟩,
  ⟨4038027,4288891⟩,
  ⟨4037891,4288762⟩,
  ⟨4037755,4288633⟩,
  ⟨4037618,4288504⟩,
  ⟨4037482,4288375⟩,
  ⟨4037346,4288246⟩,
  ⟨4037210,4288117⟩,
  ⟨4037074,4287988⟩,
  ⟨4036938,4287859⟩,
  ⟨4036802,4287730⟩,
  ⟨4036666,4287602⟩,
  ⟨4036530,4287473⟩,
  ⟨4036394,4287344⟩,
  ⟨4036258,4287216⟩,
  ⟨4036122,4287087⟩
]

theorem screenA230300Block03424_03456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03424 screenA230300Boundary03456 screenA230300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3424 screenA230300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03456_03488 : List CellEndpoint := [
  ⟨4035986,4286958⟩,
  ⟨4035850,4286830⟩,
  ⟨4035715,4286701⟩,
  ⟨4035579,4286573⟩,
  ⟨4035443,4286444⟩,
  ⟨4035308,4286316⟩,
  ⟨4035172,4286187⟩,
  ⟨4035036,4286059⟩,
  ⟨4034901,4285930⟩,
  ⟨4034765,4285802⟩,
  ⟨4034630,4285674⟩,
  ⟨4034494,4285546⟩,
  ⟨4034359,4285417⟩,
  ⟨4034224,4285289⟩,
  ⟨4034088,4285161⟩,
  ⟨4033953,4285033⟩,
  ⟨4033818,4284905⟩,
  ⟨4033682,4284777⟩,
  ⟨4033547,4284649⟩,
  ⟨4033412,4284521⟩,
  ⟨4033277,4284393⟩,
  ⟨4033142,4284265⟩,
  ⟨4033007,4284137⟩,
  ⟨4032872,4284009⟩,
  ⟨4032737,4283881⟩,
  ⟨4032602,4283754⟩,
  ⟨4032467,4283626⟩,
  ⟨4032332,4283498⟩,
  ⟨4032197,4283370⟩,
  ⟨4032062,4283243⟩,
  ⟨4031928,4283115⟩,
  ⟨4031793,4282988⟩
]

theorem screenA230300Block03456_03488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03456 screenA230300Boundary03488 screenA230300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3456 screenA230300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03488_03520 : List CellEndpoint := [
  ⟨4031658,4282860⟩,
  ⟨4031523,4282733⟩,
  ⟨4031389,4282605⟩,
  ⟨4031254,4282478⟩,
  ⟨4031120,4282350⟩,
  ⟨4030985,4282223⟩,
  ⟨4030851,4282095⟩,
  ⟨4030716,4281968⟩,
  ⟨4030582,4281841⟩,
  ⟨4030447,4281714⟩,
  ⟨4030313,4281586⟩,
  ⟨4030179,4281459⟩,
  ⟨4030044,4281332⟩,
  ⟨4029910,4281205⟩,
  ⟨4029776,4281078⟩,
  ⟨4029642,4280951⟩,
  ⟨4029507,4280824⟩,
  ⟨4029373,4280697⟩,
  ⟨4029239,4280570⟩,
  ⟨4029105,4280443⟩,
  ⟨4028971,4280316⟩,
  ⟨4028837,4280189⟩,
  ⟨4028703,4280062⟩,
  ⟨4028569,4279935⟩,
  ⟨4028435,4279809⟩,
  ⟨4028301,4279682⟩,
  ⟨4028168,4279555⟩,
  ⟨4028034,4279429⟩,
  ⟨4027900,4279302⟩,
  ⟨4027766,4279175⟩,
  ⟨4027633,4279049⟩,
  ⟨4027499,4278922⟩
]

theorem screenA230300Block03488_03520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03488 screenA230300Boundary03520 screenA230300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3488 screenA230300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03520_03552 : List CellEndpoint := [
  ⟨4027365,4278796⟩,
  ⟨4027232,4278669⟩,
  ⟨4027098,4278543⟩,
  ⟨4026965,4278416⟩,
  ⟨4026831,4278290⟩,
  ⟨4026698,4278164⟩,
  ⟨4026564,4278037⟩,
  ⟨4026431,4277911⟩,
  ⟨4026298,4277785⟩,
  ⟨4026164,4277659⟩,
  ⟨4026031,4277532⟩,
  ⟨4025898,4277406⟩,
  ⟨4025765,4277280⟩,
  ⟨4025631,4277154⟩,
  ⟨4025498,4277028⟩,
  ⟨4025365,4276902⟩,
  ⟨4025232,4276776⟩,
  ⟨4025099,4276650⟩,
  ⟨4024966,4276524⟩,
  ⟨4024833,4276398⟩,
  ⟨4024700,4276272⟩,
  ⟨4024567,4276147⟩,
  ⟨4024434,4276021⟩,
  ⟨4024302,4275895⟩,
  ⟨4024169,4275769⟩,
  ⟨4024036,4275644⟩,
  ⟨4023903,4275518⟩,
  ⟨4023771,4275392⟩,
  ⟨4023638,4275267⟩,
  ⟨4023505,4275141⟩,
  ⟨4023373,4275016⟩,
  ⟨4023240,4274890⟩
]

theorem screenA230300Block03520_03552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03520 screenA230300Boundary03552 screenA230300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3520 screenA230300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03552_03584 : List CellEndpoint := [
  ⟨4023107,4274765⟩,
  ⟨4022975,4274639⟩,
  ⟨4022843,4274514⟩,
  ⟨4022710,4274389⟩,
  ⟨4022578,4274263⟩,
  ⟨4022445,4274138⟩,
  ⟨4022313,4274013⟩,
  ⟨4022181,4273887⟩,
  ⟨4022048,4273762⟩,
  ⟨4021916,4273637⟩,
  ⟨4021784,4273512⟩,
  ⟨4021652,4273387⟩,
  ⟨4021520,4273262⟩,
  ⟨4021388,4273137⟩,
  ⟨4021255,4273011⟩,
  ⟨4021123,4272887⟩,
  ⟨4020991,4272762⟩,
  ⟨4020859,4272637⟩,
  ⟨4020727,4272512⟩,
  ⟨4020596,4272387⟩,
  ⟨4020464,4272262⟩,
  ⟨4020332,4272137⟩,
  ⟨4020200,4272012⟩,
  ⟨4020068,4271888⟩,
  ⟨4019936,4271763⟩,
  ⟨4019805,4271638⟩,
  ⟨4019673,4271514⟩,
  ⟨4019541,4271389⟩,
  ⟨4019410,4271264⟩,
  ⟨4019278,4271140⟩,
  ⟨4019147,4271015⟩,
  ⟨4019015,4270891⟩
]

theorem screenA230300Block03552_03584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03552 screenA230300Boundary03584 screenA230300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3552 screenA230300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03072_03136 : List CellEndpoint := screenA230300Rows03072_03104++screenA230300Rows03104_03136
theorem screenA230300Block03072_03136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary03136 screenA230300Rows03072_03136 :=
  screenA230300Block03072_03104.append screenA230300Block03104_03136

def screenA230300Rows03136_03200 : List CellEndpoint := screenA230300Rows03136_03168++screenA230300Rows03168_03200
theorem screenA230300Block03136_03200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03136 screenA230300Boundary03200 screenA230300Rows03136_03200 :=
  screenA230300Block03136_03168.append screenA230300Block03168_03200

def screenA230300Rows03072_03200 : List CellEndpoint := screenA230300Rows03072_03136++screenA230300Rows03136_03200
theorem screenA230300Block03072_03200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary03200 screenA230300Rows03072_03200 :=
  screenA230300Block03072_03136.append screenA230300Block03136_03200

def screenA230300Rows03200_03264 : List CellEndpoint := screenA230300Rows03200_03232++screenA230300Rows03232_03264
theorem screenA230300Block03200_03264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03200 screenA230300Boundary03264 screenA230300Rows03200_03264 :=
  screenA230300Block03200_03232.append screenA230300Block03232_03264

def screenA230300Rows03264_03328 : List CellEndpoint := screenA230300Rows03264_03296++screenA230300Rows03296_03328
theorem screenA230300Block03264_03328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03264 screenA230300Boundary03328 screenA230300Rows03264_03328 :=
  screenA230300Block03264_03296.append screenA230300Block03296_03328

def screenA230300Rows03200_03328 : List CellEndpoint := screenA230300Rows03200_03264++screenA230300Rows03264_03328
theorem screenA230300Block03200_03328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03200 screenA230300Boundary03328 screenA230300Rows03200_03328 :=
  screenA230300Block03200_03264.append screenA230300Block03264_03328

def screenA230300Rows03072_03328 : List CellEndpoint := screenA230300Rows03072_03200++screenA230300Rows03200_03328
theorem screenA230300Block03072_03328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary03328 screenA230300Rows03072_03328 :=
  screenA230300Block03072_03200.append screenA230300Block03200_03328

def screenA230300Rows03328_03392 : List CellEndpoint := screenA230300Rows03328_03360++screenA230300Rows03360_03392
theorem screenA230300Block03328_03392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03328 screenA230300Boundary03392 screenA230300Rows03328_03392 :=
  screenA230300Block03328_03360.append screenA230300Block03360_03392

def screenA230300Rows03392_03456 : List CellEndpoint := screenA230300Rows03392_03424++screenA230300Rows03424_03456
theorem screenA230300Block03392_03456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03392 screenA230300Boundary03456 screenA230300Rows03392_03456 :=
  screenA230300Block03392_03424.append screenA230300Block03424_03456

def screenA230300Rows03328_03456 : List CellEndpoint := screenA230300Rows03328_03392++screenA230300Rows03392_03456
theorem screenA230300Block03328_03456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03328 screenA230300Boundary03456 screenA230300Rows03328_03456 :=
  screenA230300Block03328_03392.append screenA230300Block03392_03456

def screenA230300Rows03456_03520 : List CellEndpoint := screenA230300Rows03456_03488++screenA230300Rows03488_03520
theorem screenA230300Block03456_03520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03456 screenA230300Boundary03520 screenA230300Rows03456_03520 :=
  screenA230300Block03456_03488.append screenA230300Block03488_03520

def screenA230300Rows03520_03584 : List CellEndpoint := screenA230300Rows03520_03552++screenA230300Rows03552_03584
theorem screenA230300Block03520_03584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03520 screenA230300Boundary03584 screenA230300Rows03520_03584 :=
  screenA230300Block03520_03552.append screenA230300Block03552_03584

def screenA230300Rows03456_03584 : List CellEndpoint := screenA230300Rows03456_03520++screenA230300Rows03520_03584
theorem screenA230300Block03456_03584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03456 screenA230300Boundary03584 screenA230300Rows03456_03584 :=
  screenA230300Block03456_03520.append screenA230300Block03520_03584

def screenA230300Rows03328_03584 : List CellEndpoint := screenA230300Rows03328_03456++screenA230300Rows03456_03584
theorem screenA230300Block03328_03584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03328 screenA230300Boundary03584 screenA230300Rows03328_03584 :=
  screenA230300Block03328_03456.append screenA230300Block03456_03584

def screenA230300Rows03072_03584 : List CellEndpoint := screenA230300Rows03072_03328++screenA230300Rows03328_03584
theorem screenA230300Block03072_03584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary03584 screenA230300Rows03072_03584 :=
  screenA230300Block03072_03328.append screenA230300Block03328_03584

end V8.RealModel.ScreenGrid
