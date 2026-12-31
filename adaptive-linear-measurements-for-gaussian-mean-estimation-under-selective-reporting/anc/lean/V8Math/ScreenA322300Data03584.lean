import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows03584_03616 : List CellEndpoint := [
  ⟨4102803,4350254⟩,
  ⟨4102674,4350132⟩,
  ⟨4102545,4350010⟩,
  ⟨4102416,4349888⟩,
  ⟨4102287,4349765⟩,
  ⟨4102158,4349643⟩,
  ⟨4102030,4349521⟩,
  ⟨4101901,4349399⟩,
  ⟨4101772,4349277⟩,
  ⟨4101643,4349154⟩,
  ⟨4101514,4349032⟩,
  ⟨4101386,4348910⟩,
  ⟨4101257,4348788⟩,
  ⟨4101129,4348666⟩,
  ⟨4101000,4348544⟩,
  ⟨4100871,4348423⟩,
  ⟨4100743,4348301⟩,
  ⟨4100614,4348179⟩,
  ⟨4100486,4348057⟩,
  ⟨4100357,4347935⟩,
  ⟨4100229,4347813⟩,
  ⟨4100101,4347692⟩,
  ⟨4099972,4347570⟩,
  ⟨4099844,4347448⟩,
  ⟨4099716,4347327⟩,
  ⟨4099587,4347205⟩,
  ⟨4099459,4347083⟩,
  ⟨4099331,4346962⟩,
  ⟨4099203,4346840⟩,
  ⟨4099075,4346719⟩,
  ⟨4098947,4346597⟩,
  ⟨4098819,4346476⟩
]

theorem screenA322300Block03584_03616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03584 screenA322300Boundary03616 screenA322300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3584 screenA322300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03616_03648 : List CellEndpoint := [
  ⟨4098691,4346355⟩,
  ⟨4098563,4346233⟩,
  ⟨4098435,4346112⟩,
  ⟨4098307,4345991⟩,
  ⟨4098179,4345869⟩,
  ⟨4098051,4345748⟩,
  ⟨4097923,4345627⟩,
  ⟨4097795,4345506⟩,
  ⟨4097668,4345385⟩,
  ⟨4097540,4345263⟩,
  ⟨4097412,4345142⟩,
  ⟨4097285,4345021⟩,
  ⟨4097157,4344900⟩,
  ⟨4097029,4344779⟩,
  ⟨4096902,4344658⟩,
  ⟨4096774,4344537⟩,
  ⟨4096647,4344417⟩,
  ⟨4096519,4344296⟩,
  ⟨4096392,4344175⟩,
  ⟨4096264,4344054⟩,
  ⟨4096137,4343933⟩,
  ⟨4096010,4343812⟩,
  ⟨4095882,4343692⟩,
  ⟨4095755,4343571⟩,
  ⟨4095628,4343450⟩,
  ⟨4095500,4343330⟩,
  ⟨4095373,4343209⟩,
  ⟨4095246,4343089⟩,
  ⟨4095119,4342968⟩,
  ⟨4094992,4342847⟩,
  ⟨4094865,4342727⟩,
  ⟨4094738,4342607⟩
]

theorem screenA322300Block03616_03648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03616 screenA322300Boundary03648 screenA322300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3616 screenA322300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03648_03680 : List CellEndpoint := [
  ⟨4094611,4342486⟩,
  ⟨4094484,4342366⟩,
  ⟨4094357,4342245⟩,
  ⟨4094230,4342125⟩,
  ⟨4094103,4342005⟩,
  ⟨4093976,4341884⟩,
  ⟨4093849,4341764⟩,
  ⟨4093723,4341644⟩,
  ⟨4093596,4341524⟩,
  ⟨4093469,4341404⟩,
  ⟨4093342,4341283⟩,
  ⟨4093216,4341163⟩,
  ⟨4093089,4341043⟩,
  ⟨4092962,4340923⟩,
  ⟨4092836,4340803⟩,
  ⟨4092709,4340683⟩,
  ⟨4092583,4340563⟩,
  ⟨4092456,4340443⟩,
  ⟨4092330,4340324⟩,
  ⟨4092203,4340204⟩,
  ⟨4092077,4340084⟩,
  ⟨4091951,4339964⟩,
  ⟨4091824,4339844⟩,
  ⟨4091698,4339724⟩,
  ⟨4091572,4339605⟩,
  ⟨4091446,4339485⟩,
  ⟨4091319,4339365⟩,
  ⟨4091193,4339246⟩,
  ⟨4091067,4339126⟩,
  ⟨4090941,4339007⟩,
  ⟨4090815,4338887⟩,
  ⟨4090689,4338768⟩
]

theorem screenA322300Block03648_03680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03648 screenA322300Boundary03680 screenA322300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3648 screenA322300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03680_03712 : List CellEndpoint := [
  ⟨4090563,4338648⟩,
  ⟨4090437,4338529⟩,
  ⟨4090311,4338409⟩,
  ⟨4090185,4338290⟩,
  ⟨4090059,4338171⟩,
  ⟨4089933,4338051⟩,
  ⟨4089807,4337932⟩,
  ⟨4089681,4337813⟩,
  ⟨4089556,4337693⟩,
  ⟨4089430,4337574⟩,
  ⟨4089304,4337455⟩,
  ⟨4089179,4337336⟩,
  ⟨4089053,4337217⟩,
  ⟨4088927,4337098⟩,
  ⟨4088802,4336979⟩,
  ⟨4088676,4336860⟩,
  ⟨4088551,4336741⟩,
  ⟨4088425,4336622⟩,
  ⟨4088300,4336503⟩,
  ⟨4088174,4336384⟩,
  ⟨4088049,4336265⟩,
  ⟨4087923,4336146⟩,
  ⟨4087798,4336027⟩,
  ⟨4087673,4335908⟩,
  ⟨4087547,4335790⟩,
  ⟨4087422,4335671⟩,
  ⟨4087297,4335552⟩,
  ⟨4087172,4335433⟩,
  ⟨4087047,4335315⟩,
  ⟨4086921,4335196⟩,
  ⟨4086796,4335078⟩,
  ⟨4086671,4334959⟩
]

theorem screenA322300Block03680_03712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03680 screenA322300Boundary03712 screenA322300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3680 screenA322300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03712_03744 : List CellEndpoint := [
  ⟨4086546,4334840⟩,
  ⟨4086421,4334722⟩,
  ⟨4086296,4334603⟩,
  ⟨4086171,4334485⟩,
  ⟨4086046,4334367⟩,
  ⟨4085921,4334248⟩,
  ⟨4085797,4334130⟩,
  ⟨4085672,4334011⟩,
  ⟨4085547,4333893⟩,
  ⟨4085422,4333775⟩,
  ⟨4085297,4333657⟩,
  ⟨4085173,4333538⟩,
  ⟨4085048,4333420⟩,
  ⟨4084923,4333302⟩,
  ⟨4084799,4333184⟩,
  ⟨4084674,4333066⟩,
  ⟨4084550,4332948⟩,
  ⟨4084425,4332830⟩,
  ⟨4084301,4332712⟩,
  ⟨4084176,4332594⟩,
  ⟨4084052,4332476⟩,
  ⟨4083927,4332358⟩,
  ⟨4083803,4332240⟩,
  ⟨4083678,4332122⟩,
  ⟨4083554,4332004⟩,
  ⟨4083430,4331886⟩,
  ⟨4083306,4331768⟩,
  ⟨4083181,4331651⟩,
  ⟨4083057,4331533⟩,
  ⟨4082933,4331415⟩,
  ⟨4082809,4331298⟩,
  ⟨4082685,4331180⟩
]

theorem screenA322300Block03712_03744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03712 screenA322300Boundary03744 screenA322300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3712 screenA322300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03744_03776 : List CellEndpoint := [
  ⟨4082561,4331062⟩,
  ⟨4082437,4330945⟩,
  ⟨4082313,4330827⟩,
  ⟨4082189,4330710⟩,
  ⟨4082065,4330592⟩,
  ⟨4081941,4330475⟩,
  ⟨4081817,4330357⟩,
  ⟨4081693,4330240⟩,
  ⟨4081569,4330122⟩,
  ⟨4081445,4330005⟩,
  ⟨4081321,4329888⟩,
  ⟨4081198,4329770⟩,
  ⟨4081074,4329653⟩,
  ⟨4080950,4329536⟩,
  ⟨4080827,4329419⟩,
  ⟨4080703,4329301⟩,
  ⟨4080579,4329184⟩,
  ⟨4080456,4329067⟩,
  ⟨4080332,4328950⟩,
  ⟨4080209,4328833⟩,
  ⟨4080085,4328716⟩,
  ⟨4079962,4328599⟩,
  ⟨4079838,4328482⟩,
  ⟨4079715,4328365⟩,
  ⟨4079591,4328248⟩,
  ⟨4079468,4328131⟩,
  ⟨4079345,4328014⟩,
  ⟨4079221,4327897⟩,
  ⟨4079098,4327780⟩,
  ⟨4078975,4327664⟩,
  ⟨4078852,4327547⟩,
  ⟨4078729,4327430⟩
]

theorem screenA322300Block03744_03776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03744 screenA322300Boundary03776 screenA322300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3744 screenA322300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03776_03808 : List CellEndpoint := [
  ⟨4078605,4327313⟩,
  ⟨4078482,4327197⟩,
  ⟨4078359,4327080⟩,
  ⟨4078236,4326963⟩,
  ⟨4078113,4326847⟩,
  ⟨4077990,4326730⟩,
  ⟨4077867,4326614⟩,
  ⟨4077744,4326497⟩,
  ⟨4077621,4326381⟩,
  ⟨4077498,4326264⟩,
  ⟨4077376,4326148⟩,
  ⟨4077253,4326031⟩,
  ⟨4077130,4325915⟩,
  ⟨4077007,4325799⟩,
  ⟨4076884,4325682⟩,
  ⟨4076762,4325566⟩,
  ⟨4076639,4325450⟩,
  ⟨4076516,4325333⟩,
  ⟨4076394,4325217⟩,
  ⟨4076271,4325101⟩,
  ⟨4076149,4324985⟩,
  ⟨4076026,4324869⟩,
  ⟨4075904,4324753⟩,
  ⟨4075781,4324637⟩,
  ⟨4075659,4324521⟩,
  ⟨4075536,4324405⟩,
  ⟨4075414,4324289⟩,
  ⟨4075292,4324173⟩,
  ⟨4075169,4324057⟩,
  ⟨4075047,4323941⟩,
  ⟨4074925,4323825⟩,
  ⟨4074802,4323709⟩
]

theorem screenA322300Block03776_03808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03776 screenA322300Boundary03808 screenA322300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3776 screenA322300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03808_03840 : List CellEndpoint := [
  ⟨4074680,4323593⟩,
  ⟨4074558,4323477⟩,
  ⟨4074436,4323362⟩,
  ⟨4074314,4323246⟩,
  ⟨4074192,4323130⟩,
  ⟨4074070,4323014⟩,
  ⟨4073947,4322899⟩,
  ⟨4073825,4322783⟩,
  ⟨4073703,4322668⟩,
  ⟨4073582,4322552⟩,
  ⟨4073460,4322436⟩,
  ⟨4073338,4322321⟩,
  ⟨4073216,4322205⟩,
  ⟨4073094,4322090⟩,
  ⟨4072972,4321974⟩,
  ⟨4072850,4321859⟩,
  ⟨4072729,4321744⟩,
  ⟨4072607,4321628⟩,
  ⟨4072485,4321513⟩,
  ⟨4072364,4321398⟩,
  ⟨4072242,4321282⟩,
  ⟨4072120,4321167⟩,
  ⟨4071999,4321052⟩,
  ⟨4071877,4320937⟩,
  ⟨4071756,4320822⟩,
  ⟨4071634,4320706⟩,
  ⟨4071513,4320591⟩,
  ⟨4071391,4320476⟩,
  ⟨4071270,4320361⟩,
  ⟨4071148,4320246⟩,
  ⟨4071027,4320131⟩,
  ⟨4070906,4320016⟩
]

theorem screenA322300Block03808_03840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03808 screenA322300Boundary03840 screenA322300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3808 screenA322300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03840_03872 : List CellEndpoint := [
  ⟨4070784,4319901⟩,
  ⟨4070663,4319786⟩,
  ⟨4070542,4319671⟩,
  ⟨4070421,4319556⟩,
  ⟨4070299,4319442⟩,
  ⟨4070178,4319327⟩,
  ⟨4070057,4319212⟩,
  ⟨4069936,4319097⟩,
  ⟨4069815,4318983⟩,
  ⟨4069694,4318868⟩,
  ⟨4069573,4318753⟩,
  ⟨4069452,4318639⟩,
  ⟨4069331,4318524⟩,
  ⟨4069210,4318409⟩,
  ⟨4069089,4318295⟩,
  ⟨4068968,4318180⟩,
  ⟨4068847,4318066⟩,
  ⟨4068727,4317951⟩,
  ⟨4068606,4317837⟩,
  ⟨4068485,4317722⟩,
  ⟨4068364,4317608⟩,
  ⟨4068244,4317493⟩,
  ⟨4068123,4317379⟩,
  ⟨4068002,4317265⟩,
  ⟨4067882,4317150⟩,
  ⟨4067761,4317036⟩,
  ⟨4067640,4316922⟩,
  ⟨4067520,4316808⟩,
  ⟨4067399,4316694⟩,
  ⟨4067279,4316579⟩,
  ⟨4067158,4316465⟩,
  ⟨4067038,4316351⟩
]

theorem screenA322300Block03840_03872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03840 screenA322300Boundary03872 screenA322300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3840 screenA322300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03872_03904 : List CellEndpoint := [
  ⟨4066918,4316237⟩,
  ⟨4066797,4316123⟩,
  ⟨4066677,4316009⟩,
  ⟨4066557,4315895⟩,
  ⟨4066436,4315781⟩,
  ⟨4066316,4315667⟩,
  ⟨4066196,4315553⟩,
  ⟨4066076,4315439⟩,
  ⟨4065955,4315325⟩,
  ⟨4065835,4315211⟩,
  ⟨4065715,4315098⟩,
  ⟨4065595,4314984⟩,
  ⟨4065475,4314870⟩,
  ⟨4065355,4314756⟩,
  ⟨4065235,4314643⟩,
  ⟨4065115,4314529⟩,
  ⟨4064995,4314415⟩,
  ⟨4064875,4314302⟩,
  ⟨4064755,4314188⟩,
  ⟨4064635,4314074⟩,
  ⟨4064515,4313961⟩,
  ⟨4064396,4313847⟩,
  ⟨4064276,4313734⟩,
  ⟨4064156,4313620⟩,
  ⟨4064036,4313507⟩,
  ⟨4063917,4313393⟩,
  ⟨4063797,4313280⟩,
  ⟨4063677,4313167⟩,
  ⟨4063558,4313053⟩,
  ⟨4063438,4312940⟩,
  ⟨4063318,4312827⟩,
  ⟨4063199,4312713⟩
]

theorem screenA322300Block03872_03904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03872 screenA322300Boundary03904 screenA322300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3872 screenA322300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03904_03936 : List CellEndpoint := [
  ⟨4063079,4312600⟩,
  ⟨4062960,4312487⟩,
  ⟨4062840,4312374⟩,
  ⟨4062721,4312261⟩,
  ⟨4062601,4312147⟩,
  ⟨4062482,4312034⟩,
  ⟨4062363,4311921⟩,
  ⟨4062243,4311808⟩,
  ⟨4062124,4311695⟩,
  ⟨4062005,4311582⟩,
  ⟨4061886,4311469⟩,
  ⟨4061766,4311356⟩,
  ⟨4061647,4311243⟩,
  ⟨4061528,4311130⟩,
  ⟨4061409,4311018⟩,
  ⟨4061290,4310905⟩,
  ⟨4061171,4310792⟩,
  ⟨4061052,4310679⟩,
  ⟨4060933,4310566⟩,
  ⟨4060814,4310454⟩,
  ⟨4060695,4310341⟩,
  ⟨4060576,4310228⟩,
  ⟨4060457,4310115⟩,
  ⟨4060338,4310003⟩,
  ⟨4060219,4309890⟩,
  ⟨4060100,4309778⟩,
  ⟨4059981,4309665⟩,
  ⟨4059863,4309553⟩,
  ⟨4059744,4309440⟩,
  ⟨4059625,4309328⟩,
  ⟨4059506,4309215⟩,
  ⟨4059388,4309103⟩
]

theorem screenA322300Block03904_03936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03904 screenA322300Boundary03936 screenA322300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3904 screenA322300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03936_03968 : List CellEndpoint := [
  ⟨4059269,4308990⟩,
  ⟨4059150,4308878⟩,
  ⟨4059032,4308766⟩,
  ⟨4058913,4308653⟩,
  ⟨4058795,4308541⟩,
  ⟨4058676,4308429⟩,
  ⟨4058558,4308316⟩,
  ⟨4058439,4308204⟩,
  ⟨4058321,4308092⟩,
  ⟨4058202,4307980⟩,
  ⟨4058084,4307868⟩,
  ⟨4057966,4307755⟩,
  ⟨4057847,4307643⟩,
  ⟨4057729,4307531⟩,
  ⟨4057611,4307419⟩,
  ⟨4057493,4307307⟩,
  ⟨4057374,4307195⟩,
  ⟨4057256,4307083⟩,
  ⟨4057138,4306971⟩,
  ⟨4057020,4306859⟩,
  ⟨4056902,4306748⟩,
  ⟨4056784,4306636⟩,
  ⟨4056666,4306524⟩,
  ⟨4056548,4306412⟩,
  ⟨4056430,4306300⟩,
  ⟨4056312,4306188⟩,
  ⟨4056194,4306077⟩,
  ⟨4056076,4305965⟩,
  ⟨4055958,4305853⟩,
  ⟨4055840,4305742⟩,
  ⟨4055722,4305630⟩,
  ⟨4055604,4305518⟩
]

theorem screenA322300Block03936_03968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03936 screenA322300Boundary03968 screenA322300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3936 screenA322300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03968_04000 : List CellEndpoint := [
  ⟨4055486,4305407⟩,
  ⟨4055369,4305295⟩,
  ⟨4055251,4305184⟩,
  ⟨4055133,4305072⟩,
  ⟨4055016,4304961⟩,
  ⟨4054898,4304849⟩,
  ⟨4054780,4304738⟩,
  ⟨4054663,4304626⟩,
  ⟨4054545,4304515⟩,
  ⟨4054428,4304404⟩,
  ⟨4054310,4304292⟩,
  ⟨4054193,4304181⟩,
  ⟨4054075,4304070⟩,
  ⟨4053958,4303959⟩,
  ⟨4053840,4303847⟩,
  ⟨4053723,4303736⟩,
  ⟨4053605,4303625⟩,
  ⟨4053488,4303514⟩,
  ⟨4053371,4303403⟩,
  ⟨4053253,4303292⟩,
  ⟨4053136,4303180⟩,
  ⟨4053019,4303069⟩,
  ⟨4052902,4302958⟩,
  ⟨4052785,4302847⟩,
  ⟨4052667,4302736⟩,
  ⟨4052550,4302625⟩,
  ⟨4052433,4302515⟩,
  ⟨4052316,4302404⟩,
  ⟨4052199,4302293⟩,
  ⟨4052082,4302182⟩,
  ⟨4051965,4302071⟩,
  ⟨4051848,4301960⟩
]

theorem screenA322300Block03968_04000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03968 screenA322300Boundary04000 screenA322300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3968 screenA322300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04000_04032 : List CellEndpoint := [
  ⟨4051731,4301849⟩,
  ⟨4051614,4301739⟩,
  ⟨4051497,4301628⟩,
  ⟨4051380,4301517⟩,
  ⟨4051264,4301407⟩,
  ⟨4051147,4301296⟩,
  ⟨4051030,4301185⟩,
  ⟨4050913,4301075⟩,
  ⟨4050796,4300964⟩,
  ⟨4050680,4300854⟩,
  ⟨4050563,4300743⟩,
  ⟨4050446,4300633⟩,
  ⟨4050330,4300522⟩,
  ⟨4050213,4300412⟩,
  ⟨4050097,4300301⟩,
  ⟨4049980,4300191⟩,
  ⟨4049864,4300080⟩,
  ⟨4049747,4299970⟩,
  ⟨4049631,4299860⟩,
  ⟨4049514,4299750⟩,
  ⟨4049398,4299639⟩,
  ⟨4049281,4299529⟩,
  ⟨4049165,4299419⟩,
  ⟨4049049,4299309⟩,
  ⟨4048932,4299198⟩,
  ⟨4048816,4299088⟩,
  ⟨4048700,4298978⟩,
  ⟨4048583,4298868⟩,
  ⟨4048467,4298758⟩,
  ⟨4048351,4298648⟩,
  ⟨4048235,4298538⟩,
  ⟨4048119,4298428⟩
]

theorem screenA322300Block04000_04032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04000 screenA322300Boundary04032 screenA322300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4000 screenA322300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04032_04064 : List CellEndpoint := [
  ⟨4048003,4298318⟩,
  ⟨4047886,4298208⟩,
  ⟨4047770,4298098⟩,
  ⟨4047654,4297988⟩,
  ⟨4047538,4297878⟩,
  ⟨4047422,4297768⟩,
  ⟨4047306,4297659⟩,
  ⟨4047190,4297549⟩,
  ⟨4047075,4297439⟩,
  ⟨4046959,4297329⟩,
  ⟨4046843,4297219⟩,
  ⟨4046727,4297110⟩,
  ⟨4046611,4297000⟩,
  ⟨4046495,4296890⟩,
  ⟨4046380,4296781⟩,
  ⟨4046264,4296671⟩,
  ⟨4046148,4296562⟩,
  ⟨4046033,4296452⟩,
  ⟨4045917,4296342⟩,
  ⟨4045801,4296233⟩,
  ⟨4045686,4296123⟩,
  ⟨4045570,4296014⟩,
  ⟨4045454,4295905⟩,
  ⟨4045339,4295795⟩,
  ⟨4045223,4295686⟩,
  ⟨4045108,4295576⟩,
  ⟨4044993,4295467⟩,
  ⟨4044877,4295358⟩,
  ⟨4044762,4295248⟩,
  ⟨4044646,4295139⟩,
  ⟨4044531,4295030⟩,
  ⟨4044416,4294921⟩
]

theorem screenA322300Block04032_04064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04032 screenA322300Boundary04064 screenA322300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4032 screenA322300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04064_04096 : List CellEndpoint := [
  ⟨4044300,4294812⟩,
  ⟨4044185,4294702⟩,
  ⟨4044070,4294593⟩,
  ⟨4043955,4294484⟩,
  ⟨4043839,4294375⟩,
  ⟨4043724,4294266⟩,
  ⟨4043609,4294157⟩,
  ⟨4043494,4294048⟩,
  ⟨4043379,4293939⟩,
  ⟨4043264,4293830⟩,
  ⟨4043149,4293721⟩,
  ⟨4043034,4293612⟩,
  ⟨4042919,4293503⟩,
  ⟨4042804,4293394⟩,
  ⟨4042689,4293285⟩,
  ⟨4042574,4293177⟩,
  ⟨4042459,4293068⟩,
  ⟨4042344,4292959⟩,
  ⟨4042229,4292850⟩,
  ⟨4042115,4292741⟩,
  ⟨4042000,4292633⟩,
  ⟨4041885,4292524⟩,
  ⟨4041770,4292415⟩,
  ⟨4041656,4292307⟩,
  ⟨4041541,4292198⟩,
  ⟨4041426,4292090⟩,
  ⟨4041312,4291981⟩,
  ⟨4041197,4291872⟩,
  ⟨4041082,4291764⟩,
  ⟨4040968,4291655⟩,
  ⟨4040853,4291547⟩,
  ⟨4040739,4291439⟩
]

theorem screenA322300Block04064_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04064 screenA322300Boundary04096 screenA322300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4064 screenA322300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03584_03648 : List CellEndpoint := screenA322300Rows03584_03616++screenA322300Rows03616_03648
theorem screenA322300Block03584_03648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03584 screenA322300Boundary03648 screenA322300Rows03584_03648 :=
  screenA322300Block03584_03616.append screenA322300Block03616_03648

def screenA322300Rows03648_03712 : List CellEndpoint := screenA322300Rows03648_03680++screenA322300Rows03680_03712
theorem screenA322300Block03648_03712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03648 screenA322300Boundary03712 screenA322300Rows03648_03712 :=
  screenA322300Block03648_03680.append screenA322300Block03680_03712

def screenA322300Rows03584_03712 : List CellEndpoint := screenA322300Rows03584_03648++screenA322300Rows03648_03712
theorem screenA322300Block03584_03712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03584 screenA322300Boundary03712 screenA322300Rows03584_03712 :=
  screenA322300Block03584_03648.append screenA322300Block03648_03712

def screenA322300Rows03712_03776 : List CellEndpoint := screenA322300Rows03712_03744++screenA322300Rows03744_03776
theorem screenA322300Block03712_03776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03712 screenA322300Boundary03776 screenA322300Rows03712_03776 :=
  screenA322300Block03712_03744.append screenA322300Block03744_03776

def screenA322300Rows03776_03840 : List CellEndpoint := screenA322300Rows03776_03808++screenA322300Rows03808_03840
theorem screenA322300Block03776_03840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03776 screenA322300Boundary03840 screenA322300Rows03776_03840 :=
  screenA322300Block03776_03808.append screenA322300Block03808_03840

def screenA322300Rows03712_03840 : List CellEndpoint := screenA322300Rows03712_03776++screenA322300Rows03776_03840
theorem screenA322300Block03712_03840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03712 screenA322300Boundary03840 screenA322300Rows03712_03840 :=
  screenA322300Block03712_03776.append screenA322300Block03776_03840

def screenA322300Rows03584_03840 : List CellEndpoint := screenA322300Rows03584_03712++screenA322300Rows03712_03840
theorem screenA322300Block03584_03840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03584 screenA322300Boundary03840 screenA322300Rows03584_03840 :=
  screenA322300Block03584_03712.append screenA322300Block03712_03840

def screenA322300Rows03840_03904 : List CellEndpoint := screenA322300Rows03840_03872++screenA322300Rows03872_03904
theorem screenA322300Block03840_03904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03840 screenA322300Boundary03904 screenA322300Rows03840_03904 :=
  screenA322300Block03840_03872.append screenA322300Block03872_03904

def screenA322300Rows03904_03968 : List CellEndpoint := screenA322300Rows03904_03936++screenA322300Rows03936_03968
theorem screenA322300Block03904_03968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03904 screenA322300Boundary03968 screenA322300Rows03904_03968 :=
  screenA322300Block03904_03936.append screenA322300Block03936_03968

def screenA322300Rows03840_03968 : List CellEndpoint := screenA322300Rows03840_03904++screenA322300Rows03904_03968
theorem screenA322300Block03840_03968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03840 screenA322300Boundary03968 screenA322300Rows03840_03968 :=
  screenA322300Block03840_03904.append screenA322300Block03904_03968

def screenA322300Rows03968_04032 : List CellEndpoint := screenA322300Rows03968_04000++screenA322300Rows04000_04032
theorem screenA322300Block03968_04032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03968 screenA322300Boundary04032 screenA322300Rows03968_04032 :=
  screenA322300Block03968_04000.append screenA322300Block04000_04032

def screenA322300Rows04032_04096 : List CellEndpoint := screenA322300Rows04032_04064++screenA322300Rows04064_04096
theorem screenA322300Block04032_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04032 screenA322300Boundary04096 screenA322300Rows04032_04096 :=
  screenA322300Block04032_04064.append screenA322300Block04064_04096

def screenA322300Rows03968_04096 : List CellEndpoint := screenA322300Rows03968_04032++screenA322300Rows04032_04096
theorem screenA322300Block03968_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03968 screenA322300Boundary04096 screenA322300Rows03968_04096 :=
  screenA322300Block03968_04032.append screenA322300Block04032_04096

def screenA322300Rows03840_04096 : List CellEndpoint := screenA322300Rows03840_03968++screenA322300Rows03968_04096
theorem screenA322300Block03840_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03840 screenA322300Boundary04096 screenA322300Rows03840_04096 :=
  screenA322300Block03840_03968.append screenA322300Block03968_04096

def screenA322300Rows03584_04096 : List CellEndpoint := screenA322300Rows03584_03840++screenA322300Rows03840_04096
theorem screenA322300Block03584_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03584 screenA322300Boundary04096 screenA322300Rows03584_04096 :=
  screenA322300Block03584_03840.append screenA322300Block03840_04096

end V8.RealModel.ScreenGrid
