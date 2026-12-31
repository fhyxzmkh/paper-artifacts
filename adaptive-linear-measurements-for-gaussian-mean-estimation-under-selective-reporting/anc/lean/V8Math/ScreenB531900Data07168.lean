import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows07168_07200 : List CellEndpoint := [
  ⟨3901102,4159569⟩,
  ⟨3901034,4159505⟩,
  ⟨3900967,4159441⟩,
  ⟨3900899,4159378⟩,
  ⟨3900831,4159314⟩,
  ⟨3900764,4159250⟩,
  ⟨3900696,4159187⟩,
  ⟨3900628,4159123⟩,
  ⟨3900561,4159059⟩,
  ⟨3900493,4158996⟩,
  ⟨3900425,4158932⟩,
  ⟨3900358,4158868⟩,
  ⟨3900290,4158805⟩,
  ⟨3900222,4158741⟩,
  ⟨3900155,4158677⟩,
  ⟨3900087,4158614⟩,
  ⟨3900020,4158550⟩,
  ⟨3899952,4158487⟩,
  ⟨3899884,4158423⟩,
  ⟨3899817,4158359⟩,
  ⟨3899749,4158296⟩,
  ⟨3899682,4158232⟩,
  ⟨3899614,4158169⟩,
  ⟨3899547,4158105⟩,
  ⟨3899479,4158042⟩,
  ⟨3899412,4157978⟩,
  ⟨3899344,4157915⟩,
  ⟨3899277,4157851⟩,
  ⟨3899209,4157787⟩,
  ⟨3899142,4157724⟩,
  ⟨3899074,4157660⟩,
  ⟨3899007,4157597⟩
]

theorem screenB531900Block07168_07200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary07200 screenB531900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7168 screenB531900Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07200_07232 : List CellEndpoint := [
  ⟨3898939,4157533⟩,
  ⟨3898872,4157470⟩,
  ⟨3898804,4157407⟩,
  ⟨3898737,4157343⟩,
  ⟨3898669,4157280⟩,
  ⟨3898602,4157216⟩,
  ⟨3898535,4157153⟩,
  ⟨3898467,4157089⟩,
  ⟨3898400,4157026⟩,
  ⟨3898332,4156963⟩,
  ⟨3898265,4156899⟩,
  ⟨3898198,4156836⟩,
  ⟨3898130,4156772⟩,
  ⟨3898063,4156709⟩,
  ⟨3897995,4156646⟩,
  ⟨3897928,4156582⟩,
  ⟨3897861,4156519⟩,
  ⟨3897793,4156456⟩,
  ⟨3897726,4156392⟩,
  ⟨3897659,4156329⟩,
  ⟨3897591,4156266⟩,
  ⟨3897524,4156202⟩,
  ⟨3897457,4156139⟩,
  ⟨3897390,4156076⟩,
  ⟨3897322,4156012⟩,
  ⟨3897255,4155949⟩,
  ⟨3897188,4155886⟩,
  ⟨3897121,4155822⟩,
  ⟨3897053,4155759⟩,
  ⟨3896986,4155696⟩,
  ⟨3896919,4155633⟩,
  ⟨3896852,4155569⟩
]

theorem screenB531900Block07200_07232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07200 screenB531900Boundary07232 screenB531900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7200 screenB531900Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07232_07264 : List CellEndpoint := [
  ⟨3896784,4155506⟩,
  ⟨3896717,4155443⟩,
  ⟨3896650,4155380⟩,
  ⟨3896583,4155317⟩,
  ⟨3896516,4155253⟩,
  ⟨3896449,4155190⟩,
  ⟨3896381,4155127⟩,
  ⟨3896314,4155064⟩,
  ⟨3896247,4155001⟩,
  ⟨3896180,4154938⟩,
  ⟨3896113,4154874⟩,
  ⟨3896046,4154811⟩,
  ⟨3895979,4154748⟩,
  ⟨3895911,4154685⟩,
  ⟨3895844,4154622⟩,
  ⟨3895777,4154559⟩,
  ⟨3895710,4154496⟩,
  ⟨3895643,4154433⟩,
  ⟨3895576,4154369⟩,
  ⟨3895509,4154306⟩,
  ⟨3895442,4154243⟩,
  ⟨3895375,4154180⟩,
  ⟨3895308,4154117⟩,
  ⟨3895241,4154054⟩,
  ⟨3895174,4153991⟩,
  ⟨3895107,4153928⟩,
  ⟨3895040,4153865⟩,
  ⟨3894973,4153802⟩,
  ⟨3894906,4153739⟩,
  ⟨3894839,4153676⟩,
  ⟨3894772,4153613⟩,
  ⟨3894705,4153550⟩
]

theorem screenB531900Block07232_07264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07232 screenB531900Boundary07264 screenB531900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7232 screenB531900Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07264_07296 : List CellEndpoint := [
  ⟨3894638,4153487⟩,
  ⟨3894571,4153424⟩,
  ⟨3894504,4153361⟩,
  ⟨3894437,4153298⟩,
  ⟨3894370,4153235⟩,
  ⟨3894303,4153172⟩,
  ⟨3894237,4153109⟩,
  ⟨3894170,4153046⟩,
  ⟨3894103,4152984⟩,
  ⟨3894036,4152921⟩,
  ⟨3893969,4152858⟩,
  ⟨3893902,4152795⟩,
  ⟨3893835,4152732⟩,
  ⟨3893768,4152669⟩,
  ⟨3893702,4152606⟩,
  ⟨3893635,4152543⟩,
  ⟨3893568,4152481⟩,
  ⟨3893501,4152418⟩,
  ⟨3893434,4152355⟩,
  ⟨3893368,4152292⟩,
  ⟨3893301,4152229⟩,
  ⟨3893234,4152166⟩,
  ⟨3893167,4152104⟩,
  ⟨3893100,4152041⟩,
  ⟨3893034,4151978⟩,
  ⟨3892967,4151915⟩,
  ⟨3892900,4151852⟩,
  ⟨3892833,4151790⟩,
  ⟨3892767,4151727⟩,
  ⟨3892700,4151664⟩,
  ⟨3892633,4151601⟩,
  ⟨3892567,4151539⟩
]

theorem screenB531900Block07264_07296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07264 screenB531900Boundary07296 screenB531900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7264 screenB531900Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07296_07328 : List CellEndpoint := [
  ⟨3892500,4151476⟩,
  ⟨3892433,4151413⟩,
  ⟨3892367,4151350⟩,
  ⟨3892300,4151288⟩,
  ⟨3892233,4151225⟩,
  ⟨3892167,4151162⟩,
  ⟨3892100,4151100⟩,
  ⟨3892033,4151037⟩,
  ⟨3891967,4150974⟩,
  ⟨3891900,4150912⟩,
  ⟨3891833,4150849⟩,
  ⟨3891767,4150786⟩,
  ⟨3891700,4150724⟩,
  ⟨3891634,4150661⟩,
  ⟨3891567,4150599⟩,
  ⟨3891500,4150536⟩,
  ⟨3891434,4150473⟩,
  ⟨3891367,4150411⟩,
  ⟨3891301,4150348⟩,
  ⟨3891234,4150286⟩,
  ⟨3891168,4150223⟩,
  ⟨3891101,4150160⟩,
  ⟨3891034,4150098⟩,
  ⟨3890968,4150035⟩,
  ⟨3890901,4149973⟩,
  ⟨3890835,4149910⟩,
  ⟨3890768,4149848⟩,
  ⟨3890702,4149785⟩,
  ⟨3890635,4149723⟩,
  ⟨3890569,4149660⟩,
  ⟨3890503,4149598⟩,
  ⟨3890436,4149535⟩
]

theorem screenB531900Block07296_07328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07296 screenB531900Boundary07328 screenB531900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7296 screenB531900Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07328_07360 : List CellEndpoint := [
  ⟨3890370,4149473⟩,
  ⟨3890303,4149410⟩,
  ⟨3890237,4149348⟩,
  ⟨3890170,4149285⟩,
  ⟨3890104,4149223⟩,
  ⟨3890038,4149160⟩,
  ⟨3889971,4149098⟩,
  ⟨3889905,4149035⟩,
  ⟨3889838,4148973⟩,
  ⟨3889772,4148911⟩,
  ⟨3889706,4148848⟩,
  ⟨3889639,4148786⟩,
  ⟨3889573,4148723⟩,
  ⟨3889507,4148661⟩,
  ⟨3889440,4148599⟩,
  ⟨3889374,4148536⟩,
  ⟨3889308,4148474⟩,
  ⟨3889241,4148412⟩,
  ⟨3889175,4148349⟩,
  ⟨3889109,4148287⟩,
  ⟨3889042,4148225⟩,
  ⟨3888976,4148162⟩,
  ⟨3888910,4148100⟩,
  ⟨3888844,4148038⟩,
  ⟨3888777,4147975⟩,
  ⟨3888711,4147913⟩,
  ⟨3888645,4147851⟩,
  ⟨3888579,4147789⟩,
  ⟨3888512,4147726⟩,
  ⟨3888446,4147664⟩,
  ⟨3888380,4147602⟩,
  ⟨3888314,4147539⟩
]

theorem screenB531900Block07328_07360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07328 screenB531900Boundary07360 screenB531900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7328 screenB531900Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07360_07392 : List CellEndpoint := [
  ⟨3888248,4147477⟩,
  ⟨3888181,4147415⟩,
  ⟨3888115,4147353⟩,
  ⟨3888049,4147291⟩,
  ⟨3887983,4147228⟩,
  ⟨3887917,4147166⟩,
  ⟨3887851,4147104⟩,
  ⟨3887784,4147042⟩,
  ⟨3887718,4146980⟩,
  ⟨3887652,4146917⟩,
  ⟨3887586,4146855⟩,
  ⟨3887520,4146793⟩,
  ⟨3887454,4146731⟩,
  ⟨3887388,4146669⟩,
  ⟨3887322,4146607⟩,
  ⟨3887256,4146545⟩,
  ⟨3887189,4146482⟩,
  ⟨3887123,4146420⟩,
  ⟨3887057,4146358⟩,
  ⟨3886991,4146296⟩,
  ⟨3886925,4146234⟩,
  ⟨3886859,4146172⟩,
  ⟨3886793,4146110⟩,
  ⟨3886727,4146048⟩,
  ⟨3886661,4145986⟩,
  ⟨3886595,4145924⟩,
  ⟨3886529,4145862⟩,
  ⟨3886463,4145800⟩,
  ⟨3886397,4145738⟩,
  ⟨3886331,4145676⟩,
  ⟨3886265,4145614⟩,
  ⟨3886199,4145552⟩
]

theorem screenB531900Block07360_07392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07360 screenB531900Boundary07392 screenB531900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7360 screenB531900Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07392_07424 : List CellEndpoint := [
  ⟨3886133,4145490⟩,
  ⟨3886067,4145428⟩,
  ⟨3886002,4145366⟩,
  ⟨3885936,4145304⟩,
  ⟨3885870,4145242⟩,
  ⟨3885804,4145180⟩,
  ⟨3885738,4145118⟩,
  ⟨3885672,4145056⟩,
  ⟨3885606,4144994⟩,
  ⟨3885540,4144932⟩,
  ⟨3885474,4144870⟩,
  ⟨3885409,4144808⟩,
  ⟨3885343,4144746⟩,
  ⟨3885277,4144684⟩,
  ⟨3885211,4144622⟩,
  ⟨3885145,4144561⟩,
  ⟨3885079,4144499⟩,
  ⟨3885014,4144437⟩,
  ⟨3884948,4144375⟩,
  ⟨3884882,4144313⟩,
  ⟨3884816,4144251⟩,
  ⟨3884750,4144189⟩,
  ⟨3884685,4144128⟩,
  ⟨3884619,4144066⟩,
  ⟨3884553,4144004⟩,
  ⟨3884487,4143942⟩,
  ⟨3884422,4143880⟩,
  ⟨3884356,4143819⟩,
  ⟨3884290,4143757⟩,
  ⟨3884224,4143695⟩,
  ⟨3884159,4143633⟩,
  ⟨3884093,4143572⟩
]

theorem screenB531900Block07392_07424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07392 screenB531900Boundary07424 screenB531900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7392 screenB531900Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07424_07456 : List CellEndpoint := [
  ⟨3884027,4143510⟩,
  ⟨3883962,4143448⟩,
  ⟨3883896,4143386⟩,
  ⟨3883830,4143325⟩,
  ⟨3883764,4143263⟩,
  ⟨3883699,4143201⟩,
  ⟨3883633,4143139⟩,
  ⟨3883567,4143078⟩,
  ⟨3883502,4143016⟩,
  ⟨3883436,4142954⟩,
  ⟨3883371,4142893⟩,
  ⟨3883305,4142831⟩,
  ⟨3883239,4142769⟩,
  ⟨3883174,4142708⟩,
  ⟨3883108,4142646⟩,
  ⟨3883043,4142584⟩,
  ⟨3882977,4142523⟩,
  ⟨3882911,4142461⟩,
  ⟨3882846,4142399⟩,
  ⟨3882780,4142338⟩,
  ⟨3882715,4142276⟩,
  ⟨3882649,4142215⟩,
  ⟨3882584,4142153⟩,
  ⟨3882518,4142091⟩,
  ⟨3882453,4142030⟩,
  ⟨3882387,4141968⟩,
  ⟨3882322,4141907⟩,
  ⟨3882256,4141845⟩,
  ⟨3882191,4141784⟩,
  ⟨3882125,4141722⟩,
  ⟨3882060,4141661⟩,
  ⟨3881994,4141599⟩
]

theorem screenB531900Block07424_07456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07424 screenB531900Boundary07456 screenB531900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7424 screenB531900Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07456_07488 : List CellEndpoint := [
  ⟨3881929,4141538⟩,
  ⟨3881863,4141476⟩,
  ⟨3881798,4141415⟩,
  ⟨3881732,4141353⟩,
  ⟨3881667,4141292⟩,
  ⟨3881602,4141230⟩,
  ⟨3881536,4141169⟩,
  ⟨3881471,4141107⟩,
  ⟨3881405,4141046⟩,
  ⟨3881340,4140984⟩,
  ⟨3881275,4140923⟩,
  ⟨3881209,4140861⟩,
  ⟨3881144,4140800⟩,
  ⟨3881078,4140738⟩,
  ⟨3881013,4140677⟩,
  ⟨3880948,4140616⟩,
  ⟨3880882,4140554⟩,
  ⟨3880817,4140493⟩,
  ⟨3880752,4140431⟩,
  ⟨3880686,4140370⟩,
  ⟨3880621,4140309⟩,
  ⟨3880556,4140247⟩,
  ⟨3880491,4140186⟩,
  ⟨3880425,4140125⟩,
  ⟨3880360,4140063⟩,
  ⟨3880295,4140002⟩,
  ⟨3880229,4139941⟩,
  ⟨3880164,4139879⟩,
  ⟨3880099,4139818⟩,
  ⟨3880034,4139757⟩,
  ⟨3879969,4139695⟩,
  ⟨3879903,4139634⟩
]

theorem screenB531900Block07456_07488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07456 screenB531900Boundary07488 screenB531900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7456 screenB531900Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07488_07520 : List CellEndpoint := [
  ⟨3879838,4139573⟩,
  ⟨3879773,4139512⟩,
  ⟨3879708,4139450⟩,
  ⟨3879642,4139389⟩,
  ⟨3879577,4139328⟩,
  ⟨3879512,4139267⟩,
  ⟨3879447,4139205⟩,
  ⟨3879382,4139144⟩,
  ⟨3879317,4139083⟩,
  ⟨3879251,4139022⟩,
  ⟨3879186,4138961⟩,
  ⟨3879121,4138899⟩,
  ⟨3879056,4138838⟩,
  ⟨3878991,4138777⟩,
  ⟨3878926,4138716⟩,
  ⟨3878861,4138655⟩,
  ⟨3878796,4138593⟩,
  ⟨3878731,4138532⟩,
  ⟨3878665,4138471⟩,
  ⟨3878600,4138410⟩,
  ⟨3878535,4138349⟩,
  ⟨3878470,4138288⟩,
  ⟨3878405,4138227⟩,
  ⟨3878340,4138165⟩,
  ⟨3878275,4138104⟩,
  ⟨3878210,4138043⟩,
  ⟨3878145,4137982⟩,
  ⟨3878080,4137921⟩,
  ⟨3878015,4137860⟩,
  ⟨3877950,4137799⟩,
  ⟨3877885,4137738⟩,
  ⟨3877820,4137677⟩
]

theorem screenB531900Block07488_07520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07488 screenB531900Boundary07520 screenB531900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7488 screenB531900Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07520_07552 : List CellEndpoint := [
  ⟨3877755,4137616⟩,
  ⟨3877690,4137555⟩,
  ⟨3877625,4137494⟩,
  ⟨3877560,4137433⟩,
  ⟨3877495,4137372⟩,
  ⟨3877430,4137311⟩,
  ⟨3877365,4137250⟩,
  ⟨3877300,4137189⟩,
  ⟨3877236,4137128⟩,
  ⟨3877171,4137067⟩,
  ⟨3877106,4137006⟩,
  ⟨3877041,4136945⟩,
  ⟨3876976,4136884⟩,
  ⟨3876911,4136823⟩,
  ⟨3876846,4136762⟩,
  ⟨3876781,4136701⟩,
  ⟨3876716,4136640⟩,
  ⟨3876652,4136579⟩,
  ⟨3876587,4136518⟩,
  ⟨3876522,4136457⟩,
  ⟨3876457,4136396⟩,
  ⟨3876392,4136336⟩,
  ⟨3876327,4136275⟩,
  ⟨3876263,4136214⟩,
  ⟨3876198,4136153⟩,
  ⟨3876133,4136092⟩,
  ⟨3876068,4136031⟩,
  ⟨3876004,4135970⟩,
  ⟨3875939,4135909⟩,
  ⟨3875874,4135849⟩,
  ⟨3875809,4135788⟩,
  ⟨3875744,4135727⟩
]

theorem screenB531900Block07520_07552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07520 screenB531900Boundary07552 screenB531900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7520 screenB531900Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07552_07584 : List CellEndpoint := [
  ⟨3875680,4135666⟩,
  ⟨3875615,4135605⟩,
  ⟨3875550,4135545⟩,
  ⟨3875486,4135484⟩,
  ⟨3875421,4135423⟩,
  ⟨3875356,4135362⟩,
  ⟨3875291,4135301⟩,
  ⟨3875227,4135241⟩,
  ⟨3875162,4135180⟩,
  ⟨3875097,4135119⟩,
  ⟨3875033,4135058⟩,
  ⟨3874968,4134998⟩,
  ⟨3874903,4134937⟩,
  ⟨3874839,4134876⟩,
  ⟨3874774,4134816⟩,
  ⟨3874710,4134755⟩,
  ⟨3874645,4134694⟩,
  ⟨3874580,4134633⟩,
  ⟨3874516,4134573⟩,
  ⟨3874451,4134512⟩,
  ⟨3874386,4134451⟩,
  ⟨3874322,4134391⟩,
  ⟨3874257,4134330⟩,
  ⟨3874193,4134269⟩,
  ⟨3874128,4134209⟩,
  ⟨3874064,4134148⟩,
  ⟨3873999,4134088⟩,
  ⟨3873935,4134027⟩,
  ⟨3873870,4133966⟩,
  ⟨3873806,4133906⟩,
  ⟨3873741,4133845⟩,
  ⟨3873676,4133785⟩
]

theorem screenB531900Block07552_07584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07552 screenB531900Boundary07584 screenB531900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7552 screenB531900Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07584_07616 : List CellEndpoint := [
  ⟨3873612,4133724⟩,
  ⟨3873547,4133663⟩,
  ⟨3873483,4133603⟩,
  ⟨3873419,4133542⟩,
  ⟨3873354,4133482⟩,
  ⟨3873290,4133421⟩,
  ⟨3873225,4133361⟩,
  ⟨3873161,4133300⟩,
  ⟨3873096,4133240⟩,
  ⟨3873032,4133179⟩,
  ⟨3872967,4133119⟩,
  ⟨3872903,4133058⟩,
  ⟨3872839,4132998⟩,
  ⟨3872774,4132937⟩,
  ⟨3872710,4132877⟩,
  ⟨3872645,4132816⟩,
  ⟨3872581,4132756⟩,
  ⟨3872517,4132695⟩,
  ⟨3872452,4132635⟩,
  ⟨3872388,4132574⟩,
  ⟨3872323,4132514⟩,
  ⟨3872259,4132453⟩,
  ⟨3872195,4132393⟩,
  ⟨3872130,4132333⟩,
  ⟨3872066,4132272⟩,
  ⟨3872002,4132212⟩,
  ⟨3871937,4132151⟩,
  ⟨3871873,4132091⟩,
  ⟨3871809,4132031⟩,
  ⟨3871745,4131970⟩,
  ⟨3871680,4131910⟩,
  ⟨3871616,4131850⟩
]

theorem screenB531900Block07584_07616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07584 screenB531900Boundary07616 screenB531900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7584 screenB531900Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07616_07648 : List CellEndpoint := [
  ⟨3871552,4131789⟩,
  ⟨3871487,4131729⟩,
  ⟨3871423,4131668⟩,
  ⟨3871359,4131608⟩,
  ⟨3871295,4131548⟩,
  ⟨3871230,4131487⟩,
  ⟨3871166,4131427⟩,
  ⟨3871102,4131367⟩,
  ⟨3871038,4131307⟩,
  ⟨3870974,4131246⟩,
  ⟨3870909,4131186⟩,
  ⟨3870845,4131126⟩,
  ⟨3870781,4131065⟩,
  ⟨3870717,4131005⟩,
  ⟨3870653,4130945⟩,
  ⟨3870588,4130885⟩,
  ⟨3870524,4130824⟩,
  ⟨3870460,4130764⟩,
  ⟨3870396,4130704⟩,
  ⟨3870332,4130644⟩,
  ⟨3870268,4130584⟩,
  ⟨3870204,4130523⟩,
  ⟨3870139,4130463⟩,
  ⟨3870075,4130403⟩,
  ⟨3870011,4130343⟩,
  ⟨3869947,4130283⟩,
  ⟨3869883,4130222⟩,
  ⟨3869819,4130162⟩,
  ⟨3869755,4130102⟩,
  ⟨3869691,4130042⟩,
  ⟨3869627,4129982⟩,
  ⟨3869563,4129922⟩
]

theorem screenB531900Block07616_07648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07616 screenB531900Boundary07648 screenB531900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7616 screenB531900Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07648_07680 : List CellEndpoint := [
  ⟨3869499,4129862⟩,
  ⟨3869435,4129801⟩,
  ⟨3869371,4129741⟩,
  ⟨3869307,4129681⟩,
  ⟨3869243,4129621⟩,
  ⟨3869179,4129561⟩,
  ⟨3869115,4129501⟩,
  ⟨3869051,4129441⟩,
  ⟨3868987,4129381⟩,
  ⟨3868923,4129321⟩,
  ⟨3868859,4129261⟩,
  ⟨3868795,4129201⟩,
  ⟨3868731,4129141⟩,
  ⟨3868667,4129081⟩,
  ⟨3868603,4129021⟩,
  ⟨3868539,4128961⟩,
  ⟨3868475,4128901⟩,
  ⟨3868411,4128841⟩,
  ⟨3868347,4128781⟩,
  ⟨3868283,4128721⟩,
  ⟨3868219,4128661⟩,
  ⟨3868156,4128601⟩,
  ⟨3868092,4128541⟩,
  ⟨3868028,4128481⟩,
  ⟨3867964,4128421⟩,
  ⟨3867900,4128361⟩,
  ⟨3867836,4128301⟩,
  ⟨3867772,4128241⟩,
  ⟨3867709,4128181⟩,
  ⟨3867645,4128121⟩,
  ⟨3867581,4128061⟩,
  ⟨3867517,4128001⟩
]

theorem screenB531900Block07648_07680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07648 screenB531900Boundary07680 screenB531900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7648 screenB531900Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07680_07712 : List CellEndpoint := [
  ⟨3867453,4127941⟩,
  ⟨3867389,4127881⟩,
  ⟨3867326,4127822⟩,
  ⟨3867262,4127762⟩,
  ⟨3867198,4127702⟩,
  ⟨3867134,4127642⟩,
  ⟨3867071,4127582⟩,
  ⟨3867007,4127522⟩,
  ⟨3866943,4127462⟩,
  ⟨3866879,4127402⟩,
  ⟨3866816,4127343⟩,
  ⟨3866752,4127283⟩,
  ⟨3866688,4127223⟩,
  ⟨3866624,4127163⟩,
  ⟨3866561,4127103⟩,
  ⟨3866497,4127044⟩,
  ⟨3866433,4126984⟩,
  ⟨3866370,4126924⟩,
  ⟨3866306,4126864⟩,
  ⟨3866242,4126805⟩,
  ⟨3866179,4126745⟩,
  ⟨3866115,4126685⟩,
  ⟨3866051,4126625⟩,
  ⟨3865988,4126566⟩,
  ⟨3865924,4126506⟩,
  ⟨3865860,4126446⟩,
  ⟨3865797,4126386⟩,
  ⟨3865733,4126327⟩,
  ⟨3865670,4126267⟩,
  ⟨3865606,4126207⟩,
  ⟨3865542,4126148⟩,
  ⟨3865479,4126088⟩
]

theorem screenB531900Block07680_07712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07680 screenB531900Boundary07712 screenB531900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7680 screenB531900Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07712_07744 : List CellEndpoint := [
  ⟨3865415,4126028⟩,
  ⟨3865352,4125968⟩,
  ⟨3865288,4125909⟩,
  ⟨3865224,4125849⟩,
  ⟨3865161,4125790⟩,
  ⟨3865097,4125730⟩,
  ⟨3865034,4125670⟩,
  ⟨3864970,4125611⟩,
  ⟨3864907,4125551⟩,
  ⟨3864843,4125491⟩,
  ⟨3864780,4125432⟩,
  ⟨3864716,4125372⟩,
  ⟨3864653,4125313⟩,
  ⟨3864589,4125253⟩,
  ⟨3864526,4125193⟩,
  ⟨3864462,4125134⟩,
  ⟨3864399,4125074⟩,
  ⟨3864335,4125015⟩,
  ⟨3864272,4124955⟩,
  ⟨3864208,4124896⟩,
  ⟨3864145,4124836⟩,
  ⟨3864081,4124777⟩,
  ⟨3864018,4124717⟩,
  ⟨3863955,4124657⟩,
  ⟨3863891,4124598⟩,
  ⟨3863828,4124538⟩,
  ⟨3863764,4124479⟩,
  ⟨3863701,4124419⟩,
  ⟨3863638,4124360⟩,
  ⟨3863574,4124301⟩,
  ⟨3863511,4124241⟩,
  ⟨3863447,4124182⟩
]

theorem screenB531900Block07712_07744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07712 screenB531900Boundary07744 screenB531900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7712 screenB531900Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07744_07776 : List CellEndpoint := [
  ⟨3863384,4124122⟩,
  ⟨3863321,4124063⟩,
  ⟨3863257,4124003⟩,
  ⟨3863194,4123944⟩,
  ⟨3863131,4123884⟩,
  ⟨3863067,4123825⟩,
  ⟨3863004,4123766⟩,
  ⟨3862941,4123706⟩,
  ⟨3862877,4123647⟩,
  ⟨3862814,4123587⟩,
  ⟨3862751,4123528⟩,
  ⟨3862688,4123469⟩,
  ⟨3862624,4123409⟩,
  ⟨3862561,4123350⟩,
  ⟨3862498,4123290⟩,
  ⟨3862435,4123231⟩,
  ⟨3862371,4123172⟩,
  ⟨3862308,4123112⟩,
  ⟨3862245,4123053⟩,
  ⟨3862182,4122994⟩,
  ⟨3862118,4122934⟩,
  ⟨3862055,4122875⟩,
  ⟨3861992,4122816⟩,
  ⟨3861929,4122757⟩,
  ⟨3861866,4122697⟩,
  ⟨3861802,4122638⟩,
  ⟨3861739,4122579⟩,
  ⟨3861676,4122519⟩,
  ⟨3861613,4122460⟩,
  ⟨3861550,4122401⟩,
  ⟨3861487,4122342⟩,
  ⟨3861423,4122282⟩
]

theorem screenB531900Block07744_07776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07744 screenB531900Boundary07776 screenB531900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7744 screenB531900Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07776_07808 : List CellEndpoint := [
  ⟨3861360,4122223⟩,
  ⟨3861297,4122164⟩,
  ⟨3861234,4122105⟩,
  ⟨3861171,4122046⟩,
  ⟨3861108,4121986⟩,
  ⟨3861045,4121927⟩,
  ⟨3860982,4121868⟩,
  ⟨3860919,4121809⟩,
  ⟨3860856,4121750⟩,
  ⟨3860792,4121690⟩,
  ⟨3860729,4121631⟩,
  ⟨3860666,4121572⟩,
  ⟨3860603,4121513⟩,
  ⟨3860540,4121454⟩,
  ⟨3860477,4121395⟩,
  ⟨3860414,4121335⟩,
  ⟨3860351,4121276⟩,
  ⟨3860288,4121217⟩,
  ⟨3860225,4121158⟩,
  ⟨3860162,4121099⟩,
  ⟨3860099,4121040⟩,
  ⟨3860036,4120981⟩,
  ⟨3859973,4120922⟩,
  ⟨3859910,4120863⟩,
  ⟨3859847,4120804⟩,
  ⟨3859784,4120745⟩,
  ⟨3859721,4120685⟩,
  ⟨3859658,4120626⟩,
  ⟨3859595,4120567⟩,
  ⟨3859533,4120508⟩,
  ⟨3859470,4120449⟩,
  ⟨3859407,4120390⟩
]

theorem screenB531900Block07776_07808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07776 screenB531900Boundary07808 screenB531900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7776 screenB531900Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07808_07840 : List CellEndpoint := [
  ⟨3859344,4120331⟩,
  ⟨3859281,4120272⟩,
  ⟨3859218,4120213⟩,
  ⟨3859155,4120154⟩,
  ⟨3859092,4120095⟩,
  ⟨3859029,4120036⟩,
  ⟨3858966,4119977⟩,
  ⟨3858904,4119918⟩,
  ⟨3858841,4119859⟩,
  ⟨3858778,4119800⟩,
  ⟨3858715,4119741⟩,
  ⟨3858652,4119683⟩,
  ⟨3858589,4119624⟩,
  ⟨3858527,4119565⟩,
  ⟨3858464,4119506⟩,
  ⟨3858401,4119447⟩,
  ⟨3858338,4119388⟩,
  ⟨3858275,4119329⟩,
  ⟨3858213,4119270⟩,
  ⟨3858150,4119211⟩,
  ⟨3858087,4119152⟩,
  ⟨3858024,4119093⟩,
  ⟨3857961,4119035⟩,
  ⟨3857899,4118976⟩,
  ⟨3857836,4118917⟩,
  ⟨3857773,4118858⟩,
  ⟨3857710,4118799⟩,
  ⟨3857648,4118740⟩,
  ⟨3857585,4118682⟩,
  ⟨3857522,4118623⟩,
  ⟨3857460,4118564⟩,
  ⟨3857397,4118505⟩
]

theorem screenB531900Block07808_07840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07808 screenB531900Boundary07840 screenB531900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7808 screenB531900Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07840_07872 : List CellEndpoint := [
  ⟨3857334,4118446⟩,
  ⟨3857271,4118387⟩,
  ⟨3857209,4118329⟩,
  ⟨3857146,4118270⟩,
  ⟨3857083,4118211⟩,
  ⟨3857021,4118152⟩,
  ⟨3856958,4118094⟩,
  ⟨3856895,4118035⟩,
  ⟨3856833,4117976⟩,
  ⟨3856770,4117917⟩,
  ⟨3856708,4117859⟩,
  ⟨3856645,4117800⟩,
  ⟨3856582,4117741⟩,
  ⟨3856520,4117682⟩,
  ⟨3856457,4117624⟩,
  ⟨3856395,4117565⟩,
  ⟨3856332,4117506⟩,
  ⟨3856269,4117448⟩,
  ⟨3856207,4117389⟩,
  ⟨3856144,4117330⟩,
  ⟨3856082,4117272⟩,
  ⟨3856019,4117213⟩,
  ⟨3855957,4117154⟩,
  ⟨3855894,4117096⟩,
  ⟨3855832,4117037⟩,
  ⟨3855769,4116978⟩,
  ⟨3855706,4116920⟩,
  ⟨3855644,4116861⟩,
  ⟨3855581,4116803⟩,
  ⟨3855519,4116744⟩,
  ⟨3855456,4116685⟩,
  ⟨3855394,4116627⟩
]

theorem screenB531900Block07840_07872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07840 screenB531900Boundary07872 screenB531900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7840 screenB531900Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07872_07904 : List CellEndpoint := [
  ⟨3855332,4116568⟩,
  ⟨3855269,4116510⟩,
  ⟨3855207,4116451⟩,
  ⟨3855144,4116392⟩,
  ⟨3855082,4116334⟩,
  ⟨3855019,4116275⟩,
  ⟨3854957,4116217⟩,
  ⟨3854894,4116158⟩,
  ⟨3854832,4116100⟩,
  ⟨3854770,4116041⟩,
  ⟨3854707,4115983⟩,
  ⟨3854645,4115924⟩,
  ⟨3854582,4115866⟩,
  ⟨3854520,4115807⟩,
  ⟨3854458,4115749⟩,
  ⟨3854395,4115690⟩,
  ⟨3854333,4115632⟩,
  ⟨3854270,4115573⟩,
  ⟨3854208,4115515⟩,
  ⟨3854146,4115456⟩,
  ⟨3854083,4115398⟩,
  ⟨3854021,4115339⟩,
  ⟨3853959,4115281⟩,
  ⟨3853896,4115223⟩,
  ⟨3853834,4115164⟩,
  ⟨3853772,4115106⟩,
  ⟨3853710,4115047⟩,
  ⟨3853647,4114989⟩,
  ⟨3853585,4114930⟩,
  ⟨3853523,4114872⟩,
  ⟨3853460,4114814⟩,
  ⟨3853398,4114755⟩
]

theorem screenB531900Block07872_07904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07872 screenB531900Boundary07904 screenB531900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7872 screenB531900Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07904_07936 : List CellEndpoint := [
  ⟨3853336,4114697⟩,
  ⟨3853274,4114639⟩,
  ⟨3853211,4114580⟩,
  ⟨3853149,4114522⟩,
  ⟨3853087,4114464⟩,
  ⟨3853025,4114405⟩,
  ⟨3852963,4114347⟩,
  ⟨3852900,4114289⟩,
  ⟨3852838,4114230⟩,
  ⟨3852776,4114172⟩,
  ⟨3852714,4114114⟩,
  ⟨3852652,4114055⟩,
  ⟨3852589,4113997⟩,
  ⟨3852527,4113939⟩,
  ⟨3852465,4113880⟩,
  ⟨3852403,4113822⟩,
  ⟨3852341,4113764⟩,
  ⟨3852279,4113706⟩,
  ⟨3852217,4113647⟩,
  ⟨3852154,4113589⟩,
  ⟨3852092,4113531⟩,
  ⟨3852030,4113473⟩,
  ⟨3851968,4113414⟩,
  ⟨3851906,4113356⟩,
  ⟨3851844,4113298⟩,
  ⟨3851782,4113240⟩,
  ⟨3851720,4113182⟩,
  ⟨3851658,4113123⟩,
  ⟨3851596,4113065⟩,
  ⟨3851533,4113007⟩,
  ⟨3851471,4112949⟩,
  ⟨3851409,4112891⟩
]

theorem screenB531900Block07904_07936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07904 screenB531900Boundary07936 screenB531900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7904 screenB531900Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07936_07968 : List CellEndpoint := [
  ⟨3851347,4112833⟩,
  ⟨3851285,4112774⟩,
  ⟨3851223,4112716⟩,
  ⟨3851161,4112658⟩,
  ⟨3851099,4112600⟩,
  ⟨3851037,4112542⟩,
  ⟨3850975,4112484⟩,
  ⟨3850913,4112426⟩,
  ⟨3850851,4112367⟩,
  ⟨3850789,4112309⟩,
  ⟨3850727,4112251⟩,
  ⟨3850665,4112193⟩,
  ⟨3850603,4112135⟩,
  ⟨3850541,4112077⟩,
  ⟨3850479,4112019⟩,
  ⟨3850417,4111961⟩,
  ⟨3850355,4111903⟩,
  ⟨3850293,4111845⟩,
  ⟨3850232,4111787⟩,
  ⟨3850170,4111729⟩,
  ⟨3850108,4111671⟩,
  ⟨3850046,4111613⟩,
  ⟨3849984,4111555⟩,
  ⟨3849922,4111497⟩,
  ⟨3849860,4111439⟩,
  ⟨3849798,4111381⟩,
  ⟨3849736,4111323⟩,
  ⟨3849674,4111265⟩,
  ⟨3849613,4111207⟩,
  ⟨3849551,4111149⟩,
  ⟨3849489,4111091⟩,
  ⟨3849427,4111033⟩
]

theorem screenB531900Block07936_07968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07936 screenB531900Boundary07968 screenB531900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7936 screenB531900Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07968_08000 : List CellEndpoint := [
  ⟨3849365,4110975⟩,
  ⟨3849303,4110917⟩,
  ⟨3849242,4110859⟩,
  ⟨3849180,4110801⟩,
  ⟨3849118,4110743⟩,
  ⟨3849056,4110685⟩,
  ⟨3848994,4110627⟩,
  ⟨3848933,4110569⟩,
  ⟨3848871,4110511⟩,
  ⟨3848809,4110454⟩,
  ⟨3848747,4110396⟩,
  ⟨3848686,4110338⟩,
  ⟨3848624,4110280⟩,
  ⟨3848562,4110222⟩,
  ⟨3848500,4110164⟩,
  ⟨3848439,4110106⟩,
  ⟨3848377,4110048⟩,
  ⟨3848315,4109991⟩,
  ⟨3848253,4109933⟩,
  ⟨3848192,4109875⟩,
  ⟨3848130,4109817⟩,
  ⟨3848068,4109759⟩,
  ⟨3848007,4109702⟩,
  ⟨3847945,4109644⟩,
  ⟨3847883,4109586⟩,
  ⟨3847822,4109528⟩,
  ⟨3847760,4109470⟩,
  ⟨3847698,4109413⟩,
  ⟨3847637,4109355⟩,
  ⟨3847575,4109297⟩,
  ⟨3847513,4109239⟩,
  ⟨3847452,4109182⟩
]

theorem screenB531900Block07968_08000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07968 screenB531900Boundary08000 screenB531900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7968 screenB531900Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08000_08032 : List CellEndpoint := [
  ⟨3847390,4109124⟩,
  ⟨3847329,4109066⟩,
  ⟨3847267,4109008⟩,
  ⟨3847205,4108951⟩,
  ⟨3847144,4108893⟩,
  ⟨3847082,4108835⟩,
  ⟨3847021,4108777⟩,
  ⟨3846959,4108720⟩,
  ⟨3846897,4108662⟩,
  ⟨3846836,4108604⟩,
  ⟨3846774,4108547⟩,
  ⟨3846713,4108489⟩,
  ⟨3846651,4108431⟩,
  ⟨3846590,4108374⟩,
  ⟨3846528,4108316⟩,
  ⟨3846467,4108258⟩,
  ⟨3846405,4108201⟩,
  ⟨3846344,4108143⟩,
  ⟨3846282,4108086⟩,
  ⟨3846221,4108028⟩,
  ⟨3846159,4107970⟩,
  ⟨3846098,4107913⟩,
  ⟨3846036,4107855⟩,
  ⟨3845975,4107797⟩,
  ⟨3845913,4107740⟩,
  ⟨3845852,4107682⟩,
  ⟨3845790,4107625⟩,
  ⟨3845729,4107567⟩,
  ⟨3845668,4107510⟩,
  ⟨3845606,4107452⟩,
  ⟨3845545,4107395⟩,
  ⟨3845483,4107337⟩
]

theorem screenB531900Block08000_08032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08000 screenB531900Boundary08032 screenB531900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8000 screenB531900Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08032_08064 : List CellEndpoint := [
  ⟨3845422,4107279⟩,
  ⟨3845360,4107222⟩,
  ⟨3845299,4107164⟩,
  ⟨3845238,4107107⟩,
  ⟨3845176,4107049⟩,
  ⟨3845115,4106992⟩,
  ⟨3845054,4106934⟩,
  ⟨3844992,4106877⟩,
  ⟨3844931,4106819⟩,
  ⟨3844870,4106762⟩,
  ⟨3844808,4106704⟩,
  ⟨3844747,4106647⟩,
  ⟨3844685,4106589⟩,
  ⟨3844624,4106532⟩,
  ⟨3844563,4106475⟩,
  ⟨3844501,4106417⟩,
  ⟨3844440,4106360⟩,
  ⟨3844379,4106302⟩,
  ⟨3844318,4106245⟩,
  ⟨3844256,4106187⟩,
  ⟨3844195,4106130⟩,
  ⟨3844134,4106073⟩,
  ⟨3844072,4106015⟩,
  ⟨3844011,4105958⟩,
  ⟨3843950,4105900⟩,
  ⟨3843889,4105843⟩,
  ⟨3843827,4105786⟩,
  ⟨3843766,4105728⟩,
  ⟨3843705,4105671⟩,
  ⟨3843644,4105614⟩,
  ⟨3843582,4105556⟩,
  ⟨3843521,4105499⟩
]

theorem screenB531900Block08032_08064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08032 screenB531900Boundary08064 screenB531900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8032 screenB531900Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08064_08096 : List CellEndpoint := [
  ⟨3843460,4105442⟩,
  ⟨3843399,4105384⟩,
  ⟨3843338,4105327⟩,
  ⟨3843276,4105270⟩,
  ⟨3843215,4105212⟩,
  ⟨3843154,4105155⟩,
  ⟨3843093,4105098⟩,
  ⟨3843032,4105040⟩,
  ⟨3842971,4104983⟩,
  ⟨3842909,4104926⟩,
  ⟨3842848,4104869⟩,
  ⟨3842787,4104811⟩,
  ⟨3842726,4104754⟩,
  ⟨3842665,4104697⟩,
  ⟨3842604,4104640⟩,
  ⟨3842543,4104582⟩,
  ⟨3842482,4104525⟩,
  ⟨3842420,4104468⟩,
  ⟨3842359,4104411⟩,
  ⟨3842298,4104354⟩,
  ⟨3842237,4104296⟩,
  ⟨3842176,4104239⟩,
  ⟨3842115,4104182⟩,
  ⟨3842054,4104125⟩,
  ⟨3841993,4104068⟩,
  ⟨3841932,4104010⟩,
  ⟨3841871,4103953⟩,
  ⟨3841810,4103896⟩,
  ⟨3841749,4103839⟩,
  ⟨3841688,4103782⟩,
  ⟨3841627,4103725⟩,
  ⟨3841566,4103668⟩
]

theorem screenB531900Block08064_08096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08064 screenB531900Boundary08096 screenB531900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8064 screenB531900Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08096_08128 : List CellEndpoint := [
  ⟨3841505,4103610⟩,
  ⟨3841444,4103553⟩,
  ⟨3841383,4103496⟩,
  ⟨3841322,4103439⟩,
  ⟨3841261,4103382⟩,
  ⟨3841200,4103325⟩,
  ⟨3841139,4103268⟩,
  ⟨3841078,4103211⟩,
  ⟨3841017,4103154⟩,
  ⟨3840956,4103097⟩,
  ⟨3840895,4103039⟩,
  ⟨3840834,4102982⟩,
  ⟨3840773,4102925⟩,
  ⟨3840712,4102868⟩,
  ⟨3840652,4102811⟩,
  ⟨3840591,4102754⟩,
  ⟨3840530,4102697⟩,
  ⟨3840469,4102640⟩,
  ⟨3840408,4102583⟩,
  ⟨3840347,4102526⟩,
  ⟨3840286,4102469⟩,
  ⟨3840225,4102412⟩,
  ⟨3840165,4102355⟩,
  ⟨3840104,4102298⟩,
  ⟨3840043,4102241⟩,
  ⟨3839982,4102184⟩,
  ⟨3839921,4102127⟩,
  ⟨3839860,4102070⟩,
  ⟨3839800,4102013⟩,
  ⟨3839739,4101956⟩,
  ⟨3839678,4101899⟩,
  ⟨3839617,4101843⟩
]

theorem screenB531900Block08096_08128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08096 screenB531900Boundary08128 screenB531900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8096 screenB531900Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08128_08160 : List CellEndpoint := [
  ⟨3839556,4101786⟩,
  ⟨3839496,4101729⟩,
  ⟨3839435,4101672⟩,
  ⟨3839374,4101615⟩,
  ⟨3839313,4101558⟩,
  ⟨3839253,4101501⟩,
  ⟨3839192,4101444⟩,
  ⟨3839131,4101387⟩,
  ⟨3839070,4101330⟩,
  ⟨3839010,4101274⟩,
  ⟨3838949,4101217⟩,
  ⟨3838888,4101160⟩,
  ⟨3838827,4101103⟩,
  ⟨3838767,4101046⟩,
  ⟨3838706,4100989⟩,
  ⟨3838645,4100932⟩,
  ⟨3838585,4100876⟩,
  ⟨3838524,4100819⟩,
  ⟨3838463,4100762⟩,
  ⟨3838403,4100705⟩,
  ⟨3838342,4100648⟩,
  ⟨3838281,4100592⟩,
  ⟨3838221,4100535⟩,
  ⟨3838160,4100478⟩,
  ⟨3838099,4100421⟩,
  ⟨3838039,4100365⟩,
  ⟨3837978,4100308⟩,
  ⟨3837917,4100251⟩,
  ⟨3837857,4100194⟩,
  ⟨3837796,4100137⟩,
  ⟨3837736,4100081⟩,
  ⟨3837675,4100024⟩
]

theorem screenB531900Block08128_08160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08128 screenB531900Boundary08160 screenB531900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8128 screenB531900Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08160_08192 : List CellEndpoint := [
  ⟨3837614,4099967⟩,
  ⟨3837554,4099911⟩,
  ⟨3837493,4099854⟩,
  ⟨3837433,4099797⟩,
  ⟨3837372,4099740⟩,
  ⟨3837311,4099684⟩,
  ⟨3837251,4099627⟩,
  ⟨3837190,4099570⟩,
  ⟨3837130,4099514⟩,
  ⟨3837069,4099457⟩,
  ⟨3837009,4099400⟩,
  ⟨3836948,4099344⟩,
  ⟨3836888,4099287⟩,
  ⟨3836827,4099230⟩,
  ⟨3836767,4099174⟩,
  ⟨3836706,4099117⟩,
  ⟨3836646,4099061⟩,
  ⟨3836585,4099004⟩,
  ⟨3836525,4098947⟩,
  ⟨3836464,4098891⟩,
  ⟨3836404,4098834⟩,
  ⟨3836343,4098777⟩,
  ⟨3836283,4098721⟩,
  ⟨3836222,4098664⟩,
  ⟨3836162,4098608⟩,
  ⟨3836101,4098551⟩,
  ⟨3836041,4098495⟩,
  ⟨3835981,4098438⟩,
  ⟨3835920,4098382⟩,
  ⟨3835860,4098325⟩,
  ⟨3835799,4098268⟩,
  ⟨3835739,4098212⟩
]

theorem screenB531900Block08160_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08160 screenB531900Boundary08192 screenB531900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8160 screenB531900Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07168_07232 : List CellEndpoint := screenB531900Rows07168_07200++screenB531900Rows07200_07232
theorem screenB531900Block07168_07232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary07232 screenB531900Rows07168_07232 :=
  screenB531900Block07168_07200.append screenB531900Block07200_07232

def screenB531900Rows07232_07296 : List CellEndpoint := screenB531900Rows07232_07264++screenB531900Rows07264_07296
theorem screenB531900Block07232_07296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07232 screenB531900Boundary07296 screenB531900Rows07232_07296 :=
  screenB531900Block07232_07264.append screenB531900Block07264_07296

def screenB531900Rows07168_07296 : List CellEndpoint := screenB531900Rows07168_07232++screenB531900Rows07232_07296
theorem screenB531900Block07168_07296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary07296 screenB531900Rows07168_07296 :=
  screenB531900Block07168_07232.append screenB531900Block07232_07296

def screenB531900Rows07296_07360 : List CellEndpoint := screenB531900Rows07296_07328++screenB531900Rows07328_07360
theorem screenB531900Block07296_07360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07296 screenB531900Boundary07360 screenB531900Rows07296_07360 :=
  screenB531900Block07296_07328.append screenB531900Block07328_07360

def screenB531900Rows07360_07424 : List CellEndpoint := screenB531900Rows07360_07392++screenB531900Rows07392_07424
theorem screenB531900Block07360_07424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07360 screenB531900Boundary07424 screenB531900Rows07360_07424 :=
  screenB531900Block07360_07392.append screenB531900Block07392_07424

def screenB531900Rows07296_07424 : List CellEndpoint := screenB531900Rows07296_07360++screenB531900Rows07360_07424
theorem screenB531900Block07296_07424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07296 screenB531900Boundary07424 screenB531900Rows07296_07424 :=
  screenB531900Block07296_07360.append screenB531900Block07360_07424

def screenB531900Rows07168_07424 : List CellEndpoint := screenB531900Rows07168_07296++screenB531900Rows07296_07424
theorem screenB531900Block07168_07424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary07424 screenB531900Rows07168_07424 :=
  screenB531900Block07168_07296.append screenB531900Block07296_07424

def screenB531900Rows07424_07488 : List CellEndpoint := screenB531900Rows07424_07456++screenB531900Rows07456_07488
theorem screenB531900Block07424_07488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07424 screenB531900Boundary07488 screenB531900Rows07424_07488 :=
  screenB531900Block07424_07456.append screenB531900Block07456_07488

def screenB531900Rows07488_07552 : List CellEndpoint := screenB531900Rows07488_07520++screenB531900Rows07520_07552
theorem screenB531900Block07488_07552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07488 screenB531900Boundary07552 screenB531900Rows07488_07552 :=
  screenB531900Block07488_07520.append screenB531900Block07520_07552

def screenB531900Rows07424_07552 : List CellEndpoint := screenB531900Rows07424_07488++screenB531900Rows07488_07552
theorem screenB531900Block07424_07552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07424 screenB531900Boundary07552 screenB531900Rows07424_07552 :=
  screenB531900Block07424_07488.append screenB531900Block07488_07552

def screenB531900Rows07552_07616 : List CellEndpoint := screenB531900Rows07552_07584++screenB531900Rows07584_07616
theorem screenB531900Block07552_07616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07552 screenB531900Boundary07616 screenB531900Rows07552_07616 :=
  screenB531900Block07552_07584.append screenB531900Block07584_07616

def screenB531900Rows07616_07680 : List CellEndpoint := screenB531900Rows07616_07648++screenB531900Rows07648_07680
theorem screenB531900Block07616_07680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07616 screenB531900Boundary07680 screenB531900Rows07616_07680 :=
  screenB531900Block07616_07648.append screenB531900Block07648_07680

def screenB531900Rows07552_07680 : List CellEndpoint := screenB531900Rows07552_07616++screenB531900Rows07616_07680
theorem screenB531900Block07552_07680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07552 screenB531900Boundary07680 screenB531900Rows07552_07680 :=
  screenB531900Block07552_07616.append screenB531900Block07616_07680

def screenB531900Rows07424_07680 : List CellEndpoint := screenB531900Rows07424_07552++screenB531900Rows07552_07680
theorem screenB531900Block07424_07680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07424 screenB531900Boundary07680 screenB531900Rows07424_07680 :=
  screenB531900Block07424_07552.append screenB531900Block07552_07680

def screenB531900Rows07168_07680 : List CellEndpoint := screenB531900Rows07168_07424++screenB531900Rows07424_07680
theorem screenB531900Block07168_07680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary07680 screenB531900Rows07168_07680 :=
  screenB531900Block07168_07424.append screenB531900Block07424_07680

def screenB531900Rows07680_07744 : List CellEndpoint := screenB531900Rows07680_07712++screenB531900Rows07712_07744
theorem screenB531900Block07680_07744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07680 screenB531900Boundary07744 screenB531900Rows07680_07744 :=
  screenB531900Block07680_07712.append screenB531900Block07712_07744

def screenB531900Rows07744_07808 : List CellEndpoint := screenB531900Rows07744_07776++screenB531900Rows07776_07808
theorem screenB531900Block07744_07808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07744 screenB531900Boundary07808 screenB531900Rows07744_07808 :=
  screenB531900Block07744_07776.append screenB531900Block07776_07808

def screenB531900Rows07680_07808 : List CellEndpoint := screenB531900Rows07680_07744++screenB531900Rows07744_07808
theorem screenB531900Block07680_07808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07680 screenB531900Boundary07808 screenB531900Rows07680_07808 :=
  screenB531900Block07680_07744.append screenB531900Block07744_07808

def screenB531900Rows07808_07872 : List CellEndpoint := screenB531900Rows07808_07840++screenB531900Rows07840_07872
theorem screenB531900Block07808_07872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07808 screenB531900Boundary07872 screenB531900Rows07808_07872 :=
  screenB531900Block07808_07840.append screenB531900Block07840_07872

def screenB531900Rows07872_07936 : List CellEndpoint := screenB531900Rows07872_07904++screenB531900Rows07904_07936
theorem screenB531900Block07872_07936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07872 screenB531900Boundary07936 screenB531900Rows07872_07936 :=
  screenB531900Block07872_07904.append screenB531900Block07904_07936

def screenB531900Rows07808_07936 : List CellEndpoint := screenB531900Rows07808_07872++screenB531900Rows07872_07936
theorem screenB531900Block07808_07936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07808 screenB531900Boundary07936 screenB531900Rows07808_07936 :=
  screenB531900Block07808_07872.append screenB531900Block07872_07936

def screenB531900Rows07680_07936 : List CellEndpoint := screenB531900Rows07680_07808++screenB531900Rows07808_07936
theorem screenB531900Block07680_07936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07680 screenB531900Boundary07936 screenB531900Rows07680_07936 :=
  screenB531900Block07680_07808.append screenB531900Block07808_07936

def screenB531900Rows07936_08000 : List CellEndpoint := screenB531900Rows07936_07968++screenB531900Rows07968_08000
theorem screenB531900Block07936_08000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07936 screenB531900Boundary08000 screenB531900Rows07936_08000 :=
  screenB531900Block07936_07968.append screenB531900Block07968_08000

def screenB531900Rows08000_08064 : List CellEndpoint := screenB531900Rows08000_08032++screenB531900Rows08032_08064
theorem screenB531900Block08000_08064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08000 screenB531900Boundary08064 screenB531900Rows08000_08064 :=
  screenB531900Block08000_08032.append screenB531900Block08032_08064

def screenB531900Rows07936_08064 : List CellEndpoint := screenB531900Rows07936_08000++screenB531900Rows08000_08064
theorem screenB531900Block07936_08064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07936 screenB531900Boundary08064 screenB531900Rows07936_08064 :=
  screenB531900Block07936_08000.append screenB531900Block08000_08064

def screenB531900Rows08064_08128 : List CellEndpoint := screenB531900Rows08064_08096++screenB531900Rows08096_08128
theorem screenB531900Block08064_08128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08064 screenB531900Boundary08128 screenB531900Rows08064_08128 :=
  screenB531900Block08064_08096.append screenB531900Block08096_08128

def screenB531900Rows08128_08192 : List CellEndpoint := screenB531900Rows08128_08160++screenB531900Rows08160_08192
theorem screenB531900Block08128_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08128 screenB531900Boundary08192 screenB531900Rows08128_08192 :=
  screenB531900Block08128_08160.append screenB531900Block08160_08192

def screenB531900Rows08064_08192 : List CellEndpoint := screenB531900Rows08064_08128++screenB531900Rows08128_08192
theorem screenB531900Block08064_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08064 screenB531900Boundary08192 screenB531900Rows08064_08192 :=
  screenB531900Block08064_08128.append screenB531900Block08128_08192

def screenB531900Rows07936_08192 : List CellEndpoint := screenB531900Rows07936_08064++screenB531900Rows08064_08192
theorem screenB531900Block07936_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07936 screenB531900Boundary08192 screenB531900Rows07936_08192 :=
  screenB531900Block07936_08064.append screenB531900Block08064_08192

def screenB531900Rows07680_08192 : List CellEndpoint := screenB531900Rows07680_07936++screenB531900Rows07936_08192
theorem screenB531900Block07680_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07680 screenB531900Boundary08192 screenB531900Rows07680_08192 :=
  screenB531900Block07680_07936.append screenB531900Block07936_08192

def screenB531900Rows07168_08192 : List CellEndpoint := screenB531900Rows07168_07680++screenB531900Rows07680_08192
theorem screenB531900Block07168_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07168 screenB531900Boundary08192 screenB531900Rows07168_08192 :=
  screenB531900Block07168_07680.append screenB531900Block07680_08192

end V8.RealModel.ScreenGrid
