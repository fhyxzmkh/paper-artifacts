import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows04608_04640 : List CellEndpoint := [
  ⟨3918395,4175760⟩,
  ⟨3918290,4175661⟩,
  ⟨3918185,4175563⟩,
  ⟨3918081,4175464⟩,
  ⟨3917976,4175365⟩,
  ⟨3917872,4175266⟩,
  ⟨3917767,4175168⟩,
  ⟨3917663,4175069⟩,
  ⟨3917558,4174970⟩,
  ⟨3917454,4174872⟩,
  ⟨3917349,4174773⟩,
  ⟨3917245,4174675⟩,
  ⟨3917141,4174576⟩,
  ⟨3917036,4174477⟩,
  ⟨3916932,4174379⟩,
  ⟨3916827,4174280⟩,
  ⟨3916723,4174182⟩,
  ⟨3916619,4174083⟩,
  ⟨3916515,4173985⟩,
  ⟨3916410,4173887⟩,
  ⟨3916306,4173788⟩,
  ⟨3916202,4173690⟩,
  ⟨3916098,4173591⟩,
  ⟨3915993,4173493⟩,
  ⟨3915889,4173395⟩,
  ⟨3915785,4173296⟩,
  ⟨3915681,4173198⟩,
  ⟨3915577,4173100⟩,
  ⟨3915473,4173001⟩,
  ⟨3915369,4172903⟩,
  ⟨3915265,4172805⟩,
  ⟨3915161,4172707⟩
]

theorem screenA247400Block04608_04640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04608 screenA247400Boundary04640 screenA247400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4608 screenA247400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04640_04672 : List CellEndpoint := [
  ⟨3915057,4172609⟩,
  ⟨3914953,4172510⟩,
  ⟨3914849,4172412⟩,
  ⟨3914745,4172314⟩,
  ⟨3914641,4172216⟩,
  ⟨3914537,4172118⟩,
  ⟨3914433,4172020⟩,
  ⟨3914329,4171922⟩,
  ⟨3914225,4171824⟩,
  ⟨3914122,4171726⟩,
  ⟨3914018,4171628⟩,
  ⟨3913914,4171530⟩,
  ⟨3913810,4171432⟩,
  ⟨3913707,4171334⟩,
  ⟨3913603,4171236⟩,
  ⟨3913499,4171138⟩,
  ⟨3913395,4171040⟩,
  ⟨3913292,4170942⟩,
  ⟨3913188,4170845⟩,
  ⟨3913085,4170747⟩,
  ⟨3912981,4170649⟩,
  ⟨3912877,4170551⟩,
  ⟨3912774,4170453⟩,
  ⟨3912670,4170356⟩,
  ⟨3912567,4170258⟩,
  ⟨3912463,4170160⟩,
  ⟨3912360,4170062⟩,
  ⟨3912256,4169965⟩,
  ⟨3912153,4169867⟩,
  ⟨3912049,4169770⟩,
  ⟨3911946,4169672⟩,
  ⟨3911843,4169574⟩
]

theorem screenA247400Block04640_04672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04640 screenA247400Boundary04672 screenA247400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4640 screenA247400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04672_04704 : List CellEndpoint := [
  ⟨3911739,4169477⟩,
  ⟨3911636,4169379⟩,
  ⟨3911533,4169282⟩,
  ⟨3911429,4169184⟩,
  ⟨3911326,4169087⟩,
  ⟨3911223,4168989⟩,
  ⟨3911119,4168892⟩,
  ⟨3911016,4168794⟩,
  ⟨3910913,4168697⟩,
  ⟨3910810,4168599⟩,
  ⟨3910707,4168502⟩,
  ⟨3910604,4168405⟩,
  ⟨3910500,4168307⟩,
  ⟨3910397,4168210⟩,
  ⟨3910294,4168113⟩,
  ⟨3910191,4168015⟩,
  ⟨3910088,4167918⟩,
  ⟨3909985,4167821⟩,
  ⟨3909882,4167723⟩,
  ⟨3909779,4167626⟩,
  ⟨3909676,4167529⟩,
  ⟨3909573,4167432⟩,
  ⟨3909470,4167335⟩,
  ⟨3909367,4167238⟩,
  ⟨3909264,4167140⟩,
  ⟨3909161,4167043⟩,
  ⟨3909059,4166946⟩,
  ⟨3908956,4166849⟩,
  ⟨3908853,4166752⟩,
  ⟨3908750,4166655⟩,
  ⟨3908647,4166558⟩,
  ⟨3908545,4166461⟩
]

theorem screenA247400Block04672_04704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04672 screenA247400Boundary04704 screenA247400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4672 screenA247400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04704_04736 : List CellEndpoint := [
  ⟨3908442,4166364⟩,
  ⟨3908339,4166267⟩,
  ⟨3908236,4166170⟩,
  ⟨3908134,4166073⟩,
  ⟨3908031,4165976⟩,
  ⟨3907928,4165879⟩,
  ⟨3907826,4165783⟩,
  ⟨3907723,4165686⟩,
  ⟨3907621,4165589⟩,
  ⟨3907518,4165492⟩,
  ⟨3907415,4165395⟩,
  ⟨3907313,4165298⟩,
  ⟨3907210,4165202⟩,
  ⟨3907108,4165105⟩,
  ⟨3907005,4165008⟩,
  ⟨3906903,4164912⟩,
  ⟨3906801,4164815⟩,
  ⟨3906698,4164718⟩,
  ⟨3906596,4164622⟩,
  ⟨3906493,4164525⟩,
  ⟨3906391,4164428⟩,
  ⟨3906289,4164332⟩,
  ⟨3906186,4164235⟩,
  ⟨3906084,4164139⟩,
  ⟨3905982,4164042⟩,
  ⟨3905879,4163946⟩,
  ⟨3905777,4163849⟩,
  ⟨3905675,4163753⟩,
  ⟨3905573,4163656⟩,
  ⟨3905471,4163560⟩,
  ⟨3905368,4163463⟩,
  ⟨3905266,4163367⟩
]

theorem screenA247400Block04704_04736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04704 screenA247400Boundary04736 screenA247400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4704 screenA247400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04736_04768 : List CellEndpoint := [
  ⟨3905164,4163270⟩,
  ⟨3905062,4163174⟩,
  ⟨3904960,4163078⟩,
  ⟨3904858,4162981⟩,
  ⟨3904756,4162885⟩,
  ⟨3904654,4162789⟩,
  ⟨3904552,4162692⟩,
  ⟨3904450,4162596⟩,
  ⟨3904348,4162500⟩,
  ⟨3904246,4162404⟩,
  ⟨3904144,4162307⟩,
  ⟨3904042,4162211⟩,
  ⟨3903940,4162115⟩,
  ⟨3903838,4162019⟩,
  ⟨3903736,4161923⟩,
  ⟨3903635,4161827⟩,
  ⟨3903533,4161731⟩,
  ⟨3903431,4161635⟩,
  ⟨3903329,4161538⟩,
  ⟨3903227,4161442⟩,
  ⟨3903126,4161346⟩,
  ⟨3903024,4161250⟩,
  ⟨3902922,4161154⟩,
  ⟨3902821,4161058⟩,
  ⟨3902719,4160962⟩,
  ⟨3902617,4160867⟩,
  ⟨3902516,4160771⟩,
  ⟨3902414,4160675⟩,
  ⟨3902312,4160579⟩,
  ⟨3902211,4160483⟩,
  ⟨3902109,4160387⟩,
  ⟨3902008,4160291⟩
]

theorem screenA247400Block04736_04768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04736 screenA247400Boundary04768 screenA247400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4736 screenA247400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04768_04800 : List CellEndpoint := [
  ⟨3901906,4160196⟩,
  ⟨3901805,4160100⟩,
  ⟨3901703,4160004⟩,
  ⟨3901602,4159908⟩,
  ⟨3901500,4159812⟩,
  ⟨3901399,4159717⟩,
  ⟨3901298,4159621⟩,
  ⟨3901196,4159525⟩,
  ⟨3901095,4159430⟩,
  ⟨3900993,4159334⟩,
  ⟨3900892,4159238⟩,
  ⟨3900791,4159143⟩,
  ⟨3900689,4159047⟩,
  ⟨3900588,4158952⟩,
  ⟨3900487,4158856⟩,
  ⟨3900386,4158761⟩,
  ⟨3900284,4158665⟩,
  ⟨3900183,4158570⟩,
  ⟨3900082,4158474⟩,
  ⟨3899981,4158379⟩,
  ⟨3899880,4158283⟩,
  ⟨3899779,4158188⟩,
  ⟨3899678,4158092⟩,
  ⟨3899576,4157997⟩,
  ⟨3899475,4157902⟩,
  ⟨3899374,4157806⟩,
  ⟨3899273,4157711⟩,
  ⟨3899172,4157615⟩,
  ⟨3899071,4157520⟩,
  ⟨3898970,4157425⟩,
  ⟨3898869,4157330⟩,
  ⟨3898768,4157234⟩
]

theorem screenA247400Block04768_04800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04768 screenA247400Boundary04800 screenA247400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4768 screenA247400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04800_04832 : List CellEndpoint := [
  ⟨3898668,4157139⟩,
  ⟨3898567,4157044⟩,
  ⟨3898466,4156949⟩,
  ⟨3898365,4156854⟩,
  ⟨3898264,4156758⟩,
  ⟨3898163,4156663⟩,
  ⟨3898062,4156568⟩,
  ⟨3897962,4156473⟩,
  ⟨3897861,4156378⟩,
  ⟨3897760,4156283⟩,
  ⟨3897659,4156188⟩,
  ⟨3897559,4156093⟩,
  ⟨3897458,4155998⟩,
  ⟨3897357,4155903⟩,
  ⟨3897257,4155808⟩,
  ⟨3897156,4155713⟩,
  ⟨3897055,4155618⟩,
  ⟨3896955,4155523⟩,
  ⟨3896854,4155428⟩,
  ⟨3896754,4155333⟩,
  ⟨3896653,4155238⟩,
  ⟨3896553,4155143⟩,
  ⟨3896452,4155049⟩,
  ⟨3896352,4154954⟩,
  ⟨3896251,4154859⟩,
  ⟨3896151,4154764⟩,
  ⟨3896050,4154669⟩,
  ⟨3895950,4154575⟩,
  ⟨3895849,4154480⟩,
  ⟨3895749,4154385⟩,
  ⟨3895649,4154290⟩,
  ⟨3895548,4154196⟩
]

theorem screenA247400Block04800_04832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04800 screenA247400Boundary04832 screenA247400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4800 screenA247400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04832_04864 : List CellEndpoint := [
  ⟨3895448,4154101⟩,
  ⟨3895348,4154006⟩,
  ⟨3895247,4153912⟩,
  ⟨3895147,4153817⟩,
  ⟨3895047,4153723⟩,
  ⟨3894947,4153628⟩,
  ⟨3894846,4153533⟩,
  ⟨3894746,4153439⟩,
  ⟨3894646,4153344⟩,
  ⟨3894546,4153250⟩,
  ⟨3894446,4153155⟩,
  ⟨3894346,4153061⟩,
  ⟨3894245,4152966⟩,
  ⟨3894145,4152872⟩,
  ⟨3894045,4152778⟩,
  ⟨3893945,4152683⟩,
  ⟨3893845,4152589⟩,
  ⟨3893745,4152494⟩,
  ⟨3893645,4152400⟩,
  ⟨3893545,4152306⟩,
  ⟨3893445,4152211⟩,
  ⟨3893345,4152117⟩,
  ⟨3893245,4152023⟩,
  ⟨3893145,4151929⟩,
  ⟨3893046,4151834⟩,
  ⟨3892946,4151740⟩,
  ⟨3892846,4151646⟩,
  ⟨3892746,4151552⟩,
  ⟨3892646,4151458⟩,
  ⟨3892546,4151363⟩,
  ⟨3892447,4151269⟩,
  ⟨3892347,4151175⟩
]

theorem screenA247400Block04832_04864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04832 screenA247400Boundary04864 screenA247400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4832 screenA247400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04864_04896 : List CellEndpoint := [
  ⟨3892247,4151081⟩,
  ⟨3892147,4150987⟩,
  ⟨3892048,4150893⟩,
  ⟨3891948,4150799⟩,
  ⟨3891848,4150705⟩,
  ⟨3891749,4150611⟩,
  ⟨3891649,4150517⟩,
  ⟨3891550,4150423⟩,
  ⟨3891450,4150329⟩,
  ⟨3891350,4150235⟩,
  ⟨3891251,4150141⟩,
  ⟨3891151,4150047⟩,
  ⟨3891052,4149953⟩,
  ⟨3890952,4149859⟩,
  ⟨3890853,4149765⟩,
  ⟨3890753,4149672⟩,
  ⟨3890654,4149578⟩,
  ⟨3890554,4149484⟩,
  ⟨3890455,4149390⟩,
  ⟨3890356,4149296⟩,
  ⟨3890256,4149203⟩,
  ⟨3890157,4149109⟩,
  ⟨3890057,4149015⟩,
  ⟨3889958,4148921⟩,
  ⟨3889859,4148828⟩,
  ⟨3889760,4148734⟩,
  ⟨3889660,4148640⟩,
  ⟨3889561,4148547⟩,
  ⟨3889462,4148453⟩,
  ⟨3889363,4148360⟩,
  ⟨3889263,4148266⟩,
  ⟨3889164,4148172⟩
]

theorem screenA247400Block04864_04896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04864 screenA247400Boundary04896 screenA247400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4864 screenA247400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04896_04928 : List CellEndpoint := [
  ⟨3889065,4148079⟩,
  ⟨3888966,4147985⟩,
  ⟨3888867,4147892⟩,
  ⟨3888768,4147798⟩,
  ⟨3888669,4147705⟩,
  ⟨3888569,4147611⟩,
  ⟨3888470,4147518⟩,
  ⟨3888371,4147424⟩,
  ⟨3888272,4147331⟩,
  ⟨3888173,4147238⟩,
  ⟨3888074,4147144⟩,
  ⟨3887975,4147051⟩,
  ⟨3887876,4146958⟩,
  ⟨3887778,4146864⟩,
  ⟨3887679,4146771⟩,
  ⟨3887580,4146678⟩,
  ⟨3887481,4146584⟩,
  ⟨3887382,4146491⟩,
  ⟨3887283,4146398⟩,
  ⟨3887184,4146305⟩,
  ⟨3887086,4146211⟩,
  ⟨3886987,4146118⟩,
  ⟨3886888,4146025⟩,
  ⟨3886789,4145932⟩,
  ⟨3886690,4145839⟩,
  ⟨3886592,4145746⟩,
  ⟨3886493,4145653⟩,
  ⟨3886394,4145559⟩,
  ⟨3886296,4145466⟩,
  ⟨3886197,4145373⟩,
  ⟨3886098,4145280⟩,
  ⟨3886000,4145187⟩
]

theorem screenA247400Block04896_04928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04896 screenA247400Boundary04928 screenA247400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4896 screenA247400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04928_04960 : List CellEndpoint := [
  ⟨3885901,4145094⟩,
  ⟨3885803,4145001⟩,
  ⟨3885704,4144908⟩,
  ⟨3885606,4144815⟩,
  ⟨3885507,4144722⟩,
  ⟨3885409,4144629⟩,
  ⟨3885310,4144537⟩,
  ⟨3885212,4144444⟩,
  ⟨3885113,4144351⟩,
  ⟨3885015,4144258⟩,
  ⟨3884916,4144165⟩,
  ⟨3884818,4144072⟩,
  ⟨3884719,4143980⟩,
  ⟨3884621,4143887⟩,
  ⟨3884523,4143794⟩,
  ⟨3884424,4143701⟩,
  ⟨3884326,4143608⟩,
  ⟨3884228,4143516⟩,
  ⟨3884130,4143423⟩,
  ⟨3884031,4143330⟩,
  ⟨3883933,4143238⟩,
  ⟨3883835,4143145⟩,
  ⟨3883737,4143052⟩,
  ⟨3883638,4142960⟩,
  ⟨3883540,4142867⟩,
  ⟨3883442,4142775⟩,
  ⟨3883344,4142682⟩,
  ⟨3883246,4142590⟩,
  ⟨3883148,4142497⟩,
  ⟨3883050,4142404⟩,
  ⟨3882952,4142312⟩,
  ⟨3882854,4142219⟩
]

theorem screenA247400Block04928_04960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04928 screenA247400Boundary04960 screenA247400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4928 screenA247400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04960_04992 : List CellEndpoint := [
  ⟨3882756,4142127⟩,
  ⟨3882658,4142035⟩,
  ⟨3882560,4141942⟩,
  ⟨3882462,4141850⟩,
  ⟨3882364,4141757⟩,
  ⟨3882266,4141665⟩,
  ⟨3882168,4141573⟩,
  ⟨3882070,4141480⟩,
  ⟨3881972,4141388⟩,
  ⟨3881874,4141296⟩,
  ⟨3881776,4141203⟩,
  ⟨3881678,4141111⟩,
  ⟨3881581,4141019⟩,
  ⟨3881483,4140927⟩,
  ⟨3881385,4140834⟩,
  ⟨3881287,4140742⟩,
  ⟨3881190,4140650⟩,
  ⟨3881092,4140558⟩,
  ⟨3880994,4140466⟩,
  ⟨3880896,4140373⟩,
  ⟨3880799,4140281⟩,
  ⟨3880701,4140189⟩,
  ⟨3880603,4140097⟩,
  ⟨3880506,4140005⟩,
  ⟨3880408,4139913⟩,
  ⟨3880311,4139821⟩,
  ⟨3880213,4139729⟩,
  ⟨3880115,4139637⟩,
  ⟨3880018,4139545⟩,
  ⟨3879920,4139453⟩,
  ⟨3879823,4139361⟩,
  ⟨3879725,4139269⟩
]

theorem screenA247400Block04960_04992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04960 screenA247400Boundary04992 screenA247400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4960 screenA247400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04992_05024 : List CellEndpoint := [
  ⟨3879628,4139177⟩,
  ⟨3879530,4139085⟩,
  ⟨3879433,4138993⟩,
  ⟨3879336,4138901⟩,
  ⟨3879238,4138809⟩,
  ⟨3879141,4138718⟩,
  ⟨3879043,4138626⟩,
  ⟨3878946,4138534⟩,
  ⟨3878849,4138442⟩,
  ⟨3878751,4138350⟩,
  ⟨3878654,4138259⟩,
  ⟨3878557,4138167⟩,
  ⟨3878459,4138075⟩,
  ⟨3878362,4137983⟩,
  ⟨3878265,4137892⟩,
  ⟨3878168,4137800⟩,
  ⟨3878071,4137708⟩,
  ⟨3877973,4137617⟩,
  ⟨3877876,4137525⟩,
  ⟨3877779,4137433⟩,
  ⟨3877682,4137342⟩,
  ⟨3877585,4137250⟩,
  ⟨3877488,4137159⟩,
  ⟨3877391,4137067⟩,
  ⟨3877294,4136976⟩,
  ⟨3877197,4136884⟩,
  ⟨3877100,4136793⟩,
  ⟨3877003,4136701⟩,
  ⟨3876906,4136610⟩,
  ⟨3876809,4136518⟩,
  ⟨3876712,4136427⟩,
  ⟨3876615,4136335⟩
]

theorem screenA247400Block04992_05024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04992 screenA247400Boundary05024 screenA247400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4992 screenA247400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05024_05056 : List CellEndpoint := [
  ⟨3876518,4136244⟩,
  ⟨3876421,4136153⟩,
  ⟨3876324,4136061⟩,
  ⟨3876227,4135970⟩,
  ⟨3876130,4135878⟩,
  ⟨3876033,4135787⟩,
  ⟨3875937,4135696⟩,
  ⟨3875840,4135605⟩,
  ⟨3875743,4135513⟩,
  ⟨3875646,4135422⟩,
  ⟨3875549,4135331⟩,
  ⟨3875453,4135240⟩,
  ⟨3875356,4135148⟩,
  ⟨3875259,4135057⟩,
  ⟨3875163,4134966⟩,
  ⟨3875066,4134875⟩,
  ⟨3874969,4134784⟩,
  ⟨3874873,4134693⟩,
  ⟨3874776,4134601⟩,
  ⟨3874679,4134510⟩,
  ⟨3874583,4134419⟩,
  ⟨3874486,4134328⟩,
  ⟨3874390,4134237⟩,
  ⟨3874293,4134146⟩,
  ⟨3874197,4134055⟩,
  ⟨3874100,4133964⟩,
  ⟨3874004,4133873⟩,
  ⟨3873907,4133782⟩,
  ⟨3873811,4133691⟩,
  ⟨3873714,4133600⟩,
  ⟨3873618,4133509⟩,
  ⟨3873522,4133418⟩
]

theorem screenA247400Block05024_05056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05024 screenA247400Boundary05056 screenA247400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5024 screenA247400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05056_05088 : List CellEndpoint := [
  ⟨3873425,4133328⟩,
  ⟨3873329,4133237⟩,
  ⟨3873232,4133146⟩,
  ⟨3873136,4133055⟩,
  ⟨3873040,4132964⟩,
  ⟨3872944,4132873⟩,
  ⟨3872847,4132783⟩,
  ⟨3872751,4132692⟩,
  ⟨3872655,4132601⟩,
  ⟨3872559,4132510⟩,
  ⟨3872462,4132420⟩,
  ⟨3872366,4132329⟩,
  ⟨3872270,4132238⟩,
  ⟨3872174,4132148⟩,
  ⟨3872078,4132057⟩,
  ⟨3871982,4131966⟩,
  ⟨3871885,4131876⟩,
  ⟨3871789,4131785⟩,
  ⟨3871693,4131694⟩,
  ⟨3871597,4131604⟩,
  ⟨3871501,4131513⟩,
  ⟨3871405,4131423⟩,
  ⟨3871309,4131332⟩,
  ⟨3871213,4131242⟩,
  ⟨3871117,4131151⟩,
  ⟨3871021,4131061⟩,
  ⟨3870925,4130970⟩,
  ⟨3870829,4130880⟩,
  ⟨3870733,4130789⟩,
  ⟨3870637,4130699⟩,
  ⟨3870542,4130609⟩,
  ⟨3870446,4130518⟩
]

theorem screenA247400Block05056_05088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05056 screenA247400Boundary05088 screenA247400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5056 screenA247400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05088_05120 : List CellEndpoint := [
  ⟨3870350,4130428⟩,
  ⟨3870254,4130337⟩,
  ⟨3870158,4130247⟩,
  ⟨3870062,4130157⟩,
  ⟨3869967,4130066⟩,
  ⟨3869871,4129976⟩,
  ⟨3869775,4129886⟩,
  ⟨3869679,4129796⟩,
  ⟨3869584,4129705⟩,
  ⟨3869488,4129615⟩,
  ⟨3869392,4129525⟩,
  ⟨3869297,4129435⟩,
  ⟨3869201,4129345⟩,
  ⟨3869105,4129254⟩,
  ⟨3869010,4129164⟩,
  ⟨3868914,4129074⟩,
  ⟨3868819,4128984⟩,
  ⟨3868723,4128894⟩,
  ⟨3868628,4128804⟩,
  ⟨3868532,4128714⟩,
  ⟨3868436,4128624⟩,
  ⟨3868341,4128534⟩,
  ⟨3868246,4128444⟩,
  ⟨3868150,4128354⟩,
  ⟨3868055,4128264⟩,
  ⟨3867959,4128174⟩,
  ⟨3867864,4128084⟩,
  ⟨3867768,4127994⟩,
  ⟨3867673,4127904⟩,
  ⟨3867578,4127814⟩,
  ⟨3867482,4127724⟩,
  ⟨3867387,4127634⟩
]

theorem screenA247400Block05088_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05088 screenA247400Boundary05120 screenA247400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5088 screenA247400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04608_04672 : List CellEndpoint := screenA247400Rows04608_04640++screenA247400Rows04640_04672
theorem screenA247400Block04608_04672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04608 screenA247400Boundary04672 screenA247400Rows04608_04672 :=
  screenA247400Block04608_04640.append screenA247400Block04640_04672

def screenA247400Rows04672_04736 : List CellEndpoint := screenA247400Rows04672_04704++screenA247400Rows04704_04736
theorem screenA247400Block04672_04736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04672 screenA247400Boundary04736 screenA247400Rows04672_04736 :=
  screenA247400Block04672_04704.append screenA247400Block04704_04736

def screenA247400Rows04608_04736 : List CellEndpoint := screenA247400Rows04608_04672++screenA247400Rows04672_04736
theorem screenA247400Block04608_04736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04608 screenA247400Boundary04736 screenA247400Rows04608_04736 :=
  screenA247400Block04608_04672.append screenA247400Block04672_04736

def screenA247400Rows04736_04800 : List CellEndpoint := screenA247400Rows04736_04768++screenA247400Rows04768_04800
theorem screenA247400Block04736_04800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04736 screenA247400Boundary04800 screenA247400Rows04736_04800 :=
  screenA247400Block04736_04768.append screenA247400Block04768_04800

def screenA247400Rows04800_04864 : List CellEndpoint := screenA247400Rows04800_04832++screenA247400Rows04832_04864
theorem screenA247400Block04800_04864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04800 screenA247400Boundary04864 screenA247400Rows04800_04864 :=
  screenA247400Block04800_04832.append screenA247400Block04832_04864

def screenA247400Rows04736_04864 : List CellEndpoint := screenA247400Rows04736_04800++screenA247400Rows04800_04864
theorem screenA247400Block04736_04864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04736 screenA247400Boundary04864 screenA247400Rows04736_04864 :=
  screenA247400Block04736_04800.append screenA247400Block04800_04864

def screenA247400Rows04608_04864 : List CellEndpoint := screenA247400Rows04608_04736++screenA247400Rows04736_04864
theorem screenA247400Block04608_04864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04608 screenA247400Boundary04864 screenA247400Rows04608_04864 :=
  screenA247400Block04608_04736.append screenA247400Block04736_04864

def screenA247400Rows04864_04928 : List CellEndpoint := screenA247400Rows04864_04896++screenA247400Rows04896_04928
theorem screenA247400Block04864_04928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04864 screenA247400Boundary04928 screenA247400Rows04864_04928 :=
  screenA247400Block04864_04896.append screenA247400Block04896_04928

def screenA247400Rows04928_04992 : List CellEndpoint := screenA247400Rows04928_04960++screenA247400Rows04960_04992
theorem screenA247400Block04928_04992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04928 screenA247400Boundary04992 screenA247400Rows04928_04992 :=
  screenA247400Block04928_04960.append screenA247400Block04960_04992

def screenA247400Rows04864_04992 : List CellEndpoint := screenA247400Rows04864_04928++screenA247400Rows04928_04992
theorem screenA247400Block04864_04992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04864 screenA247400Boundary04992 screenA247400Rows04864_04992 :=
  screenA247400Block04864_04928.append screenA247400Block04928_04992

def screenA247400Rows04992_05056 : List CellEndpoint := screenA247400Rows04992_05024++screenA247400Rows05024_05056
theorem screenA247400Block04992_05056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04992 screenA247400Boundary05056 screenA247400Rows04992_05056 :=
  screenA247400Block04992_05024.append screenA247400Block05024_05056

def screenA247400Rows05056_05120 : List CellEndpoint := screenA247400Rows05056_05088++screenA247400Rows05088_05120
theorem screenA247400Block05056_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05056 screenA247400Boundary05120 screenA247400Rows05056_05120 :=
  screenA247400Block05056_05088.append screenA247400Block05088_05120

def screenA247400Rows04992_05120 : List CellEndpoint := screenA247400Rows04992_05056++screenA247400Rows05056_05120
theorem screenA247400Block04992_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04992 screenA247400Boundary05120 screenA247400Rows04992_05120 :=
  screenA247400Block04992_05056.append screenA247400Block05056_05120

def screenA247400Rows04864_05120 : List CellEndpoint := screenA247400Rows04864_04992++screenA247400Rows04992_05120
theorem screenA247400Block04864_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04864 screenA247400Boundary05120 screenA247400Rows04864_05120 :=
  screenA247400Block04864_04992.append screenA247400Block04992_05120

def screenA247400Rows04608_05120 : List CellEndpoint := screenA247400Rows04608_04864++screenA247400Rows04864_05120
theorem screenA247400Block04608_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04608 screenA247400Boundary05120 screenA247400Rows04608_05120 :=
  screenA247400Block04608_04864.append screenA247400Block04864_05120

end V8.RealModel.ScreenGrid
