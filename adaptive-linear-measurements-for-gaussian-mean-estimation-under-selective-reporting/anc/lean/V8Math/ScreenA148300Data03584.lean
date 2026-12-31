import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows03584_03616 : List CellEndpoint := [
  ⟨3910481,4168317⟩,
  ⟨3910346,4168190⟩,
  ⟨3910211,4168063⟩,
  ⟨3910077,4167936⟩,
  ⟨3909942,4167809⟩,
  ⟨3909808,4167681⟩,
  ⟨3909673,4167554⟩,
  ⟨3909538,4167427⟩,
  ⟨3909404,4167300⟩,
  ⟨3909269,4167173⟩,
  ⟨3909135,4167047⟩,
  ⟨3909001,4166920⟩,
  ⟨3908866,4166793⟩,
  ⟨3908732,4166666⟩,
  ⟨3908598,4166539⟩,
  ⟨3908463,4166412⟩,
  ⟨3908329,4166286⟩,
  ⟨3908195,4166159⟩,
  ⟨3908061,4166032⟩,
  ⟨3907927,4165906⟩,
  ⟨3907792,4165779⟩,
  ⟨3907658,4165653⟩,
  ⟨3907524,4165526⟩,
  ⟨3907390,4165399⟩,
  ⟨3907256,4165273⟩,
  ⟨3907122,4165147⟩,
  ⟨3906988,4165020⟩,
  ⟨3906855,4164894⟩,
  ⟨3906721,4164767⟩,
  ⟨3906587,4164641⟩,
  ⟨3906453,4164515⟩,
  ⟨3906319,4164389⟩
]

theorem screenA148300Block03584_03616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03584 screenA148300Boundary03616 screenA148300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3584 screenA148300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03616_03648 : List CellEndpoint := [
  ⟨3906186,4164262⟩,
  ⟨3906052,4164136⟩,
  ⟨3905918,4164010⟩,
  ⟨3905785,4163884⟩,
  ⟨3905651,4163758⟩,
  ⟨3905518,4163632⟩,
  ⟨3905384,4163506⟩,
  ⟨3905251,4163380⟩,
  ⟨3905117,4163254⟩,
  ⟨3904984,4163128⟩,
  ⟨3904850,4163002⟩,
  ⟨3904717,4162876⟩,
  ⟨3904584,4162750⟩,
  ⟨3904450,4162624⟩,
  ⟨3904317,4162498⟩,
  ⟨3904184,4162373⟩,
  ⟨3904051,4162247⟩,
  ⟨3903918,4162121⟩,
  ⟨3903784,4161996⟩,
  ⟨3903651,4161870⟩,
  ⟨3903518,4161744⟩,
  ⟨3903385,4161619⟩,
  ⟨3903252,4161493⟩,
  ⟨3903119,4161368⟩,
  ⟨3902986,4161242⟩,
  ⟨3902853,4161117⟩,
  ⟨3902721,4160991⟩,
  ⟨3902588,4160866⟩,
  ⟨3902455,4160741⟩,
  ⟨3902322,4160615⟩,
  ⟨3902189,4160490⟩,
  ⟨3902057,4160365⟩
]

theorem screenA148300Block03616_03648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03616 screenA148300Boundary03648 screenA148300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3616 screenA148300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03648_03680 : List CellEndpoint := [
  ⟨3901924,4160240⟩,
  ⟨3901791,4160114⟩,
  ⟨3901659,4159989⟩,
  ⟨3901526,4159864⟩,
  ⟨3901394,4159739⟩,
  ⟨3901261,4159614⟩,
  ⟨3901129,4159489⟩,
  ⟨3900996,4159364⟩,
  ⟨3900864,4159239⟩,
  ⟨3900731,4159114⟩,
  ⟨3900599,4158989⟩,
  ⟨3900467,4158864⟩,
  ⟨3900334,4158739⟩,
  ⟨3900202,4158615⟩,
  ⟨3900070,4158490⟩,
  ⟨3899938,4158365⟩,
  ⟨3899806,4158240⟩,
  ⟨3899674,4158116⟩,
  ⟨3899541,4157991⟩,
  ⟨3899409,4157866⟩,
  ⟨3899277,4157742⟩,
  ⟨3899145,4157617⟩,
  ⟨3899013,4157492⟩,
  ⟨3898881,4157368⟩,
  ⟨3898750,4157243⟩,
  ⟨3898618,4157119⟩,
  ⟨3898486,4156995⟩,
  ⟨3898354,4156870⟩,
  ⟨3898222,4156746⟩,
  ⟨3898090,4156621⟩,
  ⟨3897959,4156497⟩,
  ⟨3897827,4156373⟩
]

theorem screenA148300Block03648_03680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03648 screenA148300Boundary03680 screenA148300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3648 screenA148300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03680_03712 : List CellEndpoint := [
  ⟨3897695,4156249⟩,
  ⟨3897564,4156124⟩,
  ⟨3897432,4156000⟩,
  ⟨3897301,4155876⟩,
  ⟨3897169,4155752⟩,
  ⟨3897038,4155628⟩,
  ⟨3896906,4155504⟩,
  ⟨3896775,4155380⟩,
  ⟨3896643,4155256⟩,
  ⟨3896512,4155132⟩,
  ⟨3896381,4155008⟩,
  ⟨3896249,4154884⟩,
  ⟨3896118,4154760⟩,
  ⟨3895987,4154636⟩,
  ⟨3895856,4154512⟩,
  ⟨3895725,4154389⟩,
  ⟨3895593,4154265⟩,
  ⟨3895462,4154141⟩,
  ⟨3895331,4154017⟩,
  ⟨3895200,4153894⟩,
  ⟨3895069,4153770⟩,
  ⟨3894938,4153647⟩,
  ⟨3894807,4153523⟩,
  ⟨3894676,4153399⟩,
  ⟨3894545,4153276⟩,
  ⟨3894415,4153152⟩,
  ⟨3894284,4153029⟩,
  ⟨3894153,4152905⟩,
  ⟨3894022,4152782⟩,
  ⟨3893891,4152659⟩,
  ⟨3893761,4152535⟩,
  ⟨3893630,4152412⟩
]

theorem screenA148300Block03680_03712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03680 screenA148300Boundary03712 screenA148300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3680 screenA148300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03712_03744 : List CellEndpoint := [
  ⟨3893499,4152289⟩,
  ⟨3893369,4152166⟩,
  ⟨3893238,4152042⟩,
  ⟨3893108,4151919⟩,
  ⟨3892977,4151796⟩,
  ⟨3892847,4151673⟩,
  ⟨3892716,4151550⟩,
  ⟨3892586,4151427⟩,
  ⟨3892455,4151304⟩,
  ⟨3892325,4151181⟩,
  ⟨3892195,4151058⟩,
  ⟨3892064,4150935⟩,
  ⟨3891934,4150812⟩,
  ⟨3891804,4150689⟩,
  ⟨3891674,4150566⟩,
  ⟨3891543,4150443⟩,
  ⟨3891413,4150320⟩,
  ⟨3891283,4150198⟩,
  ⟨3891153,4150075⟩,
  ⟨3891023,4149952⟩,
  ⟨3890893,4149829⟩,
  ⟨3890763,4149707⟩,
  ⟨3890633,4149584⟩,
  ⟨3890503,4149462⟩,
  ⟨3890373,4149339⟩,
  ⟨3890243,4149216⟩,
  ⟨3890114,4149094⟩,
  ⟨3889984,4148971⟩,
  ⟨3889854,4148849⟩,
  ⟨3889724,4148727⟩,
  ⟨3889595,4148604⟩,
  ⟨3889465,4148482⟩
]

theorem screenA148300Block03712_03744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03712 screenA148300Boundary03744 screenA148300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3712 screenA148300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03744_03776 : List CellEndpoint := [
  ⟨3889335,4148359⟩,
  ⟨3889206,4148237⟩,
  ⟨3889076,4148115⟩,
  ⟨3888946,4147993⟩,
  ⟨3888817,4147870⟩,
  ⟨3888687,4147748⟩,
  ⟨3888558,4147626⟩,
  ⟨3888429,4147504⟩,
  ⟨3888299,4147382⟩,
  ⟨3888170,4147260⟩,
  ⟨3888040,4147138⟩,
  ⟨3887911,4147016⟩,
  ⟨3887782,4146894⟩,
  ⟨3887653,4146772⟩,
  ⟨3887523,4146650⟩,
  ⟨3887394,4146528⟩,
  ⟨3887265,4146406⟩,
  ⟨3887136,4146284⟩,
  ⟨3887007,4146163⟩,
  ⟨3886878,4146041⟩,
  ⟨3886749,4145919⟩,
  ⟨3886620,4145797⟩,
  ⟨3886491,4145676⟩,
  ⟨3886362,4145554⟩,
  ⟨3886233,4145432⟩,
  ⟨3886104,4145311⟩,
  ⟨3885975,4145189⟩,
  ⟨3885846,4145068⟩,
  ⟨3885717,4144946⟩,
  ⟨3885589,4144825⟩,
  ⟨3885460,4144703⟩,
  ⟨3885331,4144582⟩
]

theorem screenA148300Block03744_03776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03744 screenA148300Boundary03776 screenA148300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3744 screenA148300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03776_03808 : List CellEndpoint := [
  ⟨3885203,4144460⟩,
  ⟨3885074,4144339⟩,
  ⟨3884945,4144218⟩,
  ⟨3884817,4144096⟩,
  ⟨3884688,4143975⟩,
  ⟨3884560,4143854⟩,
  ⟨3884431,4143733⟩,
  ⟨3884303,4143611⟩,
  ⟨3884174,4143490⟩,
  ⟨3884046,4143369⟩,
  ⟨3883917,4143248⟩,
  ⟨3883789,4143127⟩,
  ⟨3883661,4143006⟩,
  ⟨3883532,4142885⟩,
  ⟨3883404,4142764⟩,
  ⟨3883276,4142643⟩,
  ⟨3883148,4142522⟩,
  ⟨3883020,4142401⟩,
  ⟨3882892,4142280⟩,
  ⟨3882763,4142159⟩,
  ⟨3882635,4142038⟩,
  ⟨3882507,4141918⟩,
  ⟨3882379,4141797⟩,
  ⟨3882251,4141676⟩,
  ⟨3882123,4141555⟩,
  ⟨3881995,4141435⟩,
  ⟨3881867,4141314⟩,
  ⟨3881740,4141193⟩,
  ⟨3881612,4141073⟩,
  ⟨3881484,4140952⟩,
  ⟨3881356,4140832⟩,
  ⟨3881228,4140711⟩
]

theorem screenA148300Block03776_03808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03776 screenA148300Boundary03808 screenA148300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3776 screenA148300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03808_03840 : List CellEndpoint := [
  ⟨3881101,4140591⟩,
  ⟨3880973,4140470⟩,
  ⟨3880845,4140350⟩,
  ⟨3880718,4140229⟩,
  ⟨3880590,4140109⟩,
  ⟨3880463,4139989⟩,
  ⟨3880335,4139868⟩,
  ⟨3880208,4139748⟩,
  ⟨3880080,4139628⟩,
  ⟨3879953,4139508⟩,
  ⟨3879825,4139387⟩,
  ⟨3879698,4139267⟩,
  ⟨3879570,4139147⟩,
  ⟨3879443,4139027⟩,
  ⟨3879316,4138907⟩,
  ⟨3879189,4138787⟩,
  ⟨3879061,4138667⟩,
  ⟨3878934,4138547⟩,
  ⟨3878807,4138427⟩,
  ⟨3878680,4138307⟩,
  ⟨3878553,4138187⟩,
  ⟨3878426,4138067⟩,
  ⟨3878298,4137947⟩,
  ⟨3878171,4137827⟩,
  ⟨3878044,4137708⟩,
  ⟨3877917,4137588⟩,
  ⟨3877791,4137468⟩,
  ⟨3877664,4137348⟩,
  ⟨3877537,4137229⟩,
  ⟨3877410,4137109⟩,
  ⟨3877283,4136989⟩,
  ⟨3877156,4136870⟩
]

theorem screenA148300Block03808_03840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03808 screenA148300Boundary03840 screenA148300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3808 screenA148300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03840_03872 : List CellEndpoint := [
  ⟨3877029,4136750⟩,
  ⟨3876903,4136631⟩,
  ⟨3876776,4136511⟩,
  ⟨3876649,4136392⟩,
  ⟨3876523,4136272⟩,
  ⟨3876396,4136153⟩,
  ⟨3876269,4136033⟩,
  ⟨3876143,4135914⟩,
  ⟨3876016,4135795⟩,
  ⟨3875890,4135675⟩,
  ⟨3875763,4135556⟩,
  ⟨3875637,4135437⟩,
  ⟨3875510,4135318⟩,
  ⟨3875384,4135198⟩,
  ⟨3875258,4135079⟩,
  ⟨3875131,4134960⟩,
  ⟨3875005,4134841⟩,
  ⟨3874879,4134722⟩,
  ⟨3874752,4134603⟩,
  ⟨3874626,4134484⟩,
  ⟨3874500,4134365⟩,
  ⟨3874374,4134246⟩,
  ⟨3874248,4134127⟩,
  ⟨3874122,4134008⟩,
  ⟨3873996,4133889⟩,
  ⟨3873870,4133770⟩,
  ⟨3873744,4133651⟩,
  ⟨3873618,4133532⟩,
  ⟨3873492,4133413⟩,
  ⟨3873366,4133295⟩,
  ⟨3873240,4133176⟩,
  ⟨3873114,4133057⟩
]

theorem screenA148300Block03840_03872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03840 screenA148300Boundary03872 screenA148300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3840 screenA148300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03872_03904 : List CellEndpoint := [
  ⟨3872988,4132939⟩,
  ⟨3872862,4132820⟩,
  ⟨3872736,4132701⟩,
  ⟨3872611,4132583⟩,
  ⟨3872485,4132464⟩,
  ⟨3872359,4132346⟩,
  ⟨3872234,4132227⟩,
  ⟨3872108,4132108⟩,
  ⟨3871982,4131990⟩,
  ⟨3871857,4131872⟩,
  ⟨3871731,4131753⟩,
  ⟨3871606,4131635⟩,
  ⟨3871480,4131516⟩,
  ⟨3871355,4131398⟩,
  ⟨3871229,4131280⟩,
  ⟨3871104,4131162⟩,
  ⟨3870978,4131043⟩,
  ⟨3870853,4130925⟩,
  ⟨3870728,4130807⟩,
  ⟨3870602,4130689⟩,
  ⟨3870477,4130571⟩,
  ⟨3870352,4130452⟩,
  ⟨3870227,4130334⟩,
  ⟨3870101,4130216⟩,
  ⟨3869976,4130098⟩,
  ⟨3869851,4129980⟩,
  ⟨3869726,4129862⟩,
  ⟨3869601,4129744⟩,
  ⟨3869476,4129626⟩,
  ⟨3869351,4129509⟩,
  ⟨3869226,4129391⟩,
  ⟨3869101,4129273⟩
]

theorem screenA148300Block03872_03904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03872 screenA148300Boundary03904 screenA148300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3872 screenA148300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03904_03936 : List CellEndpoint := [
  ⟨3868976,4129155⟩,
  ⟨3868851,4129037⟩,
  ⟨3868726,4128919⟩,
  ⟨3868601,4128802⟩,
  ⟨3868477,4128684⟩,
  ⟨3868352,4128566⟩,
  ⟨3868227,4128449⟩,
  ⟨3868102,4128331⟩,
  ⟨3867978,4128213⟩,
  ⟨3867853,4128096⟩,
  ⟨3867728,4127978⟩,
  ⟨3867604,4127861⟩,
  ⟨3867479,4127743⟩,
  ⟨3867355,4127626⟩,
  ⟨3867230,4127508⟩,
  ⟨3867105,4127391⟩,
  ⟨3866981,4127274⟩,
  ⟨3866857,4127156⟩,
  ⟨3866732,4127039⟩,
  ⟨3866608,4126922⟩,
  ⟨3866483,4126804⟩,
  ⟨3866359,4126687⟩,
  ⟨3866235,4126570⟩,
  ⟨3866110,4126453⟩,
  ⟨3865986,4126336⟩,
  ⟨3865862,4126218⟩,
  ⟨3865738,4126101⟩,
  ⟨3865614,4125984⟩,
  ⟨3865489,4125867⟩,
  ⟨3865365,4125750⟩,
  ⟨3865241,4125633⟩,
  ⟨3865117,4125516⟩
]

theorem screenA148300Block03904_03936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03904 screenA148300Boundary03936 screenA148300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3904 screenA148300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03936_03968 : List CellEndpoint := [
  ⟨3864993,4125399⟩,
  ⟨3864869,4125282⟩,
  ⟨3864745,4125165⟩,
  ⟨3864621,4125049⟩,
  ⟨3864497,4124932⟩,
  ⟨3864373,4124815⟩,
  ⟨3864250,4124698⟩,
  ⟨3864126,4124581⟩,
  ⟨3864002,4124465⟩,
  ⟨3863878,4124348⟩,
  ⟨3863754,4124231⟩,
  ⟨3863631,4124115⟩,
  ⟨3863507,4123998⟩,
  ⟨3863383,4123881⟩,
  ⟨3863260,4123765⟩,
  ⟨3863136,4123648⟩,
  ⟨3863012,4123532⟩,
  ⟨3862889,4123415⟩,
  ⟨3862765,4123299⟩,
  ⟨3862642,4123182⟩,
  ⟨3862518,4123066⟩,
  ⟨3862395,4122949⟩,
  ⟨3862271,4122833⟩,
  ⟨3862148,4122717⟩,
  ⟨3862025,4122600⟩,
  ⟨3861901,4122484⟩,
  ⟨3861778,4122368⟩,
  ⟨3861655,4122252⟩,
  ⟨3861532,4122135⟩,
  ⟨3861408,4122019⟩,
  ⟨3861285,4121903⟩,
  ⟨3861162,4121787⟩
]

theorem screenA148300Block03936_03968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03936 screenA148300Boundary03968 screenA148300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3936 screenA148300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03968_04000 : List CellEndpoint := [
  ⟨3861039,4121671⟩,
  ⟨3860916,4121555⟩,
  ⟨3860793,4121439⟩,
  ⟨3860669,4121323⟩,
  ⟨3860546,4121207⟩,
  ⟨3860423,4121091⟩,
  ⟨3860300,4120975⟩,
  ⟨3860177,4120859⟩,
  ⟨3860055,4120743⟩,
  ⟨3859932,4120627⟩,
  ⟨3859809,4120511⟩,
  ⟨3859686,4120395⟩,
  ⟨3859563,4120280⟩,
  ⟨3859440,4120164⟩,
  ⟨3859318,4120048⟩,
  ⟨3859195,4119932⟩,
  ⟨3859072,4119817⟩,
  ⟨3858949,4119701⟩,
  ⟨3858827,4119585⟩,
  ⟨3858704,4119470⟩,
  ⟨3858582,4119354⟩,
  ⟨3858459,4119239⟩,
  ⟨3858336,4119123⟩,
  ⟨3858214,4119008⟩,
  ⟨3858091,4118892⟩,
  ⟨3857969,4118777⟩,
  ⟨3857847,4118661⟩,
  ⟨3857724,4118546⟩,
  ⟨3857602,4118431⟩,
  ⟨3857479,4118315⟩,
  ⟨3857357,4118200⟩,
  ⟨3857235,4118085⟩
]

theorem screenA148300Block03968_04000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03968 screenA148300Boundary04000 screenA148300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3968 screenA148300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04000_04032 : List CellEndpoint := [
  ⟨3857112,4117969⟩,
  ⟨3856990,4117854⟩,
  ⟨3856868,4117739⟩,
  ⟨3856746,4117624⟩,
  ⟨3856624,4117508⟩,
  ⟨3856502,4117393⟩,
  ⟨3856379,4117278⟩,
  ⟨3856257,4117163⟩,
  ⟨3856135,4117048⟩,
  ⟨3856013,4116933⟩,
  ⟨3855891,4116818⟩,
  ⟨3855769,4116703⟩,
  ⟨3855647,4116588⟩,
  ⟨3855525,4116473⟩,
  ⟨3855403,4116358⟩,
  ⟨3855282,4116243⟩,
  ⟨3855160,4116129⟩,
  ⟨3855038,4116014⟩,
  ⟨3854916,4115899⟩,
  ⟨3854794,4115784⟩,
  ⟨3854673,4115669⟩,
  ⟨3854551,4115555⟩,
  ⟨3854429,4115440⟩,
  ⟨3854308,4115325⟩,
  ⟨3854186,4115211⟩,
  ⟨3854064,4115096⟩,
  ⟨3853943,4114981⟩,
  ⟨3853821,4114867⟩,
  ⟨3853700,4114752⟩,
  ⟨3853578,4114638⟩,
  ⟨3853457,4114523⟩,
  ⟨3853335,4114409⟩
]

theorem screenA148300Block04000_04032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04000 screenA148300Boundary04032 screenA148300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4000 screenA148300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04032_04064 : List CellEndpoint := [
  ⟨3853214,4114294⟩,
  ⟨3853093,4114180⟩,
  ⟨3852971,4114066⟩,
  ⟨3852850,4113951⟩,
  ⟨3852729,4113837⟩,
  ⟨3852607,4113722⟩,
  ⟨3852486,4113608⟩,
  ⟨3852365,4113494⟩,
  ⟨3852244,4113380⟩,
  ⟨3852122,4113265⟩,
  ⟨3852001,4113151⟩,
  ⟨3851880,4113037⟩,
  ⟨3851759,4112923⟩,
  ⟨3851638,4112809⟩,
  ⟨3851517,4112695⟩,
  ⟨3851396,4112581⟩,
  ⟨3851275,4112467⟩,
  ⟨3851154,4112353⟩,
  ⟨3851033,4112239⟩,
  ⟨3850912,4112125⟩,
  ⟨3850791,4112011⟩,
  ⟨3850670,4111897⟩,
  ⟨3850549,4111783⟩,
  ⟨3850429,4111669⟩,
  ⟨3850308,4111555⟩,
  ⟨3850187,4111441⟩,
  ⟨3850066,4111328⟩,
  ⟨3849946,4111214⟩,
  ⟨3849825,4111100⟩,
  ⟨3849704,4110986⟩,
  ⟨3849584,4110873⟩,
  ⟨3849463,4110759⟩
]

theorem screenA148300Block04032_04064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04032 screenA148300Boundary04064 screenA148300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4032 screenA148300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04064_04096 : List CellEndpoint := [
  ⟨3849343,4110645⟩,
  ⟨3849222,4110532⟩,
  ⟨3849102,4110418⟩,
  ⟨3848981,4110305⟩,
  ⟨3848861,4110191⟩,
  ⟨3848740,4110078⟩,
  ⟨3848620,4109964⟩,
  ⟨3848499,4109851⟩,
  ⟨3848379,4109737⟩,
  ⟨3848259,4109624⟩,
  ⟨3848138,4109510⟩,
  ⟨3848018,4109397⟩,
  ⟨3847898,4109284⟩,
  ⟨3847778,4109170⟩,
  ⟨3847657,4109057⟩,
  ⟨3847537,4108944⟩,
  ⟨3847417,4108831⟩,
  ⟨3847297,4108717⟩,
  ⟨3847177,4108604⟩,
  ⟨3847057,4108491⟩,
  ⟨3846937,4108378⟩,
  ⟨3846817,4108265⟩,
  ⟨3846697,4108152⟩,
  ⟨3846577,4108039⟩,
  ⟨3846457,4107926⟩,
  ⟨3846337,4107813⟩,
  ⟨3846217,4107700⟩,
  ⟨3846097,4107587⟩,
  ⟨3845977,4107474⟩,
  ⟨3845857,4107361⟩,
  ⟨3845738,4107248⟩,
  ⟨3845618,4107135⟩
]

theorem screenA148300Block04064_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04064 screenA148300Boundary04096 screenA148300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4064 screenA148300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03584_03648 : List CellEndpoint := screenA148300Rows03584_03616++screenA148300Rows03616_03648
theorem screenA148300Block03584_03648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03584 screenA148300Boundary03648 screenA148300Rows03584_03648 :=
  screenA148300Block03584_03616.append screenA148300Block03616_03648

def screenA148300Rows03648_03712 : List CellEndpoint := screenA148300Rows03648_03680++screenA148300Rows03680_03712
theorem screenA148300Block03648_03712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03648 screenA148300Boundary03712 screenA148300Rows03648_03712 :=
  screenA148300Block03648_03680.append screenA148300Block03680_03712

def screenA148300Rows03584_03712 : List CellEndpoint := screenA148300Rows03584_03648++screenA148300Rows03648_03712
theorem screenA148300Block03584_03712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03584 screenA148300Boundary03712 screenA148300Rows03584_03712 :=
  screenA148300Block03584_03648.append screenA148300Block03648_03712

def screenA148300Rows03712_03776 : List CellEndpoint := screenA148300Rows03712_03744++screenA148300Rows03744_03776
theorem screenA148300Block03712_03776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03712 screenA148300Boundary03776 screenA148300Rows03712_03776 :=
  screenA148300Block03712_03744.append screenA148300Block03744_03776

def screenA148300Rows03776_03840 : List CellEndpoint := screenA148300Rows03776_03808++screenA148300Rows03808_03840
theorem screenA148300Block03776_03840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03776 screenA148300Boundary03840 screenA148300Rows03776_03840 :=
  screenA148300Block03776_03808.append screenA148300Block03808_03840

def screenA148300Rows03712_03840 : List CellEndpoint := screenA148300Rows03712_03776++screenA148300Rows03776_03840
theorem screenA148300Block03712_03840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03712 screenA148300Boundary03840 screenA148300Rows03712_03840 :=
  screenA148300Block03712_03776.append screenA148300Block03776_03840

def screenA148300Rows03584_03840 : List CellEndpoint := screenA148300Rows03584_03712++screenA148300Rows03712_03840
theorem screenA148300Block03584_03840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03584 screenA148300Boundary03840 screenA148300Rows03584_03840 :=
  screenA148300Block03584_03712.append screenA148300Block03712_03840

def screenA148300Rows03840_03904 : List CellEndpoint := screenA148300Rows03840_03872++screenA148300Rows03872_03904
theorem screenA148300Block03840_03904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03840 screenA148300Boundary03904 screenA148300Rows03840_03904 :=
  screenA148300Block03840_03872.append screenA148300Block03872_03904

def screenA148300Rows03904_03968 : List CellEndpoint := screenA148300Rows03904_03936++screenA148300Rows03936_03968
theorem screenA148300Block03904_03968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03904 screenA148300Boundary03968 screenA148300Rows03904_03968 :=
  screenA148300Block03904_03936.append screenA148300Block03936_03968

def screenA148300Rows03840_03968 : List CellEndpoint := screenA148300Rows03840_03904++screenA148300Rows03904_03968
theorem screenA148300Block03840_03968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03840 screenA148300Boundary03968 screenA148300Rows03840_03968 :=
  screenA148300Block03840_03904.append screenA148300Block03904_03968

def screenA148300Rows03968_04032 : List CellEndpoint := screenA148300Rows03968_04000++screenA148300Rows04000_04032
theorem screenA148300Block03968_04032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03968 screenA148300Boundary04032 screenA148300Rows03968_04032 :=
  screenA148300Block03968_04000.append screenA148300Block04000_04032

def screenA148300Rows04032_04096 : List CellEndpoint := screenA148300Rows04032_04064++screenA148300Rows04064_04096
theorem screenA148300Block04032_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04032 screenA148300Boundary04096 screenA148300Rows04032_04096 :=
  screenA148300Block04032_04064.append screenA148300Block04064_04096

def screenA148300Rows03968_04096 : List CellEndpoint := screenA148300Rows03968_04032++screenA148300Rows04032_04096
theorem screenA148300Block03968_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03968 screenA148300Boundary04096 screenA148300Rows03968_04096 :=
  screenA148300Block03968_04032.append screenA148300Block04032_04096

def screenA148300Rows03840_04096 : List CellEndpoint := screenA148300Rows03840_03968++screenA148300Rows03968_04096
theorem screenA148300Block03840_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03840 screenA148300Boundary04096 screenA148300Rows03840_04096 :=
  screenA148300Block03840_03968.append screenA148300Block03968_04096

def screenA148300Rows03584_04096 : List CellEndpoint := screenA148300Rows03584_03840++screenA148300Rows03840_04096
theorem screenA148300Block03584_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03584 screenA148300Boundary04096 screenA148300Rows03584_04096 :=
  screenA148300Block03584_03840.append screenA148300Block03840_04096

end V8.RealModel.ScreenGrid
