import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows09216_09248 : List CellEndpoint := [
  ⟨3779745,4045962⟩,
  ⟨3779690,4045911⟩,
  ⟨3779635,4045860⟩,
  ⟨3779581,4045809⟩,
  ⟨3779526,4045759⟩,
  ⟨3779472,4045708⟩,
  ⟨3779417,4045657⟩,
  ⟨3779362,4045606⟩,
  ⟨3779308,4045555⟩,
  ⟨3779253,4045505⟩,
  ⟨3779198,4045454⟩,
  ⟨3779144,4045403⟩,
  ⟨3779089,4045352⟩,
  ⟨3779035,4045301⟩,
  ⟨3778980,4045251⟩,
  ⟨3778925,4045200⟩,
  ⟨3778871,4045149⟩,
  ⟨3778816,4045098⟩,
  ⟨3778762,4045048⟩,
  ⟨3778707,4044997⟩,
  ⟨3778653,4044946⟩,
  ⟨3778598,4044895⟩,
  ⟨3778543,4044845⟩,
  ⟨3778489,4044794⟩,
  ⟨3778434,4044743⟩,
  ⟨3778380,4044693⟩,
  ⟨3778325,4044642⟩,
  ⟨3778271,4044591⟩,
  ⟨3778216,4044540⟩,
  ⟨3778162,4044490⟩,
  ⟨3778107,4044439⟩,
  ⟨3778053,4044388⟩
]

theorem screenA537900Block09216_09248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary09248 screenA537900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9216 screenA537900Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09248_09280 : List CellEndpoint := [
  ⟨3777998,4044338⟩,
  ⟨3777944,4044287⟩,
  ⟨3777889,4044236⟩,
  ⟨3777835,4044186⟩,
  ⟨3777780,4044135⟩,
  ⟨3777726,4044084⟩,
  ⟨3777671,4044034⟩,
  ⟨3777617,4043983⟩,
  ⟨3777562,4043933⟩,
  ⟨3777508,4043882⟩,
  ⟨3777453,4043831⟩,
  ⟨3777399,4043781⟩,
  ⟨3777345,4043730⟩,
  ⟨3777290,4043679⟩,
  ⟨3777236,4043629⟩,
  ⟨3777181,4043578⟩,
  ⟨3777127,4043528⟩,
  ⟨3777072,4043477⟩,
  ⟨3777018,4043426⟩,
  ⟨3776964,4043376⟩,
  ⟨3776909,4043325⟩,
  ⟨3776855,4043275⟩,
  ⟨3776800,4043224⟩,
  ⟨3776746,4043174⟩,
  ⟨3776692,4043123⟩,
  ⟨3776637,4043072⟩,
  ⟨3776583,4043022⟩,
  ⟨3776528,4042971⟩,
  ⟨3776474,4042921⟩,
  ⟨3776420,4042870⟩,
  ⟨3776365,4042820⟩,
  ⟨3776311,4042769⟩
]

theorem screenA537900Block09248_09280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09248 screenA537900Boundary09280 screenA537900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9248 screenA537900Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09280_09312 : List CellEndpoint := [
  ⟨3776257,4042719⟩,
  ⟨3776202,4042668⟩,
  ⟨3776148,4042618⟩,
  ⟨3776094,4042567⟩,
  ⟨3776039,4042517⟩,
  ⟨3775985,4042466⟩,
  ⟨3775931,4042416⟩,
  ⟨3775876,4042365⟩,
  ⟨3775822,4042315⟩,
  ⟨3775768,4042264⟩,
  ⟨3775713,4042214⟩,
  ⟨3775659,4042163⟩,
  ⟨3775605,4042113⟩,
  ⟨3775551,4042062⟩,
  ⟨3775496,4042012⟩,
  ⟨3775442,4041962⟩,
  ⟨3775388,4041911⟩,
  ⟨3775334,4041861⟩,
  ⟨3775279,4041810⟩,
  ⟨3775225,4041760⟩,
  ⟨3775171,4041709⟩,
  ⟨3775117,4041659⟩,
  ⟨3775062,4041609⟩,
  ⟨3775008,4041558⟩,
  ⟨3774954,4041508⟩,
  ⟨3774900,4041457⟩,
  ⟨3774845,4041407⟩,
  ⟨3774791,4041357⟩,
  ⟨3774737,4041306⟩,
  ⟨3774683,4041256⟩,
  ⟨3774629,4041205⟩,
  ⟨3774574,4041155⟩
]

theorem screenA537900Block09280_09312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09280 screenA537900Boundary09312 screenA537900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9280 screenA537900Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09312_09344 : List CellEndpoint := [
  ⟨3774520,4041105⟩,
  ⟨3774466,4041054⟩,
  ⟨3774412,4041004⟩,
  ⟨3774358,4040954⟩,
  ⟨3774303,4040903⟩,
  ⟨3774249,4040853⟩,
  ⟨3774195,4040803⟩,
  ⟨3774141,4040752⟩,
  ⟨3774087,4040702⟩,
  ⟨3774033,4040652⟩,
  ⟨3773978,4040601⟩,
  ⟨3773924,4040551⟩,
  ⟨3773870,4040501⟩,
  ⟨3773816,4040450⟩,
  ⟨3773762,4040400⟩,
  ⟨3773708,4040350⟩,
  ⟨3773654,4040300⟩,
  ⟨3773600,4040249⟩,
  ⟨3773545,4040199⟩,
  ⟨3773491,4040149⟩,
  ⟨3773437,4040099⟩,
  ⟨3773383,4040048⟩,
  ⟨3773329,4039998⟩,
  ⟨3773275,4039948⟩,
  ⟨3773221,4039898⟩,
  ⟨3773167,4039847⟩,
  ⟨3773113,4039797⟩,
  ⟨3773059,4039747⟩,
  ⟨3773005,4039697⟩,
  ⟨3772951,4039646⟩,
  ⟨3772897,4039596⟩,
  ⟨3772842,4039546⟩
]

theorem screenA537900Block09312_09344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09312 screenA537900Boundary09344 screenA537900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9312 screenA537900Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09344_09376 : List CellEndpoint := [
  ⟨3772788,4039496⟩,
  ⟨3772734,4039445⟩,
  ⟨3772680,4039395⟩,
  ⟨3772626,4039345⟩,
  ⟨3772572,4039295⟩,
  ⟨3772518,4039245⟩,
  ⟨3772464,4039195⟩,
  ⟨3772410,4039144⟩,
  ⟨3772356,4039094⟩,
  ⟨3772302,4039044⟩,
  ⟨3772248,4038994⟩,
  ⟨3772194,4038944⟩,
  ⟨3772140,4038894⟩,
  ⟨3772086,4038843⟩,
  ⟨3772032,4038793⟩,
  ⟨3771978,4038743⟩,
  ⟨3771924,4038693⟩,
  ⟨3771870,4038643⟩,
  ⟨3771817,4038593⟩,
  ⟨3771763,4038543⟩,
  ⟨3771709,4038493⟩,
  ⟨3771655,4038442⟩,
  ⟨3771601,4038392⟩,
  ⟨3771547,4038342⟩,
  ⟨3771493,4038292⟩,
  ⟨3771439,4038242⟩,
  ⟨3771385,4038192⟩,
  ⟨3771331,4038142⟩,
  ⟨3771277,4038092⟩,
  ⟨3771223,4038042⟩,
  ⟨3771169,4037992⟩,
  ⟨3771115,4037942⟩
]

theorem screenA537900Block09344_09376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09344 screenA537900Boundary09376 screenA537900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9344 screenA537900Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09376_09408 : List CellEndpoint := [
  ⟨3771062,4037892⟩,
  ⟨3771008,4037842⟩,
  ⟨3770954,4037791⟩,
  ⟨3770900,4037741⟩,
  ⟨3770846,4037691⟩,
  ⟨3770792,4037641⟩,
  ⟨3770738,4037591⟩,
  ⟨3770684,4037541⟩,
  ⟨3770631,4037491⟩,
  ⟨3770577,4037441⟩,
  ⟨3770523,4037391⟩,
  ⟨3770469,4037341⟩,
  ⟨3770415,4037291⟩,
  ⟨3770361,4037241⟩,
  ⟨3770308,4037191⟩,
  ⟨3770254,4037141⟩,
  ⟨3770200,4037091⟩,
  ⟨3770146,4037041⟩,
  ⟨3770092,4036991⟩,
  ⟨3770039,4036941⟩,
  ⟨3769985,4036891⟩,
  ⟨3769931,4036842⟩,
  ⟨3769877,4036792⟩,
  ⟨3769823,4036742⟩,
  ⟨3769770,4036692⟩,
  ⟨3769716,4036642⟩,
  ⟨3769662,4036592⟩,
  ⟨3769608,4036542⟩,
  ⟨3769555,4036492⟩,
  ⟨3769501,4036442⟩,
  ⟨3769447,4036392⟩,
  ⟨3769393,4036342⟩
]

theorem screenA537900Block09376_09408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09376 screenA537900Boundary09408 screenA537900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9376 screenA537900Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09408_09440 : List CellEndpoint := [
  ⟨3769340,4036292⟩,
  ⟨3769286,4036242⟩,
  ⟨3769232,4036193⟩,
  ⟨3769179,4036143⟩,
  ⟨3769125,4036093⟩,
  ⟨3769071,4036043⟩,
  ⟨3769017,4035993⟩,
  ⟨3768964,4035943⟩,
  ⟨3768910,4035893⟩,
  ⟨3768856,4035843⟩,
  ⟨3768803,4035794⟩,
  ⟨3768749,4035744⟩,
  ⟨3768695,4035694⟩,
  ⟨3768642,4035644⟩,
  ⟨3768588,4035594⟩,
  ⟨3768534,4035544⟩,
  ⟨3768481,4035495⟩,
  ⟨3768427,4035445⟩,
  ⟨3768373,4035395⟩,
  ⟨3768320,4035345⟩,
  ⟨3768266,4035295⟩,
  ⟨3768213,4035245⟩,
  ⟨3768159,4035196⟩,
  ⟨3768105,4035146⟩,
  ⟨3768052,4035096⟩,
  ⟨3767998,4035046⟩,
  ⟨3767944,4034997⟩,
  ⟨3767891,4034947⟩,
  ⟨3767837,4034897⟩,
  ⟨3767784,4034847⟩,
  ⟨3767730,4034797⟩,
  ⟨3767676,4034748⟩
]

theorem screenA537900Block09408_09440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09408 screenA537900Boundary09440 screenA537900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9408 screenA537900Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09440_09472 : List CellEndpoint := [
  ⟨3767623,4034698⟩,
  ⟨3767569,4034648⟩,
  ⟨3767516,4034598⟩,
  ⟨3767462,4034549⟩,
  ⟨3767409,4034499⟩,
  ⟨3767355,4034449⟩,
  ⟨3767301,4034400⟩,
  ⟨3767248,4034350⟩,
  ⟨3767194,4034300⟩,
  ⟨3767141,4034250⟩,
  ⟨3767087,4034201⟩,
  ⟨3767034,4034151⟩,
  ⟨3766980,4034101⟩,
  ⟨3766927,4034052⟩,
  ⟨3766873,4034002⟩,
  ⟨3766820,4033952⟩,
  ⟨3766766,4033903⟩,
  ⟨3766713,4033853⟩,
  ⟨3766659,4033803⟩,
  ⟨3766606,4033754⟩,
  ⟨3766552,4033704⟩,
  ⟨3766499,4033654⟩,
  ⟨3766445,4033605⟩,
  ⟨3766392,4033555⟩,
  ⟨3766338,4033505⟩,
  ⟨3766285,4033456⟩,
  ⟨3766231,4033406⟩,
  ⟨3766178,4033356⟩,
  ⟨3766124,4033307⟩,
  ⟨3766071,4033257⟩,
  ⟨3766017,4033208⟩,
  ⟨3765964,4033158⟩
]

theorem screenA537900Block09440_09472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09440 screenA537900Boundary09472 screenA537900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9440 screenA537900Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09472_09504 : List CellEndpoint := [
  ⟨3765910,4033108⟩,
  ⟨3765857,4033059⟩,
  ⟨3765804,4033009⟩,
  ⟨3765750,4032960⟩,
  ⟨3765697,4032910⟩,
  ⟨3765643,4032860⟩,
  ⟨3765590,4032811⟩,
  ⟨3765537,4032761⟩,
  ⟨3765483,4032712⟩,
  ⟨3765430,4032662⟩,
  ⟨3765376,4032613⟩,
  ⟨3765323,4032563⟩,
  ⟨3765270,4032514⟩,
  ⟨3765216,4032464⟩,
  ⟨3765163,4032414⟩,
  ⟨3765109,4032365⟩,
  ⟨3765056,4032315⟩,
  ⟨3765003,4032266⟩,
  ⟨3764949,4032216⟩,
  ⟨3764896,4032167⟩,
  ⟨3764843,4032117⟩,
  ⟨3764789,4032068⟩,
  ⟨3764736,4032018⟩,
  ⟨3764683,4031969⟩,
  ⟨3764629,4031919⟩,
  ⟨3764576,4031870⟩,
  ⟨3764523,4031820⟩,
  ⟨3764469,4031771⟩,
  ⟨3764416,4031721⟩,
  ⟨3764363,4031672⟩,
  ⟨3764309,4031623⟩,
  ⟨3764256,4031573⟩
]

theorem screenA537900Block09472_09504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09472 screenA537900Boundary09504 screenA537900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9472 screenA537900Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09504_09536 : List CellEndpoint := [
  ⟨3764203,4031524⟩,
  ⟨3764150,4031474⟩,
  ⟨3764096,4031425⟩,
  ⟨3764043,4031375⟩,
  ⟨3763990,4031326⟩,
  ⟨3763936,4031276⟩,
  ⟨3763883,4031227⟩,
  ⟨3763830,4031178⟩,
  ⟨3763777,4031128⟩,
  ⟨3763723,4031079⟩,
  ⟨3763670,4031029⟩,
  ⟨3763617,4030980⟩,
  ⟨3763564,4030931⟩,
  ⟨3763510,4030881⟩,
  ⟨3763457,4030832⟩,
  ⟨3763404,4030782⟩,
  ⟨3763351,4030733⟩,
  ⟨3763298,4030684⟩,
  ⟨3763244,4030634⟩,
  ⟨3763191,4030585⟩,
  ⟨3763138,4030536⟩,
  ⟨3763085,4030486⟩,
  ⟨3763032,4030437⟩,
  ⟨3762979,4030388⟩,
  ⟨3762925,4030338⟩,
  ⟨3762872,4030289⟩,
  ⟨3762819,4030240⟩,
  ⟨3762766,4030190⟩,
  ⟨3762713,4030141⟩,
  ⟨3762660,4030092⟩,
  ⟨3762606,4030042⟩,
  ⟨3762553,4029993⟩
]

theorem screenA537900Block09504_09536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09504 screenA537900Boundary09536 screenA537900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9504 screenA537900Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09536_09568 : List CellEndpoint := [
  ⟨3762500,4029944⟩,
  ⟨3762447,4029894⟩,
  ⟨3762394,4029845⟩,
  ⟨3762341,4029796⟩,
  ⟨3762288,4029747⟩,
  ⟨3762235,4029697⟩,
  ⟨3762181,4029648⟩,
  ⟨3762128,4029599⟩,
  ⟨3762075,4029549⟩,
  ⟨3762022,4029500⟩,
  ⟨3761969,4029451⟩,
  ⟨3761916,4029402⟩,
  ⟨3761863,4029352⟩,
  ⟨3761810,4029303⟩,
  ⟨3761757,4029254⟩,
  ⟨3761704,4029205⟩,
  ⟨3761651,4029155⟩,
  ⟨3761598,4029106⟩,
  ⟨3761545,4029057⟩,
  ⟨3761491,4029008⟩,
  ⟨3761438,4028959⟩,
  ⟨3761385,4028909⟩,
  ⟨3761332,4028860⟩,
  ⟨3761279,4028811⟩,
  ⟨3761226,4028762⟩,
  ⟨3761173,4028713⟩,
  ⟨3761120,4028663⟩,
  ⟨3761067,4028614⟩,
  ⟨3761014,4028565⟩,
  ⟨3760961,4028516⟩,
  ⟨3760908,4028467⟩,
  ⟨3760855,4028418⟩
]

theorem screenA537900Block09536_09568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09536 screenA537900Boundary09568 screenA537900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9536 screenA537900Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09568_09600 : List CellEndpoint := [
  ⟨3760802,4028368⟩,
  ⟨3760749,4028319⟩,
  ⟨3760696,4028270⟩,
  ⟨3760643,4028221⟩,
  ⟨3760590,4028172⟩,
  ⟨3760537,4028123⟩,
  ⟨3760484,4028074⟩,
  ⟨3760431,4028024⟩,
  ⟨3760378,4027975⟩,
  ⟨3760325,4027926⟩,
  ⟨3760272,4027877⟩,
  ⟨3760220,4027828⟩,
  ⟨3760167,4027779⟩,
  ⟨3760114,4027730⟩,
  ⟨3760061,4027681⟩,
  ⟨3760008,4027632⟩,
  ⟨3759955,4027583⟩,
  ⟨3759902,4027533⟩,
  ⟨3759849,4027484⟩,
  ⟨3759796,4027435⟩,
  ⟨3759743,4027386⟩,
  ⟨3759690,4027337⟩,
  ⟨3759637,4027288⟩,
  ⟨3759584,4027239⟩,
  ⟨3759532,4027190⟩,
  ⟨3759479,4027141⟩,
  ⟨3759426,4027092⟩,
  ⟨3759373,4027043⟩,
  ⟨3759320,4026994⟩,
  ⟨3759267,4026945⟩,
  ⟨3759214,4026896⟩,
  ⟨3759161,4026847⟩
]

theorem screenA537900Block09568_09600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09568 screenA537900Boundary09600 screenA537900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9568 screenA537900Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09600_09632 : List CellEndpoint := [
  ⟨3759109,4026798⟩,
  ⟨3759056,4026749⟩,
  ⟨3759003,4026700⟩,
  ⟨3758950,4026651⟩,
  ⟨3758897,4026602⟩,
  ⟨3758844,4026553⟩,
  ⟨3758792,4026504⟩,
  ⟨3758739,4026455⟩,
  ⟨3758686,4026406⟩,
  ⟨3758633,4026357⟩,
  ⟨3758580,4026308⟩,
  ⟨3758527,4026259⟩,
  ⟨3758475,4026210⟩,
  ⟨3758422,4026161⟩,
  ⟨3758369,4026112⟩,
  ⟨3758316,4026063⟩,
  ⟨3758264,4026014⟩,
  ⟨3758211,4025965⟩,
  ⟨3758158,4025917⟩,
  ⟨3758105,4025868⟩,
  ⟨3758052,4025819⟩,
  ⟨3758000,4025770⟩,
  ⟨3757947,4025721⟩,
  ⟨3757894,4025672⟩,
  ⟨3757841,4025623⟩,
  ⟨3757789,4025574⟩,
  ⟨3757736,4025525⟩,
  ⟨3757683,4025476⟩,
  ⟨3757631,4025427⟩,
  ⟨3757578,4025379⟩,
  ⟨3757525,4025330⟩,
  ⟨3757472,4025281⟩
]

theorem screenA537900Block09600_09632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09600 screenA537900Boundary09632 screenA537900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9600 screenA537900Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09632_09664 : List CellEndpoint := [
  ⟨3757420,4025232⟩,
  ⟨3757367,4025183⟩,
  ⟨3757314,4025134⟩,
  ⟨3757262,4025085⟩,
  ⟨3757209,4025037⟩,
  ⟨3757156,4024988⟩,
  ⟨3757104,4024939⟩,
  ⟨3757051,4024890⟩,
  ⟨3756998,4024841⟩,
  ⟨3756946,4024792⟩,
  ⟨3756893,4024744⟩,
  ⟨3756840,4024695⟩,
  ⟨3756788,4024646⟩,
  ⟨3756735,4024597⟩,
  ⟨3756682,4024548⟩,
  ⟨3756630,4024500⟩,
  ⟨3756577,4024451⟩,
  ⟨3756525,4024402⟩,
  ⟨3756472,4024353⟩,
  ⟨3756419,4024304⟩,
  ⟨3756367,4024256⟩,
  ⟨3756314,4024207⟩,
  ⟨3756261,4024158⟩,
  ⟨3756209,4024109⟩,
  ⟨3756156,4024061⟩,
  ⟨3756104,4024012⟩,
  ⟨3756051,4023963⟩,
  ⟨3755999,4023914⟩,
  ⟨3755946,4023866⟩,
  ⟨3755893,4023817⟩,
  ⟨3755841,4023768⟩,
  ⟨3755788,4023720⟩
]

theorem screenA537900Block09632_09664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09632 screenA537900Boundary09664 screenA537900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9632 screenA537900Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09664_09696 : List CellEndpoint := [
  ⟨3755736,4023671⟩,
  ⟨3755683,4023622⟩,
  ⟨3755631,4023573⟩,
  ⟨3755578,4023525⟩,
  ⟨3755526,4023476⟩,
  ⟨3755473,4023427⟩,
  ⟨3755421,4023379⟩,
  ⟨3755368,4023330⟩,
  ⟨3755315,4023281⟩,
  ⟨3755263,4023233⟩,
  ⟨3755210,4023184⟩,
  ⟨3755158,4023135⟩,
  ⟨3755105,4023087⟩,
  ⟨3755053,4023038⟩,
  ⟨3755000,4022989⟩,
  ⟨3754948,4022941⟩,
  ⟨3754895,4022892⟩,
  ⟨3754843,4022843⟩,
  ⟨3754791,4022795⟩,
  ⟨3754738,4022746⟩,
  ⟨3754686,4022697⟩,
  ⟨3754633,4022649⟩,
  ⟨3754581,4022600⟩,
  ⟨3754528,4022552⟩,
  ⟨3754476,4022503⟩,
  ⟨3754423,4022454⟩,
  ⟨3754371,4022406⟩,
  ⟨3754318,4022357⟩,
  ⟨3754266,4022309⟩,
  ⟨3754213,4022260⟩,
  ⟨3754161,4022211⟩,
  ⟨3754109,4022163⟩
]

theorem screenA537900Block09664_09696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09664 screenA537900Boundary09696 screenA537900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9664 screenA537900Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09696_09728 : List CellEndpoint := [
  ⟨3754056,4022114⟩,
  ⟨3754004,4022066⟩,
  ⟨3753951,4022017⟩,
  ⟨3753899,4021968⟩,
  ⟨3753846,4021920⟩,
  ⟨3753794,4021871⟩,
  ⟨3753742,4021823⟩,
  ⟨3753689,4021774⟩,
  ⟨3753637,4021726⟩,
  ⟨3753585,4021677⟩,
  ⟨3753532,4021629⟩,
  ⟨3753480,4021580⟩,
  ⟨3753427,4021532⟩,
  ⟨3753375,4021483⟩,
  ⟨3753323,4021435⟩,
  ⟨3753270,4021386⟩,
  ⟨3753218,4021338⟩,
  ⟨3753166,4021289⟩,
  ⟨3753113,4021241⟩,
  ⟨3753061,4021192⟩,
  ⟨3753009,4021144⟩,
  ⟨3752956,4021095⟩,
  ⟨3752904,4021047⟩,
  ⟨3752852,4020998⟩,
  ⟨3752799,4020950⟩,
  ⟨3752747,4020901⟩,
  ⟨3752695,4020853⟩,
  ⟨3752642,4020804⟩,
  ⟨3752590,4020756⟩,
  ⟨3752538,4020707⟩,
  ⟨3752485,4020659⟩,
  ⟨3752433,4020611⟩
]

theorem screenA537900Block09696_09728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09696 screenA537900Boundary09728 screenA537900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9696 screenA537900Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09216_09280 : List CellEndpoint := screenA537900Rows09216_09248++screenA537900Rows09248_09280
theorem screenA537900Block09216_09280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary09280 screenA537900Rows09216_09280 :=
  screenA537900Block09216_09248.append screenA537900Block09248_09280

def screenA537900Rows09280_09344 : List CellEndpoint := screenA537900Rows09280_09312++screenA537900Rows09312_09344
theorem screenA537900Block09280_09344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09280 screenA537900Boundary09344 screenA537900Rows09280_09344 :=
  screenA537900Block09280_09312.append screenA537900Block09312_09344

def screenA537900Rows09216_09344 : List CellEndpoint := screenA537900Rows09216_09280++screenA537900Rows09280_09344
theorem screenA537900Block09216_09344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary09344 screenA537900Rows09216_09344 :=
  screenA537900Block09216_09280.append screenA537900Block09280_09344

def screenA537900Rows09344_09408 : List CellEndpoint := screenA537900Rows09344_09376++screenA537900Rows09376_09408
theorem screenA537900Block09344_09408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09344 screenA537900Boundary09408 screenA537900Rows09344_09408 :=
  screenA537900Block09344_09376.append screenA537900Block09376_09408

def screenA537900Rows09408_09472 : List CellEndpoint := screenA537900Rows09408_09440++screenA537900Rows09440_09472
theorem screenA537900Block09408_09472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09408 screenA537900Boundary09472 screenA537900Rows09408_09472 :=
  screenA537900Block09408_09440.append screenA537900Block09440_09472

def screenA537900Rows09344_09472 : List CellEndpoint := screenA537900Rows09344_09408++screenA537900Rows09408_09472
theorem screenA537900Block09344_09472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09344 screenA537900Boundary09472 screenA537900Rows09344_09472 :=
  screenA537900Block09344_09408.append screenA537900Block09408_09472

def screenA537900Rows09216_09472 : List CellEndpoint := screenA537900Rows09216_09344++screenA537900Rows09344_09472
theorem screenA537900Block09216_09472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary09472 screenA537900Rows09216_09472 :=
  screenA537900Block09216_09344.append screenA537900Block09344_09472

def screenA537900Rows09472_09536 : List CellEndpoint := screenA537900Rows09472_09504++screenA537900Rows09504_09536
theorem screenA537900Block09472_09536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09472 screenA537900Boundary09536 screenA537900Rows09472_09536 :=
  screenA537900Block09472_09504.append screenA537900Block09504_09536

def screenA537900Rows09536_09600 : List CellEndpoint := screenA537900Rows09536_09568++screenA537900Rows09568_09600
theorem screenA537900Block09536_09600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09536 screenA537900Boundary09600 screenA537900Rows09536_09600 :=
  screenA537900Block09536_09568.append screenA537900Block09568_09600

def screenA537900Rows09472_09600 : List CellEndpoint := screenA537900Rows09472_09536++screenA537900Rows09536_09600
theorem screenA537900Block09472_09600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09472 screenA537900Boundary09600 screenA537900Rows09472_09600 :=
  screenA537900Block09472_09536.append screenA537900Block09536_09600

def screenA537900Rows09600_09664 : List CellEndpoint := screenA537900Rows09600_09632++screenA537900Rows09632_09664
theorem screenA537900Block09600_09664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09600 screenA537900Boundary09664 screenA537900Rows09600_09664 :=
  screenA537900Block09600_09632.append screenA537900Block09632_09664

def screenA537900Rows09664_09728 : List CellEndpoint := screenA537900Rows09664_09696++screenA537900Rows09696_09728
theorem screenA537900Block09664_09728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09664 screenA537900Boundary09728 screenA537900Rows09664_09728 :=
  screenA537900Block09664_09696.append screenA537900Block09696_09728

def screenA537900Rows09600_09728 : List CellEndpoint := screenA537900Rows09600_09664++screenA537900Rows09664_09728
theorem screenA537900Block09600_09728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09600 screenA537900Boundary09728 screenA537900Rows09600_09728 :=
  screenA537900Block09600_09664.append screenA537900Block09664_09728

def screenA537900Rows09472_09728 : List CellEndpoint := screenA537900Rows09472_09600++screenA537900Rows09600_09728
theorem screenA537900Block09472_09728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09472 screenA537900Boundary09728 screenA537900Rows09472_09728 :=
  screenA537900Block09472_09600.append screenA537900Block09600_09728

def screenA537900Rows09216_09728 : List CellEndpoint := screenA537900Rows09216_09472++screenA537900Rows09472_09728
theorem screenA537900Block09216_09728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary09728 screenA537900Rows09216_09728 :=
  screenA537900Block09216_09472.append screenA537900Block09472_09728

end V8.RealModel.ScreenGrid
