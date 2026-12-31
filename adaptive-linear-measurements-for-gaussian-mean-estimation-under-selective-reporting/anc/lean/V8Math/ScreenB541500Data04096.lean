import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows04096_04128 : List CellEndpoint := [
  ⟨4168317,4412394⟩,
  ⟨4168206,4412289⟩,
  ⟨4168094,4412183⟩,
  ⟨4167983,4412077⟩,
  ⟨4167872,4411972⟩,
  ⟨4167761,4411866⟩,
  ⟨4167649,4411761⟩,
  ⟨4167538,4411655⟩,
  ⟨4167427,4411550⟩,
  ⟨4167316,4411444⟩,
  ⟨4167205,4411339⟩,
  ⟨4167094,4411233⟩,
  ⟨4166983,4411128⟩,
  ⟨4166872,4411022⟩,
  ⟨4166761,4410917⟩,
  ⟨4166650,4410812⟩,
  ⟨4166539,4410706⟩,
  ⟨4166428,4410601⟩,
  ⟨4166317,4410496⟩,
  ⟨4166207,4410390⟩,
  ⟨4166096,4410285⟩,
  ⟨4165985,4410180⟩,
  ⟨4165874,4410075⟩,
  ⟨4165764,4409970⟩,
  ⟨4165653,4409865⟩,
  ⟨4165542,4409759⟩,
  ⟨4165431,4409654⟩,
  ⟨4165321,4409549⟩,
  ⟨4165210,4409444⟩,
  ⟨4165100,4409339⟩,
  ⟨4164989,4409234⟩,
  ⟨4164878,4409129⟩
]

theorem screenB541500Block04096_04128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary04128 screenB541500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4096 screenB541500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04128_04160 : List CellEndpoint := [
  ⟨4164768,4409024⟩,
  ⟨4164657,4408919⟩,
  ⟨4164547,4408814⟩,
  ⟨4164436,4408710⟩,
  ⟨4164326,4408605⟩,
  ⟨4164216,4408500⟩,
  ⟨4164105,4408395⟩,
  ⟨4163995,4408290⟩,
  ⟨4163885,4408186⟩,
  ⟨4163774,4408081⟩,
  ⟨4163664,4407976⟩,
  ⟨4163554,4407871⟩,
  ⟨4163443,4407767⟩,
  ⟨4163333,4407662⟩,
  ⟨4163223,4407557⟩,
  ⟨4163113,4407453⟩,
  ⟨4163003,4407348⟩,
  ⟨4162893,4407244⟩,
  ⟨4162782,4407139⟩,
  ⟨4162672,4407035⟩,
  ⟨4162562,4406930⟩,
  ⟨4162452,4406826⟩,
  ⟨4162342,4406721⟩,
  ⟨4162232,4406617⟩,
  ⟨4162122,4406512⟩,
  ⟨4162012,4406408⟩,
  ⟨4161903,4406304⟩,
  ⟨4161793,4406199⟩,
  ⟨4161683,4406095⟩,
  ⟨4161573,4405991⟩,
  ⟨4161463,4405887⟩,
  ⟨4161353,4405782⟩
]

theorem screenB541500Block04128_04160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04128 screenB541500Boundary04160 screenB541500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4128 screenB541500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04160_04192 : List CellEndpoint := [
  ⟨4161244,4405678⟩,
  ⟨4161134,4405574⟩,
  ⟨4161024,4405470⟩,
  ⟨4160914,4405366⟩,
  ⟨4160805,4405261⟩,
  ⟨4160695,4405157⟩,
  ⟨4160586,4405053⟩,
  ⟨4160476,4404949⟩,
  ⟨4160366,4404845⟩,
  ⟨4160257,4404741⟩,
  ⟨4160147,4404637⟩,
  ⟨4160038,4404533⟩,
  ⟨4159928,4404429⟩,
  ⟨4159819,4404325⟩,
  ⟨4159709,4404221⟩,
  ⟨4159600,4404118⟩,
  ⟨4159491,4404014⟩,
  ⟨4159381,4403910⟩,
  ⟨4159272,4403806⟩,
  ⟨4159163,4403702⟩,
  ⟨4159053,4403599⟩,
  ⟨4158944,4403495⟩,
  ⟨4158835,4403391⟩,
  ⟨4158726,4403287⟩,
  ⟨4158616,4403184⟩,
  ⟨4158507,4403080⟩,
  ⟨4158398,4402976⟩,
  ⟨4158289,4402873⟩,
  ⟨4158180,4402769⟩,
  ⟨4158071,4402666⟩,
  ⟨4157962,4402562⟩,
  ⟨4157853,4402459⟩
]

theorem screenB541500Block04160_04192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04160 screenB541500Boundary04192 screenB541500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4160 screenB541500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04192_04224 : List CellEndpoint := [
  ⟨4157744,4402355⟩,
  ⟨4157635,4402252⟩,
  ⟨4157526,4402148⟩,
  ⟨4157417,4402045⟩,
  ⟨4157308,4401941⟩,
  ⟨4157199,4401838⟩,
  ⟨4157090,4401735⟩,
  ⟨4156981,4401631⟩,
  ⟨4156872,4401528⟩,
  ⟨4156764,4401425⟩,
  ⟨4156655,4401321⟩,
  ⟨4156546,4401218⟩,
  ⟨4156437,4401115⟩,
  ⟨4156329,4401012⟩,
  ⟨4156220,4400909⟩,
  ⟨4156111,4400805⟩,
  ⟨4156003,4400702⟩,
  ⟨4155894,4400599⟩,
  ⟨4155785,4400496⟩,
  ⟨4155677,4400393⟩,
  ⟨4155568,4400290⟩,
  ⟨4155460,4400187⟩,
  ⟨4155351,4400084⟩,
  ⟨4155243,4399981⟩,
  ⟨4155134,4399878⟩,
  ⟨4155026,4399775⟩,
  ⟨4154918,4399672⟩,
  ⟨4154809,4399569⟩,
  ⟨4154701,4399466⟩,
  ⟨4154593,4399364⟩,
  ⟨4154484,4399261⟩,
  ⟨4154376,4399158⟩
]

theorem screenB541500Block04192_04224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04192 screenB541500Boundary04224 screenB541500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4192 screenB541500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04224_04256 : List CellEndpoint := [
  ⟨4154268,4399055⟩,
  ⟨4154159,4398952⟩,
  ⟨4154051,4398850⟩,
  ⟨4153943,4398747⟩,
  ⟨4153835,4398644⟩,
  ⟨4153727,4398542⟩,
  ⟨4153619,4398439⟩,
  ⟨4153510,4398336⟩,
  ⟨4153402,4398234⟩,
  ⟨4153294,4398131⟩,
  ⟨4153186,4398029⟩,
  ⟨4153078,4397926⟩,
  ⟨4152970,4397824⟩,
  ⟨4152862,4397721⟩,
  ⟨4152754,4397619⟩,
  ⟨4152646,4397516⟩,
  ⟨4152539,4397414⟩,
  ⟨4152431,4397311⟩,
  ⟨4152323,4397209⟩,
  ⟨4152215,4397107⟩,
  ⟨4152107,4397004⟩,
  ⟨4151999,4396902⟩,
  ⟨4151892,4396800⟩,
  ⟨4151784,4396697⟩,
  ⟨4151676,4396595⟩,
  ⟨4151568,4396493⟩,
  ⟨4151461,4396391⟩,
  ⟨4151353,4396289⟩,
  ⟨4151246,4396186⟩,
  ⟨4151138,4396084⟩,
  ⟨4151030,4395982⟩,
  ⟨4150923,4395880⟩
]

theorem screenB541500Block04224_04256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04224 screenB541500Boundary04256 screenB541500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4224 screenB541500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04256_04288 : List CellEndpoint := [
  ⟨4150815,4395778⟩,
  ⟨4150708,4395676⟩,
  ⟨4150600,4395574⟩,
  ⟨4150493,4395472⟩,
  ⟨4150385,4395370⟩,
  ⟨4150278,4395268⟩,
  ⟨4150171,4395166⟩,
  ⟨4150063,4395064⟩,
  ⟨4149956,4394962⟩,
  ⟨4149848,4394860⟩,
  ⟨4149741,4394758⟩,
  ⟨4149634,4394657⟩,
  ⟨4149527,4394555⟩,
  ⟨4149419,4394453⟩,
  ⟨4149312,4394351⟩,
  ⟨4149205,4394249⟩,
  ⟨4149098,4394148⟩,
  ⟨4148991,4394046⟩,
  ⟨4148884,4393944⟩,
  ⟨4148776,4393843⟩,
  ⟨4148669,4393741⟩,
  ⟨4148562,4393639⟩,
  ⟨4148455,4393538⟩,
  ⟨4148348,4393436⟩,
  ⟨4148241,4393335⟩,
  ⟨4148134,4393233⟩,
  ⟨4148027,4393132⟩,
  ⟨4147920,4393030⟩,
  ⟨4147814,4392929⟩,
  ⟨4147707,4392827⟩,
  ⟨4147600,4392726⟩,
  ⟨4147493,4392624⟩
]

theorem screenB541500Block04256_04288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04256 screenB541500Boundary04288 screenB541500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4256 screenB541500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04288_04320 : List CellEndpoint := [
  ⟨4147386,4392523⟩,
  ⟨4147279,4392422⟩,
  ⟨4147173,4392320⟩,
  ⟨4147066,4392219⟩,
  ⟨4146959,4392118⟩,
  ⟨4146852,4392016⟩,
  ⟨4146746,4391915⟩,
  ⟨4146639,4391814⟩,
  ⟨4146532,4391713⟩,
  ⟨4146426,4391612⟩,
  ⟨4146319,4391510⟩,
  ⟨4146213,4391409⟩,
  ⟨4146106,4391308⟩,
  ⟨4146000,4391207⟩,
  ⟨4145893,4391106⟩,
  ⟨4145787,4391005⟩,
  ⟨4145680,4390904⟩,
  ⟨4145574,4390803⟩,
  ⟨4145467,4390702⟩,
  ⟨4145361,4390601⟩,
  ⟨4145255,4390500⟩,
  ⟨4145148,4390399⟩,
  ⟨4145042,4390298⟩,
  ⟨4144936,4390197⟩,
  ⟨4144829,4390096⟩,
  ⟨4144723,4389995⟩,
  ⟨4144617,4389895⟩,
  ⟨4144511,4389794⟩,
  ⟨4144404,4389693⟩,
  ⟨4144298,4389592⟩,
  ⟨4144192,4389491⟩,
  ⟨4144086,4389391⟩
]

theorem screenB541500Block04288_04320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04288 screenB541500Boundary04320 screenB541500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4288 screenB541500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04320_04352 : List CellEndpoint := [
  ⟨4143980,4389290⟩,
  ⟨4143874,4389189⟩,
  ⟨4143768,4389089⟩,
  ⟨4143662,4388988⟩,
  ⟨4143556,4388887⟩,
  ⟨4143450,4388787⟩,
  ⟨4143344,4388686⟩,
  ⟨4143238,4388586⟩,
  ⟨4143132,4388485⟩,
  ⟨4143026,4388385⟩,
  ⟨4142920,4388284⟩,
  ⟨4142814,4388184⟩,
  ⟨4142708,4388083⟩,
  ⟨4142603,4387983⟩,
  ⟨4142497,4387883⟩,
  ⟨4142391,4387782⟩,
  ⟨4142285,4387682⟩,
  ⟨4142180,4387581⟩,
  ⟨4142074,4387481⟩,
  ⟨4141968,4387381⟩,
  ⟨4141863,4387281⟩,
  ⟨4141757,4387180⟩,
  ⟨4141651,4387080⟩,
  ⟨4141546,4386980⟩,
  ⟨4141440,4386880⟩,
  ⟨4141335,4386779⟩,
  ⟨4141229,4386679⟩,
  ⟨4141124,4386579⟩,
  ⟨4141018,4386479⟩,
  ⟨4140913,4386379⟩,
  ⟨4140807,4386279⟩,
  ⟨4140702,4386179⟩
]

theorem screenB541500Block04320_04352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04320 screenB541500Boundary04352 screenB541500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4320 screenB541500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04352_04384 : List CellEndpoint := [
  ⟨4140596,4386079⟩,
  ⟨4140491,4385979⟩,
  ⟨4140386,4385879⟩,
  ⟨4140280,4385779⟩,
  ⟨4140175,4385679⟩,
  ⟨4140070,4385579⟩,
  ⟨4139964,4385479⟩,
  ⟨4139859,4385379⟩,
  ⟨4139754,4385279⟩,
  ⟨4139649,4385180⟩,
  ⟨4139544,4385080⟩,
  ⟨4139438,4384980⟩,
  ⟨4139333,4384880⟩,
  ⟨4139228,4384780⟩,
  ⟨4139123,4384681⟩,
  ⟨4139018,4384581⟩,
  ⟨4138913,4384481⟩,
  ⟨4138808,4384382⟩,
  ⟨4138703,4384282⟩,
  ⟨4138598,4384182⟩,
  ⟨4138493,4384083⟩,
  ⟨4138388,4383983⟩,
  ⟨4138283,4383884⟩,
  ⟨4138178,4383784⟩,
  ⟨4138073,4383684⟩,
  ⟨4137968,4383585⟩,
  ⟨4137864,4383486⟩,
  ⟨4137759,4383386⟩,
  ⟨4137654,4383287⟩,
  ⟨4137549,4383187⟩,
  ⟨4137445,4383088⟩,
  ⟨4137340,4382988⟩
]

theorem screenB541500Block04352_04384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04352 screenB541500Boundary04384 screenB541500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4352 screenB541500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04384_04416 : List CellEndpoint := [
  ⟨4137235,4382889⟩,
  ⟨4137130,4382790⟩,
  ⟨4137026,4382690⟩,
  ⟨4136921,4382591⟩,
  ⟨4136816,4382492⟩,
  ⟨4136712,4382393⟩,
  ⟨4136607,4382293⟩,
  ⟨4136503,4382194⟩,
  ⟨4136398,4382095⟩,
  ⟨4136294,4381996⟩,
  ⟨4136189,4381897⟩,
  ⟨4136085,4381797⟩,
  ⟨4135980,4381698⟩,
  ⟨4135876,4381599⟩,
  ⟨4135771,4381500⟩,
  ⟨4135667,4381401⟩,
  ⟨4135563,4381302⟩,
  ⟨4135458,4381203⟩,
  ⟨4135354,4381104⟩,
  ⟨4135250,4381005⟩,
  ⟨4135145,4380906⟩,
  ⟨4135041,4380807⟩,
  ⟨4134937,4380708⟩,
  ⟨4134833,4380609⟩,
  ⟨4134729,4380511⟩,
  ⟨4134624,4380412⟩,
  ⟨4134520,4380313⟩,
  ⟨4134416,4380214⟩,
  ⟨4134312,4380115⟩,
  ⟨4134208,4380016⟩,
  ⟨4134104,4379918⟩,
  ⟨4134000,4379819⟩
]

theorem screenB541500Block04384_04416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04384 screenB541500Boundary04416 screenB541500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4384 screenB541500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04416_04448 : List CellEndpoint := [
  ⟨4133896,4379720⟩,
  ⟨4133792,4379622⟩,
  ⟨4133688,4379523⟩,
  ⟨4133584,4379424⟩,
  ⟨4133480,4379326⟩,
  ⟨4133376,4379227⟩,
  ⟨4133272,4379128⟩,
  ⟨4133168,4379030⟩,
  ⟨4133064,4378931⟩,
  ⟨4132961,4378833⟩,
  ⟨4132857,4378734⟩,
  ⟨4132753,4378636⟩,
  ⟨4132649,4378537⟩,
  ⟨4132545,4378439⟩,
  ⟨4132442,4378341⟩,
  ⟨4132338,4378242⟩,
  ⟨4132234,4378144⟩,
  ⟨4132131,4378045⟩,
  ⟨4132027,4377947⟩,
  ⟨4131923,4377849⟩,
  ⟨4131820,4377750⟩,
  ⟨4131716,4377652⟩,
  ⟨4131613,4377554⟩,
  ⟨4131509,4377456⟩,
  ⟨4131406,4377357⟩,
  ⟨4131302,4377259⟩,
  ⟨4131199,4377161⟩,
  ⟨4131095,4377063⟩,
  ⟨4130992,4376965⟩,
  ⟨4130888,4376867⟩,
  ⟨4130785,4376769⟩,
  ⟨4130681,4376670⟩
]

theorem screenB541500Block04416_04448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04416 screenB541500Boundary04448 screenB541500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4416 screenB541500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04448_04480 : List CellEndpoint := [
  ⟨4130578,4376572⟩,
  ⟨4130475,4376474⟩,
  ⟨4130372,4376376⟩,
  ⟨4130268,4376278⟩,
  ⟨4130165,4376180⟩,
  ⟨4130062,4376082⟩,
  ⟨4129958,4375984⟩,
  ⟨4129855,4375886⟩,
  ⟨4129752,4375789⟩,
  ⟨4129649,4375691⟩,
  ⟨4129546,4375593⟩,
  ⟨4129443,4375495⟩,
  ⟨4129340,4375397⟩,
  ⟨4129236,4375299⟩,
  ⟨4129133,4375202⟩,
  ⟨4129030,4375104⟩,
  ⟨4128927,4375006⟩,
  ⟨4128824,4374908⟩,
  ⟨4128721,4374811⟩,
  ⟨4128618,4374713⟩,
  ⟨4128515,4374615⟩,
  ⟨4128413,4374518⟩,
  ⟨4128310,4374420⟩,
  ⟨4128207,4374322⟩,
  ⟨4128104,4374225⟩,
  ⟨4128001,4374127⟩,
  ⟨4127898,4374030⟩,
  ⟨4127796,4373932⟩,
  ⟨4127693,4373835⟩,
  ⟨4127590,4373737⟩,
  ⟨4127487,4373640⟩,
  ⟨4127385,4373542⟩
]

theorem screenB541500Block04448_04480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04448 screenB541500Boundary04480 screenB541500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4448 screenB541500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04480_04512 : List CellEndpoint := [
  ⟨4127282,4373445⟩,
  ⟨4127179,4373348⟩,
  ⟨4127077,4373250⟩,
  ⟨4126974,4373153⟩,
  ⟨4126871,4373055⟩,
  ⟨4126769,4372958⟩,
  ⟨4126666,4372861⟩,
  ⟨4126564,4372764⟩,
  ⟨4126461,4372666⟩,
  ⟨4126359,4372569⟩,
  ⟨4126256,4372472⟩,
  ⟨4126154,4372375⟩,
  ⟨4126051,4372277⟩,
  ⟨4125949,4372180⟩,
  ⟨4125846,4372083⟩,
  ⟨4125744,4371986⟩,
  ⟨4125642,4371889⟩,
  ⟨4125539,4371792⟩,
  ⟨4125437,4371695⟩,
  ⟨4125335,4371598⟩,
  ⟨4125232,4371501⟩,
  ⟨4125130,4371404⟩,
  ⟨4125028,4371307⟩,
  ⟨4124926,4371210⟩,
  ⟨4124824,4371113⟩,
  ⟨4124721,4371016⟩,
  ⟨4124619,4370919⟩,
  ⟨4124517,4370822⟩,
  ⟨4124415,4370725⟩,
  ⟨4124313,4370628⟩,
  ⟨4124211,4370531⟩,
  ⟨4124109,4370435⟩
]

theorem screenB541500Block04480_04512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04480 screenB541500Boundary04512 screenB541500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4480 screenB541500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04512_04544 : List CellEndpoint := [
  ⟨4124007,4370338⟩,
  ⟨4123905,4370241⟩,
  ⟨4123803,4370144⟩,
  ⟨4123701,4370047⟩,
  ⟨4123599,4369951⟩,
  ⟨4123497,4369854⟩,
  ⟨4123395,4369757⟩,
  ⟨4123293,4369661⟩,
  ⟨4123191,4369564⟩,
  ⟨4123089,4369467⟩,
  ⟨4122987,4369371⟩,
  ⟨4122886,4369274⟩,
  ⟨4122784,4369178⟩,
  ⟨4122682,4369081⟩,
  ⟨4122580,4368985⟩,
  ⟨4122479,4368888⟩,
  ⟨4122377,4368792⟩,
  ⟨4122275,4368695⟩,
  ⟨4122174,4368599⟩,
  ⟨4122072,4368502⟩,
  ⟨4121970,4368406⟩,
  ⟨4121869,4368310⟩,
  ⟨4121767,4368213⟩,
  ⟨4121666,4368117⟩,
  ⟨4121564,4368020⟩,
  ⟨4121462,4367924⟩,
  ⟨4121361,4367828⟩,
  ⟨4121259,4367732⟩,
  ⟨4121158,4367635⟩,
  ⟨4121057,4367539⟩,
  ⟨4120955,4367443⟩,
  ⟨4120854,4367347⟩
]

theorem screenB541500Block04512_04544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04512 screenB541500Boundary04544 screenB541500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4512 screenB541500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04544_04576 : List CellEndpoint := [
  ⟨4120752,4367251⟩,
  ⟨4120651,4367154⟩,
  ⟨4120550,4367058⟩,
  ⟨4120448,4366962⟩,
  ⟨4120347,4366866⟩,
  ⟨4120246,4366770⟩,
  ⟨4120144,4366674⟩,
  ⟨4120043,4366578⟩,
  ⟨4119942,4366482⟩,
  ⟨4119841,4366386⟩,
  ⟨4119740,4366290⟩,
  ⟨4119638,4366194⟩,
  ⟨4119537,4366098⟩,
  ⟨4119436,4366002⟩,
  ⟨4119335,4365906⟩,
  ⟨4119234,4365810⟩,
  ⟨4119133,4365714⟩,
  ⟨4119032,4365618⟩,
  ⟨4118931,4365523⟩,
  ⟨4118830,4365427⟩,
  ⟨4118729,4365331⟩,
  ⟨4118628,4365235⟩,
  ⟨4118527,4365140⟩,
  ⟨4118426,4365044⟩,
  ⟨4118325,4364948⟩,
  ⟨4118224,4364852⟩,
  ⟨4118123,4364757⟩,
  ⟨4118022,4364661⟩,
  ⟨4117922,4364565⟩,
  ⟨4117821,4364470⟩,
  ⟨4117720,4364374⟩,
  ⟨4117619,4364279⟩
]

theorem screenB541500Block04544_04576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04544 screenB541500Boundary04576 screenB541500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4544 screenB541500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04576_04608 : List CellEndpoint := [
  ⟨4117518,4364183⟩,
  ⟨4117418,4364087⟩,
  ⟨4117317,4363992⟩,
  ⟨4117216,4363896⟩,
  ⟨4117116,4363801⟩,
  ⟨4117015,4363705⟩,
  ⟨4116914,4363610⟩,
  ⟨4116814,4363515⟩,
  ⟨4116713,4363419⟩,
  ⟨4116613,4363324⟩,
  ⟨4116512,4363228⟩,
  ⟨4116411,4363133⟩,
  ⟨4116311,4363038⟩,
  ⟨4116210,4362942⟩,
  ⟨4116110,4362847⟩,
  ⟨4116010,4362752⟩,
  ⟨4115909,4362657⟩,
  ⟨4115809,4362561⟩,
  ⟨4115708,4362466⟩,
  ⟨4115608,4362371⟩,
  ⟨4115508,4362276⟩,
  ⟨4115407,4362180⟩,
  ⟨4115307,4362085⟩,
  ⟨4115207,4361990⟩,
  ⟨4115106,4361895⟩,
  ⟨4115006,4361800⟩,
  ⟨4114906,4361705⟩,
  ⟨4114806,4361610⟩,
  ⟨4114705,4361515⟩,
  ⟨4114605,4361420⟩,
  ⟨4114505,4361325⟩,
  ⟨4114405,4361230⟩
]

theorem screenB541500Block04576_04608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04576 screenB541500Boundary04608 screenB541500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4576 screenB541500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04608_04640 : List CellEndpoint := [
  ⟨4114305,4361135⟩,
  ⟨4114205,4361040⟩,
  ⟨4114105,4360945⟩,
  ⟨4114005,4360850⟩,
  ⟨4113904,4360755⟩,
  ⟨4113804,4360660⟩,
  ⟨4113704,4360565⟩,
  ⟨4113604,4360471⟩,
  ⟨4113505,4360376⟩,
  ⟨4113405,4360281⟩,
  ⟨4113305,4360186⟩,
  ⟨4113205,4360092⟩,
  ⟨4113105,4359997⟩,
  ⟨4113005,4359902⟩,
  ⟨4112905,4359807⟩,
  ⟨4112805,4359713⟩,
  ⟨4112705,4359618⟩,
  ⟨4112606,4359523⟩,
  ⟨4112506,4359429⟩,
  ⟨4112406,4359334⟩,
  ⟨4112306,4359240⟩,
  ⟨4112207,4359145⟩,
  ⟨4112107,4359050⟩,
  ⟨4112007,4358956⟩,
  ⟨4111908,4358861⟩,
  ⟨4111808,4358767⟩,
  ⟨4111708,4358672⟩,
  ⟨4111609,4358578⟩,
  ⟨4111509,4358484⟩,
  ⟨4111410,4358389⟩,
  ⟨4111310,4358295⟩,
  ⟨4111211,4358200⟩
]

theorem screenB541500Block04608_04640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04608 screenB541500Boundary04640 screenB541500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4608 screenB541500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04640_04672 : List CellEndpoint := [
  ⟨4111111,4358106⟩,
  ⟨4111012,4358012⟩,
  ⟨4110912,4357917⟩,
  ⟨4110813,4357823⟩,
  ⟨4110713,4357729⟩,
  ⟨4110614,4357634⟩,
  ⟨4110515,4357540⟩,
  ⟨4110415,4357446⟩,
  ⟨4110316,4357352⟩,
  ⟨4110216,4357257⟩,
  ⟨4110117,4357163⟩,
  ⟨4110018,4357069⟩,
  ⟨4109919,4356975⟩,
  ⟨4109819,4356881⟩,
  ⟨4109720,4356787⟩,
  ⟨4109621,4356693⟩,
  ⟨4109522,4356599⟩,
  ⟨4109423,4356505⟩,
  ⟨4109323,4356410⟩,
  ⟨4109224,4356316⟩,
  ⟨4109125,4356222⟩,
  ⟨4109026,4356128⟩,
  ⟨4108927,4356035⟩,
  ⟨4108828,4355941⟩,
  ⟨4108729,4355847⟩,
  ⟨4108630,4355753⟩,
  ⟨4108531,4355659⟩,
  ⟨4108432,4355565⟩,
  ⟨4108333,4355471⟩,
  ⟨4108234,4355377⟩,
  ⟨4108135,4355283⟩,
  ⟨4108036,4355190⟩
]

theorem screenB541500Block04640_04672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04640 screenB541500Boundary04672 screenB541500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4640 screenB541500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04672_04704 : List CellEndpoint := [
  ⟨4107937,4355096⟩,
  ⟨4107838,4355002⟩,
  ⟨4107739,4354908⟩,
  ⟨4107641,4354815⟩,
  ⟨4107542,4354721⟩,
  ⟨4107443,4354627⟩,
  ⟨4107344,4354534⟩,
  ⟨4107245,4354440⟩,
  ⟨4107147,4354346⟩,
  ⟨4107048,4354253⟩,
  ⟨4106949,4354159⟩,
  ⟨4106851,4354066⟩,
  ⟨4106752,4353972⟩,
  ⟨4106653,4353878⟩,
  ⟨4106555,4353785⟩,
  ⟨4106456,4353691⟩,
  ⟨4106357,4353598⟩,
  ⟨4106259,4353504⟩,
  ⟨4106160,4353411⟩,
  ⟨4106062,4353318⟩,
  ⟨4105963,4353224⟩,
  ⟨4105865,4353131⟩,
  ⟨4105766,4353037⟩,
  ⟨4105668,4352944⟩,
  ⟨4105569,4352851⟩,
  ⟨4105471,4352757⟩,
  ⟨4105373,4352664⟩,
  ⟨4105274,4352571⟩,
  ⟨4105176,4352477⟩,
  ⟨4105078,4352384⟩,
  ⟨4104979,4352291⟩,
  ⟨4104881,4352198⟩
]

theorem screenB541500Block04672_04704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04672 screenB541500Boundary04704 screenB541500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4672 screenB541500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04704_04736 : List CellEndpoint := [
  ⟨4104783,4352104⟩,
  ⟨4104684,4352011⟩,
  ⟨4104586,4351918⟩,
  ⟨4104488,4351825⟩,
  ⟨4104390,4351732⟩,
  ⟨4104291,4351639⟩,
  ⟨4104193,4351546⟩,
  ⟨4104095,4351453⟩,
  ⟨4103997,4351360⟩,
  ⟨4103899,4351267⟩,
  ⟨4103801,4351173⟩,
  ⟨4103703,4351080⟩,
  ⟨4103605,4350987⟩,
  ⟨4103507,4350895⟩,
  ⟨4103409,4350802⟩,
  ⟨4103311,4350709⟩,
  ⟨4103213,4350616⟩,
  ⟨4103115,4350523⟩,
  ⟨4103017,4350430⟩,
  ⟨4102919,4350337⟩,
  ⟨4102821,4350244⟩,
  ⟨4102723,4350151⟩,
  ⟨4102625,4350059⟩,
  ⟨4102527,4349966⟩,
  ⟨4102429,4349873⟩,
  ⟨4102332,4349780⟩,
  ⟨4102234,4349688⟩,
  ⟨4102136,4349595⟩,
  ⟨4102038,4349502⟩,
  ⟨4101940,4349409⟩,
  ⟨4101843,4349317⟩,
  ⟨4101745,4349224⟩
]

theorem screenB541500Block04704_04736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04704 screenB541500Boundary04736 screenB541500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4704 screenB541500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04736_04768 : List CellEndpoint := [
  ⟨4101647,4349132⟩,
  ⟨4101550,4349039⟩,
  ⟨4101452,4348946⟩,
  ⟨4101354,4348854⟩,
  ⟨4101257,4348761⟩,
  ⟨4101159,4348669⟩,
  ⟨4101062,4348576⟩,
  ⟨4100964,4348484⟩,
  ⟨4100866,4348391⟩,
  ⟨4100769,4348299⟩,
  ⟨4100671,4348206⟩,
  ⟨4100574,4348114⟩,
  ⟨4100476,4348021⟩,
  ⟨4100379,4347929⟩,
  ⟨4100282,4347837⟩,
  ⟨4100184,4347744⟩,
  ⟨4100087,4347652⟩,
  ⟨4099989,4347560⟩,
  ⟨4099892,4347467⟩,
  ⟨4099795,4347375⟩,
  ⟨4099697,4347283⟩,
  ⟨4099600,4347190⟩,
  ⟨4099503,4347098⟩,
  ⟨4099405,4347006⟩,
  ⟨4099308,4346914⟩,
  ⟨4099211,4346822⟩,
  ⟨4099114,4346729⟩,
  ⟨4099017,4346637⟩,
  ⟨4098919,4346545⟩,
  ⟨4098822,4346453⟩,
  ⟨4098725,4346361⟩,
  ⟨4098628,4346269⟩
]

theorem screenB541500Block04736_04768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04736 screenB541500Boundary04768 screenB541500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4736 screenB541500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04768_04800 : List CellEndpoint := [
  ⟨4098531,4346177⟩,
  ⟨4098434,4346085⟩,
  ⟨4098337,4345993⟩,
  ⟨4098240,4345901⟩,
  ⟨4098143,4345809⟩,
  ⟨4098046,4345717⟩,
  ⟨4097949,4345625⟩,
  ⟨4097852,4345533⟩,
  ⟨4097755,4345441⟩,
  ⟨4097658,4345349⟩,
  ⟨4097561,4345257⟩,
  ⟨4097464,4345165⟩,
  ⟨4097367,4345073⟩,
  ⟨4097270,4344982⟩,
  ⟨4097173,4344890⟩,
  ⟨4097077,4344798⟩,
  ⟨4096980,4344706⟩,
  ⟨4096883,4344614⟩,
  ⟨4096786,4344523⟩,
  ⟨4096689,4344431⟩,
  ⟨4096593,4344339⟩,
  ⟨4096496,4344247⟩,
  ⟨4096399,4344156⟩,
  ⟨4096303,4344064⟩,
  ⟨4096206,4343972⟩,
  ⟨4096109,4343881⟩,
  ⟨4096013,4343789⟩,
  ⟨4095916,4343698⟩,
  ⟨4095819,4343606⟩,
  ⟨4095723,4343514⟩,
  ⟨4095626,4343423⟩,
  ⟨4095530,4343331⟩
]

theorem screenB541500Block04768_04800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04768 screenB541500Boundary04800 screenB541500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4768 screenB541500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04800_04832 : List CellEndpoint := [
  ⟨4095433,4343240⟩,
  ⟨4095337,4343148⟩,
  ⟨4095240,4343057⟩,
  ⟨4095144,4342965⟩,
  ⟨4095047,4342874⟩,
  ⟨4094951,4342783⟩,
  ⟨4094854,4342691⟩,
  ⟨4094758,4342600⟩,
  ⟨4094662,4342508⟩,
  ⟨4094565,4342417⟩,
  ⟨4094469,4342326⟩,
  ⟨4094373,4342234⟩,
  ⟨4094276,4342143⟩,
  ⟨4094180,4342052⟩,
  ⟨4094084,4341961⟩,
  ⟨4093988,4341869⟩,
  ⟨4093891,4341778⟩,
  ⟨4093795,4341687⟩,
  ⟨4093699,4341596⟩,
  ⟨4093603,4341505⟩,
  ⟨4093507,4341413⟩,
  ⟨4093410,4341322⟩,
  ⟨4093314,4341231⟩,
  ⟨4093218,4341140⟩,
  ⟨4093122,4341049⟩,
  ⟨4093026,4340958⟩,
  ⟨4092930,4340867⟩,
  ⟨4092834,4340776⟩,
  ⟨4092738,4340685⟩,
  ⟨4092642,4340594⟩,
  ⟨4092546,4340503⟩,
  ⟨4092450,4340412⟩
]

theorem screenB541500Block04800_04832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04800 screenB541500Boundary04832 screenB541500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4800 screenB541500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04832_04864 : List CellEndpoint := [
  ⟨4092354,4340321⟩,
  ⟨4092258,4340230⟩,
  ⟨4092162,4340139⟩,
  ⟨4092066,4340048⟩,
  ⟨4091970,4339957⟩,
  ⟨4091874,4339866⟩,
  ⟨4091779,4339775⟩,
  ⟨4091683,4339685⟩,
  ⟨4091587,4339594⟩,
  ⟨4091491,4339503⟩,
  ⟨4091395,4339412⟩,
  ⟨4091300,4339321⟩,
  ⟨4091204,4339231⟩,
  ⟨4091108,4339140⟩,
  ⟨4091013,4339049⟩,
  ⟨4090917,4338958⟩,
  ⟨4090821,4338868⟩,
  ⟨4090726,4338777⟩,
  ⟨4090630,4338686⟩,
  ⟨4090534,4338596⟩,
  ⟨4090439,4338505⟩,
  ⟨4090343,4338415⟩,
  ⟨4090248,4338324⟩,
  ⟨4090152,4338233⟩,
  ⟨4090056,4338143⟩,
  ⟨4089961,4338052⟩,
  ⟨4089865,4337962⟩,
  ⟨4089770,4337871⟩,
  ⟨4089675,4337781⟩,
  ⟨4089579,4337690⟩,
  ⟨4089484,4337600⟩,
  ⟨4089388,4337510⟩
]

theorem screenB541500Block04832_04864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04832 screenB541500Boundary04864 screenB541500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4832 screenB541500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04864_04896 : List CellEndpoint := [
  ⟨4089293,4337419⟩,
  ⟨4089198,4337329⟩,
  ⟨4089102,4337238⟩,
  ⟨4089007,4337148⟩,
  ⟨4088912,4337058⟩,
  ⟨4088816,4336967⟩,
  ⟨4088721,4336877⟩,
  ⟨4088626,4336787⟩,
  ⟨4088530,4336696⟩,
  ⟨4088435,4336606⟩,
  ⟨4088340,4336516⟩,
  ⟨4088245,4336426⟩,
  ⟨4088150,4336335⟩,
  ⟨4088055,4336245⟩,
  ⟨4087959,4336155⟩,
  ⟨4087864,4336065⟩,
  ⟨4087769,4335975⟩,
  ⟨4087674,4335885⟩,
  ⟨4087579,4335795⟩,
  ⟨4087484,4335704⟩,
  ⟨4087389,4335614⟩,
  ⟨4087294,4335524⟩,
  ⟨4087199,4335434⟩,
  ⟨4087104,4335344⟩,
  ⟨4087009,4335254⟩,
  ⟨4086914,4335164⟩,
  ⟨4086819,4335074⟩,
  ⟨4086724,4334984⟩,
  ⟨4086629,4334894⟩,
  ⟨4086534,4334804⟩,
  ⟨4086440,4334715⟩,
  ⟨4086345,4334625⟩
]

theorem screenB541500Block04864_04896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04864 screenB541500Boundary04896 screenB541500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4864 screenB541500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04896_04928 : List CellEndpoint := [
  ⟨4086250,4334535⟩,
  ⟨4086155,4334445⟩,
  ⟨4086060,4334355⟩,
  ⟨4085966,4334265⟩,
  ⟨4085871,4334175⟩,
  ⟨4085776,4334086⟩,
  ⟨4085681,4333996⟩,
  ⟨4085587,4333906⟩,
  ⟨4085492,4333816⟩,
  ⟨4085397,4333727⟩,
  ⟨4085303,4333637⟩,
  ⟨4085208,4333547⟩,
  ⟨4085113,4333458⟩,
  ⟨4085019,4333368⟩,
  ⟨4084924,4333278⟩,
  ⟨4084830,4333189⟩,
  ⟨4084735,4333099⟩,
  ⟨4084641,4333009⟩,
  ⟨4084546,4332920⟩,
  ⟨4084452,4332830⟩,
  ⟨4084357,4332741⟩,
  ⟨4084263,4332651⟩,
  ⟨4084168,4332562⟩,
  ⟨4084074,4332472⟩,
  ⟨4083979,4332383⟩,
  ⟨4083885,4332293⟩,
  ⟨4083791,4332204⟩,
  ⟨4083696,4332114⟩,
  ⟨4083602,4332025⟩,
  ⟨4083507,4331936⟩,
  ⟨4083413,4331846⟩,
  ⟨4083319,4331757⟩
]

theorem screenB541500Block04896_04928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04896 screenB541500Boundary04928 screenB541500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4896 screenB541500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04928_04960 : List CellEndpoint := [
  ⟨4083225,4331667⟩,
  ⟨4083130,4331578⟩,
  ⟨4083036,4331489⟩,
  ⟨4082942,4331400⟩,
  ⟨4082848,4331310⟩,
  ⟨4082754,4331221⟩,
  ⟨4082659,4331132⟩,
  ⟨4082565,4331042⟩,
  ⟨4082471,4330953⟩,
  ⟨4082377,4330864⟩,
  ⟨4082283,4330775⟩,
  ⟨4082189,4330686⟩,
  ⟨4082095,4330597⟩,
  ⟨4082001,4330507⟩,
  ⟨4081907,4330418⟩,
  ⟨4081813,4330329⟩,
  ⟨4081719,4330240⟩,
  ⟨4081625,4330151⟩,
  ⟨4081531,4330062⟩,
  ⟨4081437,4329973⟩,
  ⟨4081343,4329884⟩,
  ⟨4081249,4329795⟩,
  ⟨4081155,4329706⟩,
  ⟨4081061,4329617⟩,
  ⟨4080967,4329528⟩,
  ⟨4080873,4329439⟩,
  ⟨4080780,4329350⟩,
  ⟨4080686,4329261⟩,
  ⟨4080592,4329172⟩,
  ⟨4080498,4329083⟩,
  ⟨4080404,4328995⟩,
  ⟨4080311,4328906⟩
]

theorem screenB541500Block04928_04960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04928 screenB541500Boundary04960 screenB541500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4928 screenB541500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04960_04992 : List CellEndpoint := [
  ⟨4080217,4328817⟩,
  ⟨4080123,4328728⟩,
  ⟨4080030,4328639⟩,
  ⟨4079936,4328551⟩,
  ⟨4079842,4328462⟩,
  ⟨4079749,4328373⟩,
  ⟨4079655,4328284⟩,
  ⟨4079561,4328196⟩,
  ⟨4079468,4328107⟩,
  ⟨4079374,4328018⟩,
  ⟨4079281,4327930⟩,
  ⟨4079187,4327841⟩,
  ⟨4079093,4327752⟩,
  ⟨4079000,4327664⟩,
  ⟨4078906,4327575⟩,
  ⟨4078813,4327487⟩,
  ⟨4078720,4327398⟩,
  ⟨4078626,4327309⟩,
  ⟨4078533,4327221⟩,
  ⟨4078439,4327132⟩,
  ⟨4078346,4327044⟩,
  ⟨4078253,4326955⟩,
  ⟨4078159,4326867⟩,
  ⟨4078066,4326778⟩,
  ⟨4077972,4326690⟩,
  ⟨4077879,4326602⟩,
  ⟨4077786,4326513⟩,
  ⟨4077693,4326425⟩,
  ⟨4077599,4326336⟩,
  ⟨4077506,4326248⟩,
  ⟨4077413,4326160⟩,
  ⟨4077320,4326071⟩
]

theorem screenB541500Block04960_04992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04960 screenB541500Boundary04992 screenB541500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4960 screenB541500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04992_05024 : List CellEndpoint := [
  ⟨4077226,4325983⟩,
  ⟨4077133,4325895⟩,
  ⟨4077040,4325807⟩,
  ⟨4076947,4325718⟩,
  ⟨4076854,4325630⟩,
  ⟨4076761,4325542⟩,
  ⟨4076668,4325454⟩,
  ⟨4076575,4325365⟩,
  ⟨4076482,4325277⟩,
  ⟨4076389,4325189⟩,
  ⟨4076296,4325101⟩,
  ⟨4076203,4325013⟩,
  ⟨4076110,4324925⟩,
  ⟨4076017,4324837⟩,
  ⟨4075924,4324748⟩,
  ⟨4075831,4324660⟩,
  ⟨4075738,4324572⟩,
  ⟨4075645,4324484⟩,
  ⟨4075552,4324396⟩,
  ⟨4075459,4324308⟩,
  ⟨4075366,4324220⟩,
  ⟨4075273,4324132⟩,
  ⟨4075181,4324044⟩,
  ⟨4075088,4323956⟩,
  ⟨4074995,4323869⟩,
  ⟨4074902,4323781⟩,
  ⟨4074809,4323693⟩,
  ⟨4074717,4323605⟩,
  ⟨4074624,4323517⟩,
  ⟨4074531,4323429⟩,
  ⟨4074439,4323341⟩,
  ⟨4074346,4323254⟩
]

theorem screenB541500Block04992_05024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04992 screenB541500Boundary05024 screenB541500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 4992 screenB541500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05024_05056 : List CellEndpoint := [
  ⟨4074253,4323166⟩,
  ⟨4074161,4323078⟩,
  ⟨4074068,4322990⟩,
  ⟨4073975,4322902⟩,
  ⟨4073883,4322815⟩,
  ⟨4073790,4322727⟩,
  ⟨4073698,4322639⟩,
  ⟨4073605,4322552⟩,
  ⟨4073513,4322464⟩,
  ⟨4073420,4322376⟩,
  ⟨4073328,4322289⟩,
  ⟨4073235,4322201⟩,
  ⟨4073143,4322113⟩,
  ⟨4073050,4322026⟩,
  ⟨4072958,4321938⟩,
  ⟨4072865,4321851⟩,
  ⟨4072773,4321763⟩,
  ⟨4072681,4321676⟩,
  ⟨4072588,4321588⟩,
  ⟨4072496,4321501⟩,
  ⟨4072404,4321413⟩,
  ⟨4072311,4321326⟩,
  ⟨4072219,4321238⟩,
  ⟨4072127,4321151⟩,
  ⟨4072034,4321063⟩,
  ⟨4071942,4320976⟩,
  ⟨4071850,4320889⟩,
  ⟨4071758,4320801⟩,
  ⟨4071665,4320714⟩,
  ⟨4071573,4320626⟩,
  ⟨4071481,4320539⟩,
  ⟨4071389,4320452⟩
]

theorem screenB541500Block05024_05056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05024 screenB541500Boundary05056 screenB541500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5024 screenB541500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05056_05088 : List CellEndpoint := [
  ⟨4071297,4320365⟩,
  ⟨4071205,4320277⟩,
  ⟨4071113,4320190⟩,
  ⟨4071021,4320103⟩,
  ⟨4070928,4320015⟩,
  ⟨4070836,4319928⟩,
  ⟨4070744,4319841⟩,
  ⟨4070652,4319754⟩,
  ⟨4070560,4319667⟩,
  ⟨4070468,4319580⟩,
  ⟨4070376,4319492⟩,
  ⟨4070284,4319405⟩,
  ⟨4070193,4319318⟩,
  ⟨4070101,4319231⟩,
  ⟨4070009,4319144⟩,
  ⟨4069917,4319057⟩,
  ⟨4069825,4318970⟩,
  ⟨4069733,4318883⟩,
  ⟨4069641,4318796⟩,
  ⟨4069549,4318709⟩,
  ⟨4069458,4318622⟩,
  ⟨4069366,4318535⟩,
  ⟨4069274,4318448⟩,
  ⟨4069182,4318361⟩,
  ⟨4069091,4318274⟩,
  ⟨4068999,4318187⟩,
  ⟨4068907,4318100⟩,
  ⟨4068815,4318013⟩,
  ⟨4068724,4317927⟩,
  ⟨4068632,4317840⟩,
  ⟨4068540,4317753⟩,
  ⟨4068449,4317666⟩
]

theorem screenB541500Block05056_05088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05056 screenB541500Boundary05088 screenB541500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5056 screenB541500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05088_05120 : List CellEndpoint := [
  ⟨4068357,4317579⟩,
  ⟨4068266,4317493⟩,
  ⟨4068174,4317406⟩,
  ⟨4068082,4317319⟩,
  ⟨4067991,4317232⟩,
  ⟨4067899,4317146⟩,
  ⟨4067808,4317059⟩,
  ⟨4067716,4316972⟩,
  ⟨4067625,4316886⟩,
  ⟨4067533,4316799⟩,
  ⟨4067442,4316712⟩,
  ⟨4067350,4316626⟩,
  ⟨4067259,4316539⟩,
  ⟨4067168,4316452⟩,
  ⟨4067076,4316366⟩,
  ⟨4066985,4316279⟩,
  ⟨4066893,4316193⟩,
  ⟨4066802,4316106⟩,
  ⟨4066711,4316020⟩,
  ⟨4066620,4315933⟩,
  ⟨4066528,4315847⟩,
  ⟨4066437,4315760⟩,
  ⟨4066346,4315674⟩,
  ⟨4066254,4315587⟩,
  ⟨4066163,4315501⟩,
  ⟨4066072,4315414⟩,
  ⟨4065981,4315328⟩,
  ⟨4065890,4315242⟩,
  ⟨4065798,4315155⟩,
  ⟨4065707,4315069⟩,
  ⟨4065616,4314983⟩,
  ⟨4065525,4314896⟩
]

theorem screenB541500Block05088_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05088 screenB541500Boundary05120 screenB541500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5088 screenB541500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows04096_04160 : List CellEndpoint := screenB541500Rows04096_04128++screenB541500Rows04128_04160
theorem screenB541500Block04096_04160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary04160 screenB541500Rows04096_04160 :=
  screenB541500Block04096_04128.append screenB541500Block04128_04160

def screenB541500Rows04160_04224 : List CellEndpoint := screenB541500Rows04160_04192++screenB541500Rows04192_04224
theorem screenB541500Block04160_04224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04160 screenB541500Boundary04224 screenB541500Rows04160_04224 :=
  screenB541500Block04160_04192.append screenB541500Block04192_04224

def screenB541500Rows04096_04224 : List CellEndpoint := screenB541500Rows04096_04160++screenB541500Rows04160_04224
theorem screenB541500Block04096_04224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary04224 screenB541500Rows04096_04224 :=
  screenB541500Block04096_04160.append screenB541500Block04160_04224

def screenB541500Rows04224_04288 : List CellEndpoint := screenB541500Rows04224_04256++screenB541500Rows04256_04288
theorem screenB541500Block04224_04288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04224 screenB541500Boundary04288 screenB541500Rows04224_04288 :=
  screenB541500Block04224_04256.append screenB541500Block04256_04288

def screenB541500Rows04288_04352 : List CellEndpoint := screenB541500Rows04288_04320++screenB541500Rows04320_04352
theorem screenB541500Block04288_04352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04288 screenB541500Boundary04352 screenB541500Rows04288_04352 :=
  screenB541500Block04288_04320.append screenB541500Block04320_04352

def screenB541500Rows04224_04352 : List CellEndpoint := screenB541500Rows04224_04288++screenB541500Rows04288_04352
theorem screenB541500Block04224_04352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04224 screenB541500Boundary04352 screenB541500Rows04224_04352 :=
  screenB541500Block04224_04288.append screenB541500Block04288_04352

def screenB541500Rows04096_04352 : List CellEndpoint := screenB541500Rows04096_04224++screenB541500Rows04224_04352
theorem screenB541500Block04096_04352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary04352 screenB541500Rows04096_04352 :=
  screenB541500Block04096_04224.append screenB541500Block04224_04352

def screenB541500Rows04352_04416 : List CellEndpoint := screenB541500Rows04352_04384++screenB541500Rows04384_04416
theorem screenB541500Block04352_04416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04352 screenB541500Boundary04416 screenB541500Rows04352_04416 :=
  screenB541500Block04352_04384.append screenB541500Block04384_04416

def screenB541500Rows04416_04480 : List CellEndpoint := screenB541500Rows04416_04448++screenB541500Rows04448_04480
theorem screenB541500Block04416_04480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04416 screenB541500Boundary04480 screenB541500Rows04416_04480 :=
  screenB541500Block04416_04448.append screenB541500Block04448_04480

def screenB541500Rows04352_04480 : List CellEndpoint := screenB541500Rows04352_04416++screenB541500Rows04416_04480
theorem screenB541500Block04352_04480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04352 screenB541500Boundary04480 screenB541500Rows04352_04480 :=
  screenB541500Block04352_04416.append screenB541500Block04416_04480

def screenB541500Rows04480_04544 : List CellEndpoint := screenB541500Rows04480_04512++screenB541500Rows04512_04544
theorem screenB541500Block04480_04544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04480 screenB541500Boundary04544 screenB541500Rows04480_04544 :=
  screenB541500Block04480_04512.append screenB541500Block04512_04544

def screenB541500Rows04544_04608 : List CellEndpoint := screenB541500Rows04544_04576++screenB541500Rows04576_04608
theorem screenB541500Block04544_04608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04544 screenB541500Boundary04608 screenB541500Rows04544_04608 :=
  screenB541500Block04544_04576.append screenB541500Block04576_04608

def screenB541500Rows04480_04608 : List CellEndpoint := screenB541500Rows04480_04544++screenB541500Rows04544_04608
theorem screenB541500Block04480_04608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04480 screenB541500Boundary04608 screenB541500Rows04480_04608 :=
  screenB541500Block04480_04544.append screenB541500Block04544_04608

def screenB541500Rows04352_04608 : List CellEndpoint := screenB541500Rows04352_04480++screenB541500Rows04480_04608
theorem screenB541500Block04352_04608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04352 screenB541500Boundary04608 screenB541500Rows04352_04608 :=
  screenB541500Block04352_04480.append screenB541500Block04480_04608

def screenB541500Rows04096_04608 : List CellEndpoint := screenB541500Rows04096_04352++screenB541500Rows04352_04608
theorem screenB541500Block04096_04608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary04608 screenB541500Rows04096_04608 :=
  screenB541500Block04096_04352.append screenB541500Block04352_04608

def screenB541500Rows04608_04672 : List CellEndpoint := screenB541500Rows04608_04640++screenB541500Rows04640_04672
theorem screenB541500Block04608_04672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04608 screenB541500Boundary04672 screenB541500Rows04608_04672 :=
  screenB541500Block04608_04640.append screenB541500Block04640_04672

def screenB541500Rows04672_04736 : List CellEndpoint := screenB541500Rows04672_04704++screenB541500Rows04704_04736
theorem screenB541500Block04672_04736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04672 screenB541500Boundary04736 screenB541500Rows04672_04736 :=
  screenB541500Block04672_04704.append screenB541500Block04704_04736

def screenB541500Rows04608_04736 : List CellEndpoint := screenB541500Rows04608_04672++screenB541500Rows04672_04736
theorem screenB541500Block04608_04736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04608 screenB541500Boundary04736 screenB541500Rows04608_04736 :=
  screenB541500Block04608_04672.append screenB541500Block04672_04736

def screenB541500Rows04736_04800 : List CellEndpoint := screenB541500Rows04736_04768++screenB541500Rows04768_04800
theorem screenB541500Block04736_04800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04736 screenB541500Boundary04800 screenB541500Rows04736_04800 :=
  screenB541500Block04736_04768.append screenB541500Block04768_04800

def screenB541500Rows04800_04864 : List CellEndpoint := screenB541500Rows04800_04832++screenB541500Rows04832_04864
theorem screenB541500Block04800_04864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04800 screenB541500Boundary04864 screenB541500Rows04800_04864 :=
  screenB541500Block04800_04832.append screenB541500Block04832_04864

def screenB541500Rows04736_04864 : List CellEndpoint := screenB541500Rows04736_04800++screenB541500Rows04800_04864
theorem screenB541500Block04736_04864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04736 screenB541500Boundary04864 screenB541500Rows04736_04864 :=
  screenB541500Block04736_04800.append screenB541500Block04800_04864

def screenB541500Rows04608_04864 : List CellEndpoint := screenB541500Rows04608_04736++screenB541500Rows04736_04864
theorem screenB541500Block04608_04864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04608 screenB541500Boundary04864 screenB541500Rows04608_04864 :=
  screenB541500Block04608_04736.append screenB541500Block04736_04864

def screenB541500Rows04864_04928 : List CellEndpoint := screenB541500Rows04864_04896++screenB541500Rows04896_04928
theorem screenB541500Block04864_04928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04864 screenB541500Boundary04928 screenB541500Rows04864_04928 :=
  screenB541500Block04864_04896.append screenB541500Block04896_04928

def screenB541500Rows04928_04992 : List CellEndpoint := screenB541500Rows04928_04960++screenB541500Rows04960_04992
theorem screenB541500Block04928_04992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04928 screenB541500Boundary04992 screenB541500Rows04928_04992 :=
  screenB541500Block04928_04960.append screenB541500Block04960_04992

def screenB541500Rows04864_04992 : List CellEndpoint := screenB541500Rows04864_04928++screenB541500Rows04928_04992
theorem screenB541500Block04864_04992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04864 screenB541500Boundary04992 screenB541500Rows04864_04992 :=
  screenB541500Block04864_04928.append screenB541500Block04928_04992

def screenB541500Rows04992_05056 : List CellEndpoint := screenB541500Rows04992_05024++screenB541500Rows05024_05056
theorem screenB541500Block04992_05056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04992 screenB541500Boundary05056 screenB541500Rows04992_05056 :=
  screenB541500Block04992_05024.append screenB541500Block05024_05056

def screenB541500Rows05056_05120 : List CellEndpoint := screenB541500Rows05056_05088++screenB541500Rows05088_05120
theorem screenB541500Block05056_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05056 screenB541500Boundary05120 screenB541500Rows05056_05120 :=
  screenB541500Block05056_05088.append screenB541500Block05088_05120

def screenB541500Rows04992_05120 : List CellEndpoint := screenB541500Rows04992_05056++screenB541500Rows05056_05120
theorem screenB541500Block04992_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04992 screenB541500Boundary05120 screenB541500Rows04992_05120 :=
  screenB541500Block04992_05056.append screenB541500Block05056_05120

def screenB541500Rows04864_05120 : List CellEndpoint := screenB541500Rows04864_04992++screenB541500Rows04992_05120
theorem screenB541500Block04864_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04864 screenB541500Boundary05120 screenB541500Rows04864_05120 :=
  screenB541500Block04864_04992.append screenB541500Block04992_05120

def screenB541500Rows04608_05120 : List CellEndpoint := screenB541500Rows04608_04864++screenB541500Rows04864_05120
theorem screenB541500Block04608_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04608 screenB541500Boundary05120 screenB541500Rows04608_05120 :=
  screenB541500Block04608_04864.append screenB541500Block04864_05120

def screenB541500Rows04096_05120 : List CellEndpoint := screenB541500Rows04096_04608++screenB541500Rows04608_05120
theorem screenB541500Block04096_05120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary05120 screenB541500Rows04096_05120 :=
  screenB541500Block04096_04608.append screenB541500Block04608_05120

end V8.RealModel.ScreenGrid
