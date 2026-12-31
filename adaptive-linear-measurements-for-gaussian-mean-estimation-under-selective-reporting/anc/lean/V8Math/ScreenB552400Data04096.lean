import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows04096_04128 : List CellEndpoint := [
  ⟨4172900,4416745⟩,
  ⟨4172789,4416640⟩,
  ⟨4172678,4416534⟩,
  ⟨4172566,4416429⟩,
  ⟨4172455,4416323⟩,
  ⟨4172344,4416218⟩,
  ⟨4172233,4416112⟩,
  ⟨4172122,4416007⟩,
  ⟨4172011,4415902⟩,
  ⟨4171900,4415796⟩,
  ⟨4171789,4415691⟩,
  ⟨4171678,4415585⟩,
  ⟨4171567,4415480⟩,
  ⟨4171457,4415375⟩,
  ⟨4171346,4415270⟩,
  ⟨4171235,4415164⟩,
  ⟨4171124,4415059⟩,
  ⟨4171013,4414954⟩,
  ⟨4170903,4414849⟩,
  ⟨4170792,4414743⟩,
  ⟨4170681,4414638⟩,
  ⟨4170570,4414533⟩,
  ⟨4170460,4414428⟩,
  ⟨4170349,4414323⟩,
  ⟨4170238,4414218⟩,
  ⟨4170128,4414113⟩,
  ⟨4170017,4414008⟩,
  ⟨4169907,4413903⟩,
  ⟨4169796,4413798⟩,
  ⟨4169686,4413693⟩,
  ⟨4169575,4413588⟩,
  ⟨4169465,4413483⟩
]

theorem screenB552400Block04096_04128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary04128 screenB552400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4096 screenB552400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04128_04160 : List CellEndpoint := [
  ⟨4169354,4413379⟩,
  ⟨4169244,4413274⟩,
  ⟨4169134,4413169⟩,
  ⟨4169023,4413064⟩,
  ⟨4168913,4412959⟩,
  ⟨4168803,4412855⟩,
  ⟨4168692,4412750⟩,
  ⟨4168582,4412645⟩,
  ⟨4168472,4412541⟩,
  ⟨4168362,4412436⟩,
  ⟨4168252,4412331⟩,
  ⟨4168141,4412227⟩,
  ⟨4168031,4412122⟩,
  ⟨4167921,4412018⟩,
  ⟨4167811,4411913⟩,
  ⟨4167701,4411809⟩,
  ⟨4167591,4411704⟩,
  ⟨4167481,4411600⟩,
  ⟨4167371,4411495⟩,
  ⟨4167261,4411391⟩,
  ⟨4167151,4411286⟩,
  ⟨4167041,4411182⟩,
  ⟨4166931,4411078⟩,
  ⟨4166821,4410973⟩,
  ⟨4166712,4410869⟩,
  ⟨4166602,4410765⟩,
  ⟨4166492,4410660⟩,
  ⟨4166382,4410556⟩,
  ⟨4166272,4410452⟩,
  ⟨4166163,4410348⟩,
  ⟨4166053,4410244⟩,
  ⟨4165943,4410139⟩
]

theorem screenB552400Block04128_04160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04128 screenB552400Boundary04160 screenB552400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4128 screenB552400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04160_04192 : List CellEndpoint := [
  ⟨4165834,4410035⟩,
  ⟨4165724,4409931⟩,
  ⟨4165614,4409827⟩,
  ⟨4165505,4409723⟩,
  ⟨4165395,4409619⟩,
  ⟨4165286,4409515⟩,
  ⟨4165176,4409411⟩,
  ⟨4165067,4409307⟩,
  ⟨4164957,4409203⟩,
  ⟨4164848,4409099⟩,
  ⟨4164738,4408995⟩,
  ⟨4164629,4408892⟩,
  ⟨4164520,4408788⟩,
  ⟨4164410,4408684⟩,
  ⟨4164301,4408580⟩,
  ⟨4164192,4408476⟩,
  ⟨4164082,4408372⟩,
  ⟨4163973,4408269⟩,
  ⟨4163864,4408165⟩,
  ⟨4163755,4408061⟩,
  ⟨4163646,4407958⟩,
  ⟨4163536,4407854⟩,
  ⟨4163427,4407750⟩,
  ⟨4163318,4407647⟩,
  ⟨4163209,4407543⟩,
  ⟨4163100,4407440⟩,
  ⟨4162991,4407336⟩,
  ⟨4162882,4407233⟩,
  ⟨4162773,4407129⟩,
  ⟨4162664,4407026⟩,
  ⟨4162555,4406922⟩,
  ⟨4162446,4406819⟩
]

theorem screenB552400Block04160_04192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04160 screenB552400Boundary04192 screenB552400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4160 screenB552400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04192_04224 : List CellEndpoint := [
  ⟨4162337,4406715⟩,
  ⟨4162228,4406612⟩,
  ⟨4162120,4406509⟩,
  ⟨4162011,4406405⟩,
  ⟨4161902,4406302⟩,
  ⟨4161793,4406199⟩,
  ⟨4161684,4406096⟩,
  ⟨4161576,4405992⟩,
  ⟨4161467,4405889⟩,
  ⟨4161358,4405786⟩,
  ⟨4161250,4405683⟩,
  ⟨4161141,4405580⟩,
  ⟨4161032,4405476⟩,
  ⟨4160924,4405373⟩,
  ⟨4160815,4405270⟩,
  ⟨4160707,4405167⟩,
  ⟨4160598,4405064⟩,
  ⟨4160490,4404961⟩,
  ⟨4160381,4404858⟩,
  ⟨4160273,4404755⟩,
  ⟨4160164,4404652⟩,
  ⟨4160056,4404549⟩,
  ⟨4159947,4404446⟩,
  ⟨4159839,4404343⟩,
  ⟨4159731,4404241⟩,
  ⟨4159622,4404138⟩,
  ⟨4159514,4404035⟩,
  ⟨4159406,4403932⟩,
  ⟨4159298,4403829⟩,
  ⟨4159189,4403727⟩,
  ⟨4159081,4403624⟩,
  ⟨4158973,4403521⟩
]

theorem screenB552400Block04192_04224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04192 screenB552400Boundary04224 screenB552400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4192 screenB552400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04224_04256 : List CellEndpoint := [
  ⟨4158865,4403418⟩,
  ⟨4158757,4403316⟩,
  ⟨4158649,4403213⟩,
  ⟨4158540,4403111⟩,
  ⟨4158432,4403008⟩,
  ⟨4158324,4402905⟩,
  ⟨4158216,4402803⟩,
  ⟨4158108,4402700⟩,
  ⟨4158000,4402598⟩,
  ⟨4157892,4402495⟩,
  ⟨4157784,4402393⟩,
  ⟨4157677,4402290⟩,
  ⟨4157569,4402188⟩,
  ⟨4157461,4402086⟩,
  ⟨4157353,4401983⟩,
  ⟨4157245,4401881⟩,
  ⟨4157137,4401779⟩,
  ⟨4157030,4401676⟩,
  ⟨4156922,4401574⟩,
  ⟨4156814,4401472⟩,
  ⟨4156706,4401369⟩,
  ⟨4156599,4401267⟩,
  ⟨4156491,4401165⟩,
  ⟨4156384,4401063⟩,
  ⟨4156276,4400961⟩,
  ⟨4156168,4400859⟩,
  ⟨4156061,4400756⟩,
  ⟨4155953,4400654⟩,
  ⟨4155846,4400552⟩,
  ⟨4155738,4400450⟩,
  ⟨4155631,4400348⟩,
  ⟨4155523,4400246⟩
]

theorem screenB552400Block04224_04256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04224 screenB552400Boundary04256 screenB552400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4224 screenB552400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04256_04288 : List CellEndpoint := [
  ⟨4155416,4400144⟩,
  ⟨4155308,4400042⟩,
  ⟨4155201,4399940⟩,
  ⟨4155094,4399838⟩,
  ⟨4154986,4399736⟩,
  ⟨4154879,4399635⟩,
  ⟨4154772,4399533⟩,
  ⟨4154665,4399431⟩,
  ⟨4154557,4399329⟩,
  ⟨4154450,4399227⟩,
  ⟨4154343,4399126⟩,
  ⟨4154236,4399024⟩,
  ⟨4154129,4398922⟩,
  ⟨4154021,4398820⟩,
  ⟨4153914,4398719⟩,
  ⟨4153807,4398617⟩,
  ⟨4153700,4398515⟩,
  ⟨4153593,4398414⟩,
  ⟨4153486,4398312⟩,
  ⟨4153379,4398211⟩,
  ⟨4153272,4398109⟩,
  ⟨4153165,4398008⟩,
  ⟨4153058,4397906⟩,
  ⟨4152951,4397805⟩,
  ⟨4152844,4397703⟩,
  ⟨4152738,4397602⟩,
  ⟨4152631,4397500⟩,
  ⟨4152524,4397399⟩,
  ⟨4152417,4397298⟩,
  ⟨4152310,4397196⟩,
  ⟨4152204,4397095⟩,
  ⟨4152097,4396994⟩
]

theorem screenB552400Block04256_04288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04256 screenB552400Boundary04288 screenB552400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4256 screenB552400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04288_04320 : List CellEndpoint := [
  ⟨4151990,4396892⟩,
  ⟨4151884,4396791⟩,
  ⟨4151777,4396690⟩,
  ⟨4151670,4396588⟩,
  ⟨4151564,4396487⟩,
  ⟨4151457,4396386⟩,
  ⟨4151350,4396285⟩,
  ⟨4151244,4396184⟩,
  ⟨4151137,4396083⟩,
  ⟨4151031,4395982⟩,
  ⟨4150924,4395881⟩,
  ⟨4150818,4395779⟩,
  ⟨4150712,4395678⟩,
  ⟨4150605,4395577⟩,
  ⟨4150499,4395476⟩,
  ⟨4150392,4395375⟩,
  ⟨4150286,4395275⟩,
  ⟨4150180,4395174⟩,
  ⟨4150073,4395073⟩,
  ⟨4149967,4394972⟩,
  ⟨4149861,4394871⟩,
  ⟨4149755,4394770⟩,
  ⟨4149648,4394669⟩,
  ⟨4149542,4394568⟩,
  ⟨4149436,4394468⟩,
  ⟨4149330,4394367⟩,
  ⟨4149224,4394266⟩,
  ⟨4149118,4394165⟩,
  ⟨4149012,4394065⟩,
  ⟨4148906,4393964⟩,
  ⟨4148799,4393863⟩,
  ⟨4148693,4393763⟩
]

theorem screenB552400Block04288_04320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04288 screenB552400Boundary04320 screenB552400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4288 screenB552400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04320_04352 : List CellEndpoint := [
  ⟨4148587,4393662⟩,
  ⟨4148481,4393562⟩,
  ⟨4148376,4393461⟩,
  ⟨4148270,4393361⟩,
  ⟨4148164,4393260⟩,
  ⟨4148058,4393160⟩,
  ⟨4147952,4393059⟩,
  ⟨4147846,4392959⟩,
  ⟨4147740,4392858⟩,
  ⟨4147635,4392758⟩,
  ⟨4147529,4392657⟩,
  ⟨4147423,4392557⟩,
  ⟨4147317,4392457⟩,
  ⟨4147212,4392356⟩,
  ⟨4147106,4392256⟩,
  ⟨4147000,4392156⟩,
  ⟨4146895,4392055⟩,
  ⟨4146789,4391955⟩,
  ⟨4146683,4391855⟩,
  ⟨4146578,4391755⟩,
  ⟨4146472,4391655⟩,
  ⟨4146367,4391554⟩,
  ⟨4146261,4391454⟩,
  ⟨4146156,4391354⟩,
  ⟨4146050,4391254⟩,
  ⟨4145945,4391154⟩,
  ⟨4145839,4391054⟩,
  ⟨4145734,4390954⟩,
  ⟨4145629,4390854⟩,
  ⟨4145523,4390754⟩,
  ⟨4145418,4390654⟩,
  ⟨4145313,4390554⟩
]

theorem screenB552400Block04320_04352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04320 screenB552400Boundary04352 screenB552400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4320 screenB552400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04352_04384 : List CellEndpoint := [
  ⟨4145207,4390454⟩,
  ⟨4145102,4390354⟩,
  ⟨4144997,4390254⟩,
  ⟨4144892,4390154⟩,
  ⟨4144786,4390054⟩,
  ⟨4144681,4389955⟩,
  ⟨4144576,4389855⟩,
  ⟨4144471,4389755⟩,
  ⟨4144366,4389655⟩,
  ⟨4144261,4389555⟩,
  ⟨4144156,4389456⟩,
  ⟨4144051,4389356⟩,
  ⟨4143946,4389256⟩,
  ⟨4143841,4389157⟩,
  ⟨4143736,4389057⟩,
  ⟨4143631,4388957⟩,
  ⟨4143526,4388858⟩,
  ⟨4143421,4388758⟩,
  ⟨4143316,4388659⟩,
  ⟨4143211,4388559⟩,
  ⟨4143106,4388460⟩,
  ⟨4143001,4388360⟩,
  ⟨4142896,4388261⟩,
  ⟨4142792,4388161⟩,
  ⟨4142687,4388062⟩,
  ⟨4142582,4387962⟩,
  ⟨4142477,4387863⟩,
  ⟨4142373,4387764⟩,
  ⟨4142268,4387664⟩,
  ⟨4142163,4387565⟩,
  ⟨4142059,4387466⟩,
  ⟨4141954,4387366⟩
]

theorem screenB552400Block04352_04384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04352 screenB552400Boundary04384 screenB552400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4352 screenB552400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04384_04416 : List CellEndpoint := [
  ⟨4141849,4387267⟩,
  ⟨4141745,4387168⟩,
  ⟨4141640,4387069⟩,
  ⟨4141536,4386969⟩,
  ⟨4141431,4386870⟩,
  ⟨4141327,4386771⟩,
  ⟨4141222,4386672⟩,
  ⟨4141118,4386573⟩,
  ⟨4141013,4386474⟩,
  ⟨4140909,4386375⟩,
  ⟨4140805,4386275⟩,
  ⟨4140700,4386176⟩,
  ⟨4140596,4386077⟩,
  ⟨4140492,4385978⟩,
  ⟨4140387,4385879⟩,
  ⟨4140283,4385780⟩,
  ⟨4140179,4385682⟩,
  ⟨4140075,4385583⟩,
  ⟨4139970,4385484⟩,
  ⟨4139866,4385385⟩,
  ⟨4139762,4385286⟩,
  ⟨4139658,4385187⟩,
  ⟨4139554,4385088⟩,
  ⟨4139450,4384989⟩,
  ⟨4139345,4384891⟩,
  ⟨4139241,4384792⟩,
  ⟨4139137,4384693⟩,
  ⟨4139033,4384594⟩,
  ⟨4138929,4384496⟩,
  ⟨4138825,4384397⟩,
  ⟨4138721,4384298⟩,
  ⟨4138617,4384200⟩
]

theorem screenB552400Block04384_04416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04384 screenB552400Boundary04416 screenB552400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4384 screenB552400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04416_04448 : List CellEndpoint := [
  ⟨4138514,4384101⟩,
  ⟨4138410,4384003⟩,
  ⟨4138306,4383904⟩,
  ⟨4138202,4383805⟩,
  ⟨4138098,4383707⟩,
  ⟨4137994,4383608⟩,
  ⟨4137890,4383510⟩,
  ⟨4137787,4383411⟩,
  ⟨4137683,4383313⟩,
  ⟨4137579,4383215⟩,
  ⟨4137475,4383116⟩,
  ⟨4137372,4383018⟩,
  ⟨4137268,4382919⟩,
  ⟨4137165,4382821⟩,
  ⟨4137061,4382723⟩,
  ⟨4136957,4382624⟩,
  ⟨4136854,4382526⟩,
  ⟨4136750,4382428⟩,
  ⟨4136647,4382330⟩,
  ⟨4136543,4382231⟩,
  ⟨4136440,4382133⟩,
  ⟨4136336,4382035⟩,
  ⟨4136233,4381937⟩,
  ⟨4136129,4381839⟩,
  ⟨4136026,4381740⟩,
  ⟨4135922,4381642⟩,
  ⟨4135819,4381544⟩,
  ⟨4135716,4381446⟩,
  ⟨4135612,4381348⟩,
  ⟨4135509,4381250⟩,
  ⟨4135406,4381152⟩,
  ⟨4135302,4381054⟩
]

theorem screenB552400Block04416_04448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04416 screenB552400Boundary04448 screenB552400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4416 screenB552400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04448_04480 : List CellEndpoint := [
  ⟨4135199,4380956⟩,
  ⟨4135096,4380858⟩,
  ⟨4134993,4380760⟩,
  ⟨4134890,4380662⟩,
  ⟨4134786,4380564⟩,
  ⟨4134683,4380467⟩,
  ⟨4134580,4380369⟩,
  ⟨4134477,4380271⟩,
  ⟨4134374,4380173⟩,
  ⟨4134271,4380075⟩,
  ⟨4134168,4379978⟩,
  ⟨4134065,4379880⟩,
  ⟨4133962,4379782⟩,
  ⟨4133859,4379684⟩,
  ⟨4133756,4379587⟩,
  ⟨4133653,4379489⟩,
  ⟨4133550,4379391⟩,
  ⟨4133447,4379294⟩,
  ⟨4133344,4379196⟩,
  ⟨4133242,4379099⟩,
  ⟨4133139,4379001⟩,
  ⟨4133036,4378903⟩,
  ⟨4132933,4378806⟩,
  ⟨4132830,4378708⟩,
  ⟨4132728,4378611⟩,
  ⟨4132625,4378513⟩,
  ⟨4132522,4378416⟩,
  ⟨4132419,4378318⟩,
  ⟨4132317,4378221⟩,
  ⟨4132214,4378124⟩,
  ⟨4132112,4378026⟩,
  ⟨4132009,4377929⟩
]

theorem screenB552400Block04448_04480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04448 screenB552400Boundary04480 screenB552400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4448 screenB552400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04480_04512 : List CellEndpoint := [
  ⟨4131906,4377832⟩,
  ⟨4131804,4377734⟩,
  ⟨4131701,4377637⟩,
  ⟨4131599,4377540⟩,
  ⟨4131496,4377442⟩,
  ⟨4131394,4377345⟩,
  ⟨4131291,4377248⟩,
  ⟨4131189,4377151⟩,
  ⟨4131086,4377054⟩,
  ⟨4130984,4376956⟩,
  ⟨4130882,4376859⟩,
  ⟨4130779,4376762⟩,
  ⟨4130677,4376665⟩,
  ⟨4130575,4376568⟩,
  ⟨4130472,4376471⟩,
  ⟨4130370,4376374⟩,
  ⟨4130268,4376277⟩,
  ⟨4130166,4376180⟩,
  ⟨4130063,4376083⟩,
  ⟨4129961,4375986⟩,
  ⟨4129859,4375889⟩,
  ⟨4129757,4375792⟩,
  ⟨4129655,4375695⟩,
  ⟨4129553,4375598⟩,
  ⟨4129451,4375501⟩,
  ⟨4129348,4375405⟩,
  ⟨4129246,4375308⟩,
  ⟨4129144,4375211⟩,
  ⟨4129042,4375114⟩,
  ⟨4128940,4375017⟩,
  ⟨4128838,4374921⟩,
  ⟨4128736,4374824⟩
]

theorem screenB552400Block04480_04512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04480 screenB552400Boundary04512 screenB552400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4480 screenB552400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04512_04544 : List CellEndpoint := [
  ⟨4128635,4374727⟩,
  ⟨4128533,4374631⟩,
  ⟨4128431,4374534⟩,
  ⟨4128329,4374437⟩,
  ⟨4128227,4374341⟩,
  ⟨4128125,4374244⟩,
  ⟨4128023,4374147⟩,
  ⟨4127922,4374051⟩,
  ⟨4127820,4373954⟩,
  ⟨4127718,4373858⟩,
  ⟨4127616,4373761⟩,
  ⟨4127515,4373665⟩,
  ⟨4127413,4373568⟩,
  ⟨4127311,4373472⟩,
  ⟨4127210,4373375⟩,
  ⟨4127108,4373279⟩,
  ⟨4127006,4373183⟩,
  ⟨4126905,4373086⟩,
  ⟨4126803,4372990⟩,
  ⟨4126702,4372894⟩,
  ⟨4126600,4372797⟩,
  ⟨4126499,4372701⟩,
  ⟨4126397,4372605⟩,
  ⟨4126296,4372508⟩,
  ⟨4126194,4372412⟩,
  ⟨4126093,4372316⟩,
  ⟨4125991,4372220⟩,
  ⟨4125890,4372124⟩,
  ⟨4125789,4372027⟩,
  ⟨4125687,4371931⟩,
  ⟨4125586,4371835⟩,
  ⟨4125485,4371739⟩
]

theorem screenB552400Block04512_04544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04512 screenB552400Boundary04544 screenB552400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4512 screenB552400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04544_04576 : List CellEndpoint := [
  ⟨4125383,4371643⟩,
  ⟨4125282,4371547⟩,
  ⟨4125181,4371451⟩,
  ⟨4125080,4371355⟩,
  ⟨4124979,4371259⟩,
  ⟨4124877,4371163⟩,
  ⟨4124776,4371067⟩,
  ⟨4124675,4370971⟩,
  ⟨4124574,4370875⟩,
  ⟨4124473,4370779⟩,
  ⟨4124372,4370683⟩,
  ⟨4124271,4370587⟩,
  ⟨4124170,4370491⟩,
  ⟨4124069,4370395⟩,
  ⟨4123968,4370300⟩,
  ⟨4123867,4370204⟩,
  ⟨4123766,4370108⟩,
  ⟨4123665,4370012⟩,
  ⟨4123564,4369917⟩,
  ⟨4123463,4369821⟩,
  ⟨4123362,4369725⟩,
  ⟨4123261,4369629⟩,
  ⟨4123160,4369534⟩,
  ⟨4123059,4369438⟩,
  ⟨4122959,4369343⟩,
  ⟨4122858,4369247⟩,
  ⟨4122757,4369151⟩,
  ⟨4122656,4369056⟩,
  ⟨4122556,4368960⟩,
  ⟨4122455,4368865⟩,
  ⟨4122354,4368769⟩,
  ⟨4122254,4368674⟩
]

theorem screenB552400Block04544_04576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04544 screenB552400Boundary04576 screenB552400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4544 screenB552400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04576_04608 : List CellEndpoint := [
  ⟨4122153,4368578⟩,
  ⟨4122052,4368483⟩,
  ⟨4121952,4368387⟩,
  ⟨4121851,4368292⟩,
  ⟨4121750,4368196⟩,
  ⟨4121650,4368101⟩,
  ⟨4121549,4368006⟩,
  ⟨4121449,4367910⟩,
  ⟨4121348,4367815⟩,
  ⟨4121248,4367720⟩,
  ⟨4121147,4367624⟩,
  ⟨4121047,4367529⟩,
  ⟨4120947,4367434⟩,
  ⟨4120846,4367339⟩,
  ⟨4120746,4367243⟩,
  ⟨4120646,4367148⟩,
  ⟨4120545,4367053⟩,
  ⟨4120445,4366958⟩,
  ⟨4120345,4366863⟩,
  ⟨4120244,4366768⟩,
  ⟨4120144,4366673⟩,
  ⟨4120044,4366578⟩,
  ⟨4119944,4366482⟩,
  ⟨4119843,4366387⟩,
  ⟨4119743,4366292⟩,
  ⟨4119643,4366197⟩,
  ⟨4119543,4366102⟩,
  ⟨4119443,4366007⟩,
  ⟨4119343,4365912⟩,
  ⟨4119243,4365818⟩,
  ⟨4119143,4365723⟩,
  ⟨4119043,4365628⟩
]

theorem screenB552400Block04576_04608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04576 screenB552400Boundary04608 screenB552400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4576 screenB552400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04608_04640 : List CellEndpoint := [
  ⟨4118943,4365533⟩,
  ⟨4118843,4365438⟩,
  ⟨4118743,4365343⟩,
  ⟨4118643,4365248⟩,
  ⟨4118543,4365154⟩,
  ⟨4118443,4365059⟩,
  ⟨4118343,4364964⟩,
  ⟨4118243,4364869⟩,
  ⟨4118143,4364775⟩,
  ⟨4118043,4364680⟩,
  ⟨4117943,4364585⟩,
  ⟨4117844,4364490⟩,
  ⟨4117744,4364396⟩,
  ⟨4117644,4364301⟩,
  ⟨4117544,4364207⟩,
  ⟨4117445,4364112⟩,
  ⟨4117345,4364017⟩,
  ⟨4117245,4363923⟩,
  ⟨4117146,4363828⟩,
  ⟨4117046,4363734⟩,
  ⟨4116946,4363639⟩,
  ⟨4116847,4363545⟩,
  ⟨4116747,4363450⟩,
  ⟨4116647,4363356⟩,
  ⟨4116548,4363261⟩,
  ⟨4116448,4363167⟩,
  ⟨4116349,4363073⟩,
  ⟨4116249,4362978⟩,
  ⟨4116150,4362884⟩,
  ⟨4116050,4362790⟩,
  ⟨4115951,4362695⟩,
  ⟨4115852,4362601⟩
]

theorem screenB552400Block04608_04640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04608 screenB552400Boundary04640 screenB552400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4608 screenB552400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04640_04672 : List CellEndpoint := [
  ⟨4115752,4362507⟩,
  ⟨4115653,4362412⟩,
  ⟨4115553,4362318⟩,
  ⟨4115454,4362224⟩,
  ⟨4115355,4362130⟩,
  ⟨4115255,4362036⟩,
  ⟨4115156,4361941⟩,
  ⟨4115057,4361847⟩,
  ⟨4114958,4361753⟩,
  ⟨4114858,4361659⟩,
  ⟨4114759,4361565⟩,
  ⟨4114660,4361471⟩,
  ⟨4114561,4361377⟩,
  ⟨4114462,4361283⟩,
  ⟨4114363,4361189⟩,
  ⟨4114263,4361095⟩,
  ⟨4114164,4361001⟩,
  ⟨4114065,4360907⟩,
  ⟨4113966,4360813⟩,
  ⟨4113867,4360719⟩,
  ⟨4113768,4360625⟩,
  ⟨4113669,4360531⟩,
  ⟨4113570,4360437⟩,
  ⟨4113471,4360343⟩,
  ⟨4113372,4360250⟩,
  ⟨4113273,4360156⟩,
  ⟨4113174,4360062⟩,
  ⟨4113076,4359968⟩,
  ⟨4112977,4359874⟩,
  ⟨4112878,4359781⟩,
  ⟨4112779,4359687⟩,
  ⟨4112680,4359593⟩
]

theorem screenB552400Block04640_04672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04640 screenB552400Boundary04672 screenB552400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4640 screenB552400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04672_04704 : List CellEndpoint := [
  ⟨4112581,4359499⟩,
  ⟨4112483,4359406⟩,
  ⟨4112384,4359312⟩,
  ⟨4112285,4359218⟩,
  ⟨4112186,4359125⟩,
  ⟨4112088,4359031⟩,
  ⟨4111989,4358938⟩,
  ⟨4111890,4358844⟩,
  ⟨4111792,4358751⟩,
  ⟨4111693,4358657⟩,
  ⟨4111595,4358564⟩,
  ⟨4111496,4358470⟩,
  ⟨4111397,4358377⟩,
  ⟨4111299,4358283⟩,
  ⟨4111200,4358190⟩,
  ⟨4111102,4358096⟩,
  ⟨4111003,4358003⟩,
  ⟨4110905,4357909⟩,
  ⟨4110806,4357816⟩,
  ⟨4110708,4357723⟩,
  ⟨4110610,4357629⟩,
  ⟨4110511,4357536⟩,
  ⟨4110413,4357443⟩,
  ⟨4110315,4357350⟩,
  ⟨4110216,4357256⟩,
  ⟨4110118,4357163⟩,
  ⟨4110020,4357070⟩,
  ⟨4109921,4356977⟩,
  ⟨4109823,4356883⟩,
  ⟨4109725,4356790⟩,
  ⟨4109627,4356697⟩,
  ⟨4109528,4356604⟩
]

theorem screenB552400Block04672_04704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04672 screenB552400Boundary04704 screenB552400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4672 screenB552400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04704_04736 : List CellEndpoint := [
  ⟨4109430,4356511⟩,
  ⟨4109332,4356418⟩,
  ⟨4109234,4356325⟩,
  ⟨4109136,4356232⟩,
  ⟨4109038,4356139⟩,
  ⟨4108940,4356046⟩,
  ⟨4108841,4355953⟩,
  ⟨4108743,4355860⟩,
  ⟨4108645,4355767⟩,
  ⟨4108547,4355674⟩,
  ⟨4108449,4355581⟩,
  ⟨4108351,4355488⟩,
  ⟨4108253,4355395⟩,
  ⟨4108155,4355302⟩,
  ⟨4108058,4355209⟩,
  ⟨4107960,4355116⟩,
  ⟨4107862,4355023⟩,
  ⟨4107764,4354931⟩,
  ⟨4107666,4354838⟩,
  ⟨4107568,4354745⟩,
  ⟨4107470,4354652⟩,
  ⟨4107373,4354560⟩,
  ⟨4107275,4354467⟩,
  ⟨4107177,4354374⟩,
  ⟨4107079,4354281⟩,
  ⟨4106982,4354189⟩,
  ⟨4106884,4354096⟩,
  ⟨4106786,4354004⟩,
  ⟨4106689,4353911⟩,
  ⟨4106591,4353818⟩,
  ⟨4106493,4353726⟩,
  ⟨4106396,4353633⟩
]

theorem screenB552400Block04704_04736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04704 screenB552400Boundary04736 screenB552400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4704 screenB552400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04736_04768 : List CellEndpoint := [
  ⟨4106298,4353541⟩,
  ⟨4106201,4353448⟩,
  ⟨4106103,4353356⟩,
  ⟨4106005,4353263⟩,
  ⟨4105908,4353171⟩,
  ⟨4105810,4353078⟩,
  ⟨4105713,4352986⟩,
  ⟨4105615,4352893⟩,
  ⟨4105518,4352801⟩,
  ⟨4105421,4352709⟩,
  ⟨4105323,4352616⟩,
  ⟨4105226,4352524⟩,
  ⟨4105128,4352431⟩,
  ⟨4105031,4352339⟩,
  ⟨4104934,4352247⟩,
  ⟨4104836,4352155⟩,
  ⟨4104739,4352062⟩,
  ⟨4104642,4351970⟩,
  ⟨4104545,4351878⟩,
  ⟨4104447,4351786⟩,
  ⟨4104350,4351693⟩,
  ⟨4104253,4351601⟩,
  ⟨4104156,4351509⟩,
  ⟨4104059,4351417⟩,
  ⟨4103961,4351325⟩,
  ⟨4103864,4351233⟩,
  ⟨4103767,4351141⟩,
  ⟨4103670,4351049⟩,
  ⟨4103573,4350957⟩,
  ⟨4103476,4350865⟩,
  ⟨4103379,4350773⟩,
  ⟨4103282,4350681⟩
]

theorem screenB552400Block04736_04768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04736 screenB552400Boundary04768 screenB552400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4736 screenB552400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04768_04800 : List CellEndpoint := [
  ⟨4103185,4350589⟩,
  ⟨4103088,4350497⟩,
  ⟨4102991,4350405⟩,
  ⟨4102894,4350313⟩,
  ⟨4102797,4350221⟩,
  ⟨4102700,4350129⟩,
  ⟨4102603,4350037⟩,
  ⟨4102506,4349945⟩,
  ⟨4102410,4349853⟩,
  ⟨4102313,4349762⟩,
  ⟨4102216,4349670⟩,
  ⟨4102119,4349578⟩,
  ⟨4102022,4349486⟩,
  ⟨4101926,4349394⟩,
  ⟨4101829,4349303⟩,
  ⟨4101732,4349211⟩,
  ⟨4101635,4349119⟩,
  ⟨4101539,4349028⟩,
  ⟨4101442,4348936⟩,
  ⟨4101345,4348844⟩,
  ⟨4101249,4348753⟩,
  ⟨4101152,4348661⟩,
  ⟨4101055,4348569⟩,
  ⟨4100959,4348478⟩,
  ⟨4100862,4348386⟩,
  ⟨4100766,4348295⟩,
  ⟨4100669,4348203⟩,
  ⟨4100573,4348112⟩,
  ⟨4100476,4348020⟩,
  ⟨4100380,4347929⟩,
  ⟨4100283,4347837⟩,
  ⟨4100187,4347746⟩
]

theorem screenB552400Block04768_04800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04768 screenB552400Boundary04800 screenB552400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4768 screenB552400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04800_04832 : List CellEndpoint := [
  ⟨4100090,4347654⟩,
  ⟨4099994,4347563⟩,
  ⟨4099898,4347472⟩,
  ⟨4099801,4347380⟩,
  ⟨4099705,4347289⟩,
  ⟨4099609,4347198⟩,
  ⟨4099512,4347106⟩,
  ⟨4099416,4347015⟩,
  ⟨4099320,4346924⟩,
  ⟨4099223,4346832⟩,
  ⟨4099127,4346741⟩,
  ⟨4099031,4346650⟩,
  ⟨4098935,4346559⟩,
  ⟨4098839,4346468⟩,
  ⟨4098742,4346376⟩,
  ⟨4098646,4346285⟩,
  ⟨4098550,4346194⟩,
  ⟨4098454,4346103⟩,
  ⟨4098358,4346012⟩,
  ⟨4098262,4345921⟩,
  ⟨4098166,4345830⟩,
  ⟨4098070,4345739⟩,
  ⟨4097974,4345648⟩,
  ⟨4097878,4345557⟩,
  ⟨4097782,4345465⟩,
  ⟨4097686,4345375⟩,
  ⟨4097590,4345284⟩,
  ⟨4097494,4345193⟩,
  ⟨4097398,4345102⟩,
  ⟨4097302,4345011⟩,
  ⟨4097206,4344920⟩,
  ⟨4097110,4344829⟩
]

theorem screenB552400Block04800_04832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04800 screenB552400Boundary04832 screenB552400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4800 screenB552400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04832_04864 : List CellEndpoint := [
  ⟨4097014,4344738⟩,
  ⟨4096919,4344647⟩,
  ⟨4096823,4344556⟩,
  ⟨4096727,4344466⟩,
  ⟨4096631,4344375⟩,
  ⟨4096535,4344284⟩,
  ⟨4096440,4344193⟩,
  ⟨4096344,4344102⟩,
  ⟨4096248,4344012⟩,
  ⟨4096153,4343921⟩,
  ⟨4096057,4343830⟩,
  ⟨4095961,4343740⟩,
  ⟨4095866,4343649⟩,
  ⟨4095770,4343558⟩,
  ⟨4095674,4343468⟩,
  ⟨4095579,4343377⟩,
  ⟨4095483,4343286⟩,
  ⟨4095388,4343196⟩,
  ⟨4095292,4343105⟩,
  ⟨4095197,4343015⟩,
  ⟨4095101,4342924⟩,
  ⟨4095006,4342834⟩,
  ⟨4094910,4342743⟩,
  ⟨4094815,4342653⟩,
  ⟨4094719,4342562⟩,
  ⟨4094624,4342472⟩,
  ⟨4094529,4342381⟩,
  ⟨4094433,4342291⟩,
  ⟨4094338,4342201⟩,
  ⟨4094242,4342110⟩,
  ⟨4094147,4342020⟩,
  ⟨4094052,4341929⟩
]

theorem screenB552400Block04832_04864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04832 screenB552400Boundary04864 screenB552400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4832 screenB552400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04864_04896 : List CellEndpoint := [
  ⟨4093957,4341839⟩,
  ⟨4093861,4341749⟩,
  ⟨4093766,4341658⟩,
  ⟨4093671,4341568⟩,
  ⟨4093576,4341478⟩,
  ⟨4093480,4341388⟩,
  ⟨4093385,4341297⟩,
  ⟨4093290,4341207⟩,
  ⟨4093195,4341117⟩,
  ⟨4093100,4341027⟩,
  ⟨4093005,4340937⟩,
  ⟨4092910,4340847⟩,
  ⟨4092815,4340756⟩,
  ⟨4092719,4340666⟩,
  ⟨4092624,4340576⟩,
  ⟨4092529,4340486⟩,
  ⟨4092434,4340396⟩,
  ⟨4092339,4340306⟩,
  ⟨4092244,4340216⟩,
  ⟨4092149,4340126⟩,
  ⟨4092055,4340036⟩,
  ⟨4091960,4339946⟩,
  ⟨4091865,4339856⟩,
  ⟨4091770,4339766⟩,
  ⟨4091675,4339676⟩,
  ⟨4091580,4339586⟩,
  ⟨4091485,4339496⟩,
  ⟨4091390,4339407⟩,
  ⟨4091296,4339317⟩,
  ⟨4091201,4339227⟩,
  ⟨4091106,4339137⟩,
  ⟨4091011,4339047⟩
]

theorem screenB552400Block04864_04896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04864 screenB552400Boundary04896 screenB552400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4864 screenB552400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04896_04928 : List CellEndpoint := [
  ⟨4090917,4338957⟩,
  ⟨4090822,4338868⟩,
  ⟨4090727,4338778⟩,
  ⟨4090633,4338688⟩,
  ⟨4090538,4338598⟩,
  ⟨4090443,4338509⟩,
  ⟨4090349,4338419⟩,
  ⟨4090254,4338329⟩,
  ⟨4090160,4338240⟩,
  ⟨4090065,4338150⟩,
  ⟨4089970,4338060⟩,
  ⟨4089876,4337971⟩,
  ⟨4089781,4337881⟩,
  ⟨4089687,4337792⟩,
  ⟨4089592,4337702⟩,
  ⟨4089498,4337613⟩,
  ⟨4089403,4337523⟩,
  ⟨4089309,4337433⟩,
  ⟨4089215,4337344⟩,
  ⟨4089120,4337254⟩,
  ⟨4089026,4337165⟩,
  ⟨4088931,4337076⟩,
  ⟨4088837,4336986⟩,
  ⟨4088743,4336897⟩,
  ⟨4088648,4336807⟩,
  ⟨4088554,4336718⟩,
  ⟨4088460,4336629⟩,
  ⟨4088366,4336539⟩,
  ⟨4088271,4336450⟩,
  ⟨4088177,4336361⟩,
  ⟨4088083,4336271⟩,
  ⟨4087989,4336182⟩
]

theorem screenB552400Block04896_04928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04896 screenB552400Boundary04928 screenB552400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4896 screenB552400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04928_04960 : List CellEndpoint := [
  ⟨4087895,4336093⟩,
  ⟨4087800,4336004⟩,
  ⟨4087706,4335914⟩,
  ⟨4087612,4335825⟩,
  ⟨4087518,4335736⟩,
  ⟨4087424,4335647⟩,
  ⟨4087330,4335558⟩,
  ⟨4087236,4335468⟩,
  ⟨4087142,4335379⟩,
  ⟨4087048,4335290⟩,
  ⟨4086954,4335201⟩,
  ⟨4086860,4335112⟩,
  ⟨4086766,4335023⟩,
  ⟨4086672,4334934⟩,
  ⟨4086578,4334845⟩,
  ⟨4086484,4334756⟩,
  ⟨4086390,4334667⟩,
  ⟨4086296,4334578⟩,
  ⟨4086202,4334489⟩,
  ⟨4086109,4334400⟩,
  ⟨4086015,4334311⟩,
  ⟨4085921,4334222⟩,
  ⟨4085827,4334133⟩,
  ⟨4085733,4334044⟩,
  ⟨4085640,4333955⟩,
  ⟨4085546,4333866⟩,
  ⟨4085452,4333778⟩,
  ⟨4085358,4333689⟩,
  ⟨4085265,4333600⟩,
  ⟨4085171,4333511⟩,
  ⟨4085077,4333422⟩,
  ⟨4084984,4333334⟩
]

theorem screenB552400Block04928_04960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04928 screenB552400Boundary04960 screenB552400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4928 screenB552400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04960_04992 : List CellEndpoint := [
  ⟨4084890,4333245⟩,
  ⟨4084796,4333156⟩,
  ⟨4084703,4333068⟩,
  ⟨4084609,4332979⟩,
  ⟨4084516,4332890⟩,
  ⟨4084422,4332801⟩,
  ⟨4084329,4332713⟩,
  ⟨4084235,4332624⟩,
  ⟨4084142,4332536⟩,
  ⟨4084048,4332447⟩,
  ⟨4083955,4332358⟩,
  ⟨4083861,4332270⟩,
  ⟨4083768,4332181⟩,
  ⟨4083674,4332093⟩,
  ⟨4083581,4332004⟩,
  ⟨4083488,4331916⟩,
  ⟨4083394,4331827⟩,
  ⟨4083301,4331739⟩,
  ⟨4083208,4331650⟩,
  ⟨4083114,4331562⟩,
  ⟨4083021,4331474⟩,
  ⟨4082928,4331385⟩,
  ⟨4082834,4331297⟩,
  ⟨4082741,4331208⟩,
  ⟨4082648,4331120⟩,
  ⟨4082555,4331032⟩,
  ⟨4082462,4330943⟩,
  ⟨4082368,4330855⟩,
  ⟨4082275,4330767⟩,
  ⟨4082182,4330678⟩,
  ⟨4082089,4330590⟩,
  ⟨4081996,4330502⟩
]

theorem screenB552400Block04960_04992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04960 screenB552400Boundary04992 screenB552400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4960 screenB552400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04992_05024 : List CellEndpoint := [
  ⟨4081903,4330414⟩,
  ⟨4081810,4330326⟩,
  ⟨4081717,4330237⟩,
  ⟨4081624,4330149⟩,
  ⟨4081531,4330061⟩,
  ⟨4081438,4329973⟩,
  ⟨4081345,4329885⟩,
  ⟨4081252,4329797⟩,
  ⟨4081159,4329709⟩,
  ⟨4081066,4329620⟩,
  ⟨4080973,4329532⟩,
  ⟨4080880,4329444⟩,
  ⟨4080787,4329356⟩,
  ⟨4080694,4329268⟩,
  ⟨4080601,4329180⟩,
  ⟨4080508,4329092⟩,
  ⟨4080416,4329004⟩,
  ⟨4080323,4328916⟩,
  ⟨4080230,4328828⟩,
  ⟨4080137,4328741⟩,
  ⟨4080044,4328653⟩,
  ⟨4079952,4328565⟩,
  ⟨4079859,4328477⟩,
  ⟨4079766,4328389⟩,
  ⟨4079674,4328301⟩,
  ⟨4079581,4328213⟩,
  ⟨4079488,4328126⟩,
  ⟨4079396,4328038⟩,
  ⟨4079303,4327950⟩,
  ⟨4079210,4327862⟩,
  ⟨4079118,4327774⟩,
  ⟨4079025,4327687⟩
]

theorem screenB552400Block04992_05024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04992 screenB552400Boundary05024 screenB552400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4992 screenB552400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05024_05056 : List CellEndpoint := [
  ⟨4078933,4327599⟩,
  ⟨4078840,4327511⟩,
  ⟨4078748,4327424⟩,
  ⟨4078655,4327336⟩,
  ⟨4078563,4327248⟩,
  ⟨4078470,4327161⟩,
  ⟨4078378,4327073⟩,
  ⟨4078285,4326985⟩,
  ⟨4078193,4326898⟩,
  ⟨4078100,4326810⟩,
  ⟨4078008,4326723⟩,
  ⟨4077915,4326635⟩,
  ⟨4077823,4326548⟩,
  ⟨4077731,4326460⟩,
  ⟨4077638,4326373⟩,
  ⟨4077546,4326285⟩,
  ⟨4077454,4326198⟩,
  ⟨4077362,4326110⟩,
  ⟨4077269,4326023⟩,
  ⟨4077177,4325935⟩,
  ⟨4077085,4325848⟩,
  ⟨4076993,4325761⟩,
  ⟨4076900,4325673⟩,
  ⟨4076808,4325586⟩,
  ⟨4076716,4325499⟩,
  ⟨4076624,4325411⟩,
  ⟨4076532,4325324⟩,
  ⟨4076440,4325237⟩,
  ⟨4076348,4325149⟩,
  ⟨4076255,4325062⟩,
  ⟨4076163,4324975⟩,
  ⟨4076071,4324888⟩
]

theorem screenB552400Block05024_05056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05024 screenB552400Boundary05056 screenB552400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5024 screenB552400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05056_05088 : List CellEndpoint := [
  ⟨4075979,4324800⟩,
  ⟨4075887,4324713⟩,
  ⟨4075795,4324626⟩,
  ⟨4075703,4324539⟩,
  ⟨4075611,4324452⟩,
  ⟨4075519,4324365⟩,
  ⟨4075427,4324277⟩,
  ⟨4075336,4324190⟩,
  ⟨4075244,4324103⟩,
  ⟨4075152,4324016⟩,
  ⟨4075060,4323929⟩,
  ⟨4074968,4323842⟩,
  ⟨4074876,4323755⟩,
  ⟨4074784,4323668⟩,
  ⟨4074693,4323581⟩,
  ⟨4074601,4323494⟩,
  ⟨4074509,4323407⟩,
  ⟨4074417,4323320⟩,
  ⟨4074325,4323233⟩,
  ⟨4074234,4323146⟩,
  ⟨4074142,4323059⟩,
  ⟨4074050,4322973⟩,
  ⟨4073959,4322886⟩,
  ⟨4073867,4322799⟩,
  ⟨4073775,4322712⟩,
  ⟨4073684,4322625⟩,
  ⟨4073592,4322538⟩,
  ⟨4073500,4322452⟩,
  ⟨4073409,4322365⟩,
  ⟨4073317,4322278⟩,
  ⟨4073226,4322191⟩,
  ⟨4073134,4322105⟩
]

theorem screenB552400Block05056_05088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05056 screenB552400Boundary05088 screenB552400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5056 screenB552400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows05088_05120 : List CellEndpoint := [
  ⟨4073043,4322018⟩,
  ⟨4072951,4321931⟩,
  ⟨4072860,4321844⟩,
  ⟨4072768,4321758⟩,
  ⟨4072677,4321671⟩,
  ⟨4072585,4321585⟩,
  ⟨4072494,4321498⟩,
  ⟨4072403,4321411⟩,
  ⟨4072311,4321325⟩,
  ⟨4072220,4321238⟩,
  ⟨4072128,4321152⟩,
  ⟨4072037,4321065⟩,
  ⟨4071946,4320978⟩,
  ⟨4071854,4320892⟩,
  ⟨4071763,4320805⟩,
  ⟨4071672,4320719⟩,
  ⟨4071581,4320633⟩,
  ⟨4071489,4320546⟩,
  ⟨4071398,4320460⟩,
  ⟨4071307,4320373⟩,
  ⟨4071216,4320287⟩,
  ⟨4071125,4320200⟩,
  ⟨4071033,4320114⟩,
  ⟨4070942,4320028⟩,
  ⟨4070851,4319941⟩,
  ⟨4070760,4319855⟩,
  ⟨4070669,4319769⟩,
  ⟨4070578,4319682⟩,
  ⟨4070487,4319596⟩,
  ⟨4070396,4319510⟩,
  ⟨4070305,4319424⟩,
  ⟨4070214,4319337⟩
]

theorem screenB552400Block05088_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05088 screenB552400Boundary05120 screenB552400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 5088 screenB552400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04096_04160 : List CellEndpoint := screenB552400Rows04096_04128++screenB552400Rows04128_04160
theorem screenB552400Block04096_04160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary04160 screenB552400Rows04096_04160 :=
  screenB552400Block04096_04128.append screenB552400Block04128_04160

def screenB552400Rows04160_04224 : List CellEndpoint := screenB552400Rows04160_04192++screenB552400Rows04192_04224
theorem screenB552400Block04160_04224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04160 screenB552400Boundary04224 screenB552400Rows04160_04224 :=
  screenB552400Block04160_04192.append screenB552400Block04192_04224

def screenB552400Rows04096_04224 : List CellEndpoint := screenB552400Rows04096_04160++screenB552400Rows04160_04224
theorem screenB552400Block04096_04224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary04224 screenB552400Rows04096_04224 :=
  screenB552400Block04096_04160.append screenB552400Block04160_04224

def screenB552400Rows04224_04288 : List CellEndpoint := screenB552400Rows04224_04256++screenB552400Rows04256_04288
theorem screenB552400Block04224_04288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04224 screenB552400Boundary04288 screenB552400Rows04224_04288 :=
  screenB552400Block04224_04256.append screenB552400Block04256_04288

def screenB552400Rows04288_04352 : List CellEndpoint := screenB552400Rows04288_04320++screenB552400Rows04320_04352
theorem screenB552400Block04288_04352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04288 screenB552400Boundary04352 screenB552400Rows04288_04352 :=
  screenB552400Block04288_04320.append screenB552400Block04320_04352

def screenB552400Rows04224_04352 : List CellEndpoint := screenB552400Rows04224_04288++screenB552400Rows04288_04352
theorem screenB552400Block04224_04352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04224 screenB552400Boundary04352 screenB552400Rows04224_04352 :=
  screenB552400Block04224_04288.append screenB552400Block04288_04352

def screenB552400Rows04096_04352 : List CellEndpoint := screenB552400Rows04096_04224++screenB552400Rows04224_04352
theorem screenB552400Block04096_04352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary04352 screenB552400Rows04096_04352 :=
  screenB552400Block04096_04224.append screenB552400Block04224_04352

def screenB552400Rows04352_04416 : List CellEndpoint := screenB552400Rows04352_04384++screenB552400Rows04384_04416
theorem screenB552400Block04352_04416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04352 screenB552400Boundary04416 screenB552400Rows04352_04416 :=
  screenB552400Block04352_04384.append screenB552400Block04384_04416

def screenB552400Rows04416_04480 : List CellEndpoint := screenB552400Rows04416_04448++screenB552400Rows04448_04480
theorem screenB552400Block04416_04480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04416 screenB552400Boundary04480 screenB552400Rows04416_04480 :=
  screenB552400Block04416_04448.append screenB552400Block04448_04480

def screenB552400Rows04352_04480 : List CellEndpoint := screenB552400Rows04352_04416++screenB552400Rows04416_04480
theorem screenB552400Block04352_04480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04352 screenB552400Boundary04480 screenB552400Rows04352_04480 :=
  screenB552400Block04352_04416.append screenB552400Block04416_04480

def screenB552400Rows04480_04544 : List CellEndpoint := screenB552400Rows04480_04512++screenB552400Rows04512_04544
theorem screenB552400Block04480_04544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04480 screenB552400Boundary04544 screenB552400Rows04480_04544 :=
  screenB552400Block04480_04512.append screenB552400Block04512_04544

def screenB552400Rows04544_04608 : List CellEndpoint := screenB552400Rows04544_04576++screenB552400Rows04576_04608
theorem screenB552400Block04544_04608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04544 screenB552400Boundary04608 screenB552400Rows04544_04608 :=
  screenB552400Block04544_04576.append screenB552400Block04576_04608

def screenB552400Rows04480_04608 : List CellEndpoint := screenB552400Rows04480_04544++screenB552400Rows04544_04608
theorem screenB552400Block04480_04608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04480 screenB552400Boundary04608 screenB552400Rows04480_04608 :=
  screenB552400Block04480_04544.append screenB552400Block04544_04608

def screenB552400Rows04352_04608 : List CellEndpoint := screenB552400Rows04352_04480++screenB552400Rows04480_04608
theorem screenB552400Block04352_04608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04352 screenB552400Boundary04608 screenB552400Rows04352_04608 :=
  screenB552400Block04352_04480.append screenB552400Block04480_04608

def screenB552400Rows04096_04608 : List CellEndpoint := screenB552400Rows04096_04352++screenB552400Rows04352_04608
theorem screenB552400Block04096_04608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary04608 screenB552400Rows04096_04608 :=
  screenB552400Block04096_04352.append screenB552400Block04352_04608

def screenB552400Rows04608_04672 : List CellEndpoint := screenB552400Rows04608_04640++screenB552400Rows04640_04672
theorem screenB552400Block04608_04672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04608 screenB552400Boundary04672 screenB552400Rows04608_04672 :=
  screenB552400Block04608_04640.append screenB552400Block04640_04672

def screenB552400Rows04672_04736 : List CellEndpoint := screenB552400Rows04672_04704++screenB552400Rows04704_04736
theorem screenB552400Block04672_04736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04672 screenB552400Boundary04736 screenB552400Rows04672_04736 :=
  screenB552400Block04672_04704.append screenB552400Block04704_04736

def screenB552400Rows04608_04736 : List CellEndpoint := screenB552400Rows04608_04672++screenB552400Rows04672_04736
theorem screenB552400Block04608_04736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04608 screenB552400Boundary04736 screenB552400Rows04608_04736 :=
  screenB552400Block04608_04672.append screenB552400Block04672_04736

def screenB552400Rows04736_04800 : List CellEndpoint := screenB552400Rows04736_04768++screenB552400Rows04768_04800
theorem screenB552400Block04736_04800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04736 screenB552400Boundary04800 screenB552400Rows04736_04800 :=
  screenB552400Block04736_04768.append screenB552400Block04768_04800

def screenB552400Rows04800_04864 : List CellEndpoint := screenB552400Rows04800_04832++screenB552400Rows04832_04864
theorem screenB552400Block04800_04864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04800 screenB552400Boundary04864 screenB552400Rows04800_04864 :=
  screenB552400Block04800_04832.append screenB552400Block04832_04864

def screenB552400Rows04736_04864 : List CellEndpoint := screenB552400Rows04736_04800++screenB552400Rows04800_04864
theorem screenB552400Block04736_04864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04736 screenB552400Boundary04864 screenB552400Rows04736_04864 :=
  screenB552400Block04736_04800.append screenB552400Block04800_04864

def screenB552400Rows04608_04864 : List CellEndpoint := screenB552400Rows04608_04736++screenB552400Rows04736_04864
theorem screenB552400Block04608_04864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04608 screenB552400Boundary04864 screenB552400Rows04608_04864 :=
  screenB552400Block04608_04736.append screenB552400Block04736_04864

def screenB552400Rows04864_04928 : List CellEndpoint := screenB552400Rows04864_04896++screenB552400Rows04896_04928
theorem screenB552400Block04864_04928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04864 screenB552400Boundary04928 screenB552400Rows04864_04928 :=
  screenB552400Block04864_04896.append screenB552400Block04896_04928

def screenB552400Rows04928_04992 : List CellEndpoint := screenB552400Rows04928_04960++screenB552400Rows04960_04992
theorem screenB552400Block04928_04992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04928 screenB552400Boundary04992 screenB552400Rows04928_04992 :=
  screenB552400Block04928_04960.append screenB552400Block04960_04992

def screenB552400Rows04864_04992 : List CellEndpoint := screenB552400Rows04864_04928++screenB552400Rows04928_04992
theorem screenB552400Block04864_04992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04864 screenB552400Boundary04992 screenB552400Rows04864_04992 :=
  screenB552400Block04864_04928.append screenB552400Block04928_04992

def screenB552400Rows04992_05056 : List CellEndpoint := screenB552400Rows04992_05024++screenB552400Rows05024_05056
theorem screenB552400Block04992_05056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04992 screenB552400Boundary05056 screenB552400Rows04992_05056 :=
  screenB552400Block04992_05024.append screenB552400Block05024_05056

def screenB552400Rows05056_05120 : List CellEndpoint := screenB552400Rows05056_05088++screenB552400Rows05088_05120
theorem screenB552400Block05056_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary05056 screenB552400Boundary05120 screenB552400Rows05056_05120 :=
  screenB552400Block05056_05088.append screenB552400Block05088_05120

def screenB552400Rows04992_05120 : List CellEndpoint := screenB552400Rows04992_05056++screenB552400Rows05056_05120
theorem screenB552400Block04992_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04992 screenB552400Boundary05120 screenB552400Rows04992_05120 :=
  screenB552400Block04992_05056.append screenB552400Block05056_05120

def screenB552400Rows04864_05120 : List CellEndpoint := screenB552400Rows04864_04992++screenB552400Rows04992_05120
theorem screenB552400Block04864_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04864 screenB552400Boundary05120 screenB552400Rows04864_05120 :=
  screenB552400Block04864_04992.append screenB552400Block04992_05120

def screenB552400Rows04608_05120 : List CellEndpoint := screenB552400Rows04608_04864++screenB552400Rows04864_05120
theorem screenB552400Block04608_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04608 screenB552400Boundary05120 screenB552400Rows04608_05120 :=
  screenB552400Block04608_04864.append screenB552400Block04864_05120

def screenB552400Rows04096_05120 : List CellEndpoint := screenB552400Rows04096_04608++screenB552400Rows04608_05120
theorem screenB552400Block04096_05120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary05120 screenB552400Rows04096_05120 :=
  screenB552400Block04096_04608.append screenB552400Block04608_05120

end V8.RealModel.ScreenGrid
