import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows04096_04128 : List CellEndpoint := [
  ⟨4186095,4429275⟩,
  ⟨4185984,4429170⟩,
  ⟨4185873,4429065⟩,
  ⟨4185762,4428960⟩,
  ⟨4185652,4428854⟩,
  ⟨4185541,4428749⟩,
  ⟨4185430,4428644⟩,
  ⟨4185320,4428539⟩,
  ⟨4185209,4428434⟩,
  ⟨4185098,4428329⟩,
  ⟨4184988,4428223⟩,
  ⟨4184877,4428118⟩,
  ⟨4184766,4428013⟩,
  ⟨4184656,4427908⟩,
  ⟨4184545,4427803⟩,
  ⟨4184435,4427698⟩,
  ⟨4184324,4427593⟩,
  ⟨4184214,4427488⟩,
  ⟨4184103,4427384⟩,
  ⟨4183993,4427279⟩,
  ⟨4183883,4427174⟩,
  ⟨4183772,4427069⟩,
  ⟨4183662,4426964⟩,
  ⟨4183552,4426859⟩,
  ⟨4183441,4426755⟩,
  ⟨4183331,4426650⟩,
  ⟨4183221,4426545⟩,
  ⟨4183111,4426440⟩,
  ⟨4183000,4426336⟩,
  ⟨4182890,4426231⟩,
  ⟨4182780,4426127⟩,
  ⟨4182670,4426022⟩
]

theorem screenB585100Block04096_04128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary04128 screenB585100Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4096 screenB585100Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04128_04160 : List CellEndpoint := [
  ⟨4182560,4425917⟩,
  ⟨4182450,4425813⟩,
  ⟨4182340,4425708⟩,
  ⟨4182230,4425604⟩,
  ⟨4182120,4425499⟩,
  ⟨4182010,4425395⟩,
  ⟨4181900,4425290⟩,
  ⟨4181790,4425186⟩,
  ⟨4181680,4425081⟩,
  ⟨4181570,4424977⟩,
  ⟨4181460,4424873⟩,
  ⟨4181350,4424768⟩,
  ⟨4181240,4424664⟩,
  ⟨4181131,4424560⟩,
  ⟨4181021,4424456⟩,
  ⟨4180911,4424351⟩,
  ⟨4180801,4424247⟩,
  ⟨4180692,4424143⟩,
  ⟨4180582,4424039⟩,
  ⟨4180472,4423935⟩,
  ⟨4180363,4423830⟩,
  ⟨4180253,4423726⟩,
  ⟨4180144,4423622⟩,
  ⟨4180034,4423518⟩,
  ⟨4179925,4423414⟩,
  ⟨4179815,4423310⟩,
  ⟨4179706,4423206⟩,
  ⟨4179596,4423102⟩,
  ⟨4179487,4422998⟩,
  ⟨4179377,4422894⟩,
  ⟨4179268,4422790⟩,
  ⟨4179159,4422687⟩
]

theorem screenB585100Block04128_04160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04128 screenB585100Boundary04160 screenB585100Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4128 screenB585100Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04160_04192 : List CellEndpoint := [
  ⟨4179049,4422583⟩,
  ⟨4178940,4422479⟩,
  ⟨4178831,4422375⟩,
  ⟨4178721,4422271⟩,
  ⟨4178612,4422168⟩,
  ⟨4178503,4422064⟩,
  ⟨4178394,4421960⟩,
  ⟨4178284,4421856⟩,
  ⟨4178175,4421753⟩,
  ⟨4178066,4421649⟩,
  ⟨4177957,4421546⟩,
  ⟨4177848,4421442⟩,
  ⟨4177739,4421338⟩,
  ⟨4177630,4421235⟩,
  ⟨4177521,4421131⟩,
  ⟨4177412,4421028⟩,
  ⟨4177303,4420924⟩,
  ⟨4177194,4420821⟩,
  ⟨4177085,4420717⟩,
  ⟨4176976,4420614⟩,
  ⟨4176867,4420511⟩,
  ⟨4176759,4420407⟩,
  ⟨4176650,4420304⟩,
  ⟨4176541,4420200⟩,
  ⟨4176432,4420097⟩,
  ⟨4176323,4419994⟩,
  ⟨4176215,4419891⟩,
  ⟨4176106,4419787⟩,
  ⟨4175997,4419684⟩,
  ⟨4175889,4419581⟩,
  ⟨4175780,4419478⟩,
  ⟨4175671,4419375⟩
]

theorem screenB585100Block04160_04192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04160 screenB585100Boundary04192 screenB585100Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4160 screenB585100Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04192_04224 : List CellEndpoint := [
  ⟨4175563,4419272⟩,
  ⟨4175454,4419168⟩,
  ⟨4175346,4419065⟩,
  ⟨4175237,4418962⟩,
  ⟨4175129,4418859⟩,
  ⟨4175020,4418756⟩,
  ⟨4174912,4418653⟩,
  ⟨4174803,4418550⟩,
  ⟨4174695,4418447⟩,
  ⟨4174587,4418344⟩,
  ⟨4174478,4418241⟩,
  ⟨4174370,4418139⟩,
  ⟨4174262,4418036⟩,
  ⟨4174153,4417933⟩,
  ⟨4174045,4417830⟩,
  ⟨4173937,4417727⟩,
  ⟨4173829,4417624⟩,
  ⟨4173720,4417522⟩,
  ⟨4173612,4417419⟩,
  ⟨4173504,4417316⟩,
  ⟨4173396,4417214⟩,
  ⟨4173288,4417111⟩,
  ⟨4173180,4417008⟩,
  ⟨4173072,4416906⟩,
  ⟨4172964,4416803⟩,
  ⟨4172856,4416701⟩,
  ⟨4172748,4416598⟩,
  ⟨4172640,4416495⟩,
  ⟨4172532,4416393⟩,
  ⟨4172424,4416290⟩,
  ⟨4172316,4416188⟩,
  ⟨4172208,4416086⟩
]

theorem screenB585100Block04192_04224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04192 screenB585100Boundary04224 screenB585100Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4192 screenB585100Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04224_04256 : List CellEndpoint := [
  ⟨4172100,4415983⟩,
  ⟨4171993,4415881⟩,
  ⟨4171885,4415778⟩,
  ⟨4171777,4415676⟩,
  ⟨4171669,4415574⟩,
  ⟨4171561,4415471⟩,
  ⟨4171454,4415369⟩,
  ⟨4171346,4415267⟩,
  ⟨4171238,4415165⟩,
  ⟨4171131,4415062⟩,
  ⟨4171023,4414960⟩,
  ⟨4170916,4414858⟩,
  ⟨4170808,4414756⟩,
  ⟨4170700,4414654⟩,
  ⟨4170593,4414552⟩,
  ⟨4170485,4414450⟩,
  ⟨4170378,4414347⟩,
  ⟨4170270,4414245⟩,
  ⟨4170163,4414143⟩,
  ⟨4170056,4414041⟩,
  ⟨4169948,4413939⟩,
  ⟨4169841,4413837⟩,
  ⟨4169734,4413736⟩,
  ⟨4169626,4413634⟩,
  ⟨4169519,4413532⟩,
  ⟨4169412,4413430⟩,
  ⟨4169304,4413328⟩,
  ⟨4169197,4413226⟩,
  ⟨4169090,4413124⟩,
  ⟨4168983,4413023⟩,
  ⟨4168876,4412921⟩,
  ⟨4168768,4412819⟩
]

theorem screenB585100Block04224_04256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04224 screenB585100Boundary04256 screenB585100Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4224 screenB585100Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04256_04288 : List CellEndpoint := [
  ⟨4168661,4412717⟩,
  ⟨4168554,4412616⟩,
  ⟨4168447,4412514⟩,
  ⟨4168340,4412412⟩,
  ⟨4168233,4412311⟩,
  ⟨4168126,4412209⟩,
  ⟨4168019,4412108⟩,
  ⟨4167912,4412006⟩,
  ⟨4167805,4411904⟩,
  ⟨4167698,4411803⟩,
  ⟨4167591,4411701⟩,
  ⟨4167485,4411600⟩,
  ⟨4167378,4411499⟩,
  ⟨4167271,4411397⟩,
  ⟨4167164,4411296⟩,
  ⟨4167057,4411194⟩,
  ⟨4166951,4411093⟩,
  ⟨4166844,4410992⟩,
  ⟨4166737,4410890⟩,
  ⟨4166631,4410789⟩,
  ⟨4166524,4410688⟩,
  ⟨4166417,4410586⟩,
  ⟨4166311,4410485⟩,
  ⟨4166204,4410384⟩,
  ⟨4166097,4410283⟩,
  ⟨4165991,4410182⟩,
  ⟨4165884,4410080⟩,
  ⟨4165778,4409979⟩,
  ⟨4165671,4409878⟩,
  ⟨4165565,4409777⟩,
  ⟨4165458,4409676⟩,
  ⟨4165352,4409575⟩
]

theorem screenB585100Block04256_04288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04256 screenB585100Boundary04288 screenB585100Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4256 screenB585100Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04288_04320 : List CellEndpoint := [
  ⟨4165246,4409474⟩,
  ⟨4165139,4409373⟩,
  ⟨4165033,4409272⟩,
  ⟨4164927,4409171⟩,
  ⟨4164820,4409070⟩,
  ⟨4164714,4408969⟩,
  ⟨4164608,4408868⟩,
  ⟨4164502,4408767⟩,
  ⟨4164395,4408667⟩,
  ⟨4164289,4408566⟩,
  ⟨4164183,4408465⟩,
  ⟨4164077,4408364⟩,
  ⟨4163971,4408263⟩,
  ⟨4163865,4408163⟩,
  ⟨4163758,4408062⟩,
  ⟨4163652,4407961⟩,
  ⟨4163546,4407860⟩,
  ⟨4163440,4407760⟩,
  ⟨4163334,4407659⟩,
  ⟨4163228,4407559⟩,
  ⟨4163122,4407458⟩,
  ⟨4163017,4407357⟩,
  ⟨4162911,4407257⟩,
  ⟨4162805,4407156⟩,
  ⟨4162699,4407056⟩,
  ⟨4162593,4406955⟩,
  ⟨4162487,4406855⟩,
  ⟨4162381,4406754⟩,
  ⟨4162276,4406654⟩,
  ⟨4162170,4406554⟩,
  ⟨4162064,4406453⟩,
  ⟨4161958,4406353⟩
]

theorem screenB585100Block04288_04320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04288 screenB585100Boundary04320 screenB585100Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4288 screenB585100Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04320_04352 : List CellEndpoint := [
  ⟨4161853,4406252⟩,
  ⟨4161747,4406152⟩,
  ⟨4161641,4406052⟩,
  ⟨4161536,4405952⟩,
  ⟨4161430,4405851⟩,
  ⟨4161325,4405751⟩,
  ⟨4161219,4405651⟩,
  ⟨4161114,4405551⟩,
  ⟨4161008,4405450⟩,
  ⟨4160903,4405350⟩,
  ⟨4160797,4405250⟩,
  ⟨4160692,4405150⟩,
  ⟨4160586,4405050⟩,
  ⟨4160481,4404950⟩,
  ⟨4160375,4404850⟩,
  ⟨4160270,4404750⟩,
  ⟨4160165,4404650⟩,
  ⟨4160059,4404550⟩,
  ⟨4159954,4404450⟩,
  ⟨4159849,4404350⟩,
  ⟨4159744,4404250⟩,
  ⟨4159638,4404150⟩,
  ⟨4159533,4404050⟩,
  ⟨4159428,4403950⟩,
  ⟨4159323,4403851⟩,
  ⟨4159218,4403751⟩,
  ⟨4159113,4403651⟩,
  ⟨4159008,4403551⟩,
  ⟨4158902,4403451⟩,
  ⟨4158797,4403352⟩,
  ⟨4158692,4403252⟩,
  ⟨4158587,4403152⟩
]

theorem screenB585100Block04320_04352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04320 screenB585100Boundary04352 screenB585100Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4320 screenB585100Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04352_04384 : List CellEndpoint := [
  ⟨4158482,4403053⟩,
  ⟨4158377,4402953⟩,
  ⟨4158273,4402853⟩,
  ⟨4158168,4402754⟩,
  ⟨4158063,4402654⟩,
  ⟨4157958,4402554⟩,
  ⟨4157853,4402455⟩,
  ⟨4157748,4402355⟩,
  ⟨4157643,4402256⟩,
  ⟨4157539,4402156⟩,
  ⟨4157434,4402057⟩,
  ⟨4157329,4401958⟩,
  ⟨4157224,4401858⟩,
  ⟨4157120,4401759⟩,
  ⟨4157015,4401659⟩,
  ⟨4156910,4401560⟩,
  ⟨4156806,4401461⟩,
  ⟨4156701,4401361⟩,
  ⟨4156596,4401262⟩,
  ⟨4156492,4401163⟩,
  ⟨4156387,4401063⟩,
  ⟨4156283,4400964⟩,
  ⟨4156178,4400865⟩,
  ⟨4156074,4400766⟩,
  ⟨4155969,4400667⟩,
  ⟨4155865,4400567⟩,
  ⟨4155760,4400468⟩,
  ⟨4155656,4400369⟩,
  ⟨4155552,4400270⟩,
  ⟨4155447,4400171⟩,
  ⟨4155343,4400072⟩,
  ⟨4155239,4399973⟩
]

theorem screenB585100Block04352_04384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04352 screenB585100Boundary04384 screenB585100Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4352 screenB585100Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04384_04416 : List CellEndpoint := [
  ⟨4155134,4399874⟩,
  ⟨4155030,4399775⟩,
  ⟨4154926,4399676⟩,
  ⟨4154822,4399577⟩,
  ⟨4154717,4399478⟩,
  ⟨4154613,4399379⟩,
  ⟨4154509,4399280⟩,
  ⟨4154405,4399181⟩,
  ⟨4154301,4399083⟩,
  ⟨4154197,4398984⟩,
  ⟨4154093,4398885⟩,
  ⟨4153988,4398786⟩,
  ⟨4153884,4398687⟩,
  ⟨4153780,4398589⟩,
  ⟨4153676,4398490⟩,
  ⟨4153572,4398391⟩,
  ⟨4153469,4398293⟩,
  ⟨4153365,4398194⟩,
  ⟨4153261,4398095⟩,
  ⟨4153157,4397997⟩,
  ⟨4153053,4397898⟩,
  ⟨4152949,4397800⟩,
  ⟨4152845,4397701⟩,
  ⟨4152741,4397602⟩,
  ⟨4152638,4397504⟩,
  ⟨4152534,4397405⟩,
  ⟨4152430,4397307⟩,
  ⟨4152326,4397208⟩,
  ⟨4152223,4397110⟩,
  ⟨4152119,4397012⟩,
  ⟨4152015,4396913⟩,
  ⟨4151912,4396815⟩
]

theorem screenB585100Block04384_04416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04384 screenB585100Boundary04416 screenB585100Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4384 screenB585100Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04416_04448 : List CellEndpoint := [
  ⟨4151808,4396716⟩,
  ⟨4151705,4396618⟩,
  ⟨4151601,4396520⟩,
  ⟨4151497,4396422⟩,
  ⟨4151394,4396323⟩,
  ⟨4151290,4396225⟩,
  ⟨4151187,4396127⟩,
  ⟨4151083,4396029⟩,
  ⟨4150980,4395930⟩,
  ⟨4150877,4395832⟩,
  ⟨4150773,4395734⟩,
  ⟨4150670,4395636⟩,
  ⟨4150566,4395538⟩,
  ⟨4150463,4395440⟩,
  ⟨4150360,4395342⟩,
  ⟨4150256,4395244⟩,
  ⟨4150153,4395146⟩,
  ⟨4150050,4395048⟩,
  ⟨4149947,4394950⟩,
  ⟨4149843,4394852⟩,
  ⟨4149740,4394754⟩,
  ⟨4149637,4394656⟩,
  ⟨4149534,4394558⟩,
  ⟨4149431,4394460⟩,
  ⟨4149328,4394362⟩,
  ⟨4149225,4394264⟩,
  ⟨4149122,4394166⟩,
  ⟨4149018,4394068⟩,
  ⟨4148915,4393971⟩,
  ⟨4148812,4393873⟩,
  ⟨4148709,4393775⟩,
  ⟨4148606,4393677⟩
]

theorem screenB585100Block04416_04448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04416 screenB585100Boundary04448 screenB585100Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4416 screenB585100Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04448_04480 : List CellEndpoint := [
  ⟨4148504,4393580⟩,
  ⟨4148401,4393482⟩,
  ⟨4148298,4393384⟩,
  ⟨4148195,4393287⟩,
  ⟨4148092,4393189⟩,
  ⟨4147989,4393091⟩,
  ⟨4147886,4392994⟩,
  ⟨4147784,4392896⟩,
  ⟨4147681,4392799⟩,
  ⟨4147578,4392701⟩,
  ⟨4147475,4392604⟩,
  ⟨4147373,4392506⟩,
  ⟨4147270,4392409⟩,
  ⟨4147167,4392311⟩,
  ⟨4147064,4392214⟩,
  ⟨4146962,4392116⟩,
  ⟨4146859,4392019⟩,
  ⟨4146757,4391922⟩,
  ⟨4146654,4391824⟩,
  ⟨4146552,4391727⟩,
  ⟨4146449,4391630⟩,
  ⟨4146346,4391532⟩,
  ⟨4146244,4391435⟩,
  ⟨4146142,4391338⟩,
  ⟨4146039,4391241⟩,
  ⟨4145937,4391143⟩,
  ⟨4145834,4391046⟩,
  ⟨4145732,4390949⟩,
  ⟨4145630,4390852⟩,
  ⟨4145527,4390755⟩,
  ⟨4145425,4390658⟩,
  ⟨4145323,4390560⟩
]

theorem screenB585100Block04448_04480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04448 screenB585100Boundary04480 screenB585100Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4448 screenB585100Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04480_04512 : List CellEndpoint := [
  ⟨4145220,4390463⟩,
  ⟨4145118,4390366⟩,
  ⟨4145016,4390269⟩,
  ⟨4144914,4390172⟩,
  ⟨4144811,4390075⟩,
  ⟨4144709,4389978⟩,
  ⟨4144607,4389881⟩,
  ⟨4144505,4389784⟩,
  ⟨4144403,4389687⟩,
  ⟨4144301,4389591⟩,
  ⟨4144199,4389494⟩,
  ⟨4144096,4389397⟩,
  ⟨4143994,4389300⟩,
  ⟨4143892,4389203⟩,
  ⟨4143790,4389106⟩,
  ⟨4143688,4389010⟩,
  ⟨4143587,4388913⟩,
  ⟨4143485,4388816⟩,
  ⟨4143383,4388719⟩,
  ⟨4143281,4388623⟩,
  ⟨4143179,4388526⟩,
  ⟨4143077,4388429⟩,
  ⟨4142975,4388333⟩,
  ⟨4142873,4388236⟩,
  ⟨4142772,4388139⟩,
  ⟨4142670,4388043⟩,
  ⟨4142568,4387946⟩,
  ⟨4142466,4387850⟩,
  ⟨4142365,4387753⟩,
  ⟨4142263,4387657⟩,
  ⟨4142161,4387560⟩,
  ⟨4142060,4387464⟩
]

theorem screenB585100Block04480_04512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04480 screenB585100Boundary04512 screenB585100Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4480 screenB585100Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04512_04544 : List CellEndpoint := [
  ⟨4141958,4387367⟩,
  ⟨4141856,4387271⟩,
  ⟨4141755,4387174⟩,
  ⟨4141653,4387078⟩,
  ⟨4141552,4386982⟩,
  ⟨4141450,4386885⟩,
  ⟨4141349,4386789⟩,
  ⟨4141247,4386693⟩,
  ⟨4141146,4386596⟩,
  ⟨4141044,4386500⟩,
  ⟨4140943,4386404⟩,
  ⟨4140841,4386308⟩,
  ⟨4140740,4386211⟩,
  ⟨4140639,4386115⟩,
  ⟨4140537,4386019⟩,
  ⟨4140436,4385923⟩,
  ⟨4140335,4385827⟩,
  ⟨4140233,4385731⟩,
  ⟨4140132,4385634⟩,
  ⟨4140031,4385538⟩,
  ⟨4139930,4385442⟩,
  ⟨4139828,4385346⟩,
  ⟨4139727,4385250⟩,
  ⟨4139626,4385154⟩,
  ⟨4139525,4385058⟩,
  ⟨4139424,4384962⟩,
  ⟨4139323,4384866⟩,
  ⟨4139222,4384770⟩,
  ⟨4139121,4384674⟩,
  ⟨4139019,4384579⟩,
  ⟨4138918,4384483⟩,
  ⟨4138817,4384387⟩
]

theorem screenB585100Block04512_04544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04512 screenB585100Boundary04544 screenB585100Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4512 screenB585100Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04544_04576 : List CellEndpoint := [
  ⟨4138716,4384291⟩,
  ⟨4138616,4384195⟩,
  ⟨4138515,4384099⟩,
  ⟨4138414,4384004⟩,
  ⟨4138313,4383908⟩,
  ⟨4138212,4383812⟩,
  ⟨4138111,4383716⟩,
  ⟨4138010,4383621⟩,
  ⟨4137909,4383525⟩,
  ⟨4137808,4383429⟩,
  ⟨4137708,4383334⟩,
  ⟨4137607,4383238⟩,
  ⟨4137506,4383142⟩,
  ⟨4137405,4383047⟩,
  ⟨4137305,4382951⟩,
  ⟨4137204,4382856⟩,
  ⟨4137103,4382760⟩,
  ⟨4137003,4382665⟩,
  ⟨4136902,4382569⟩,
  ⟨4136802,4382474⟩,
  ⟨4136701,4382378⟩,
  ⟨4136600,4382283⟩,
  ⟨4136500,4382187⟩,
  ⟨4136399,4382092⟩,
  ⟨4136299,4381997⟩,
  ⟨4136198,4381901⟩,
  ⟨4136098,4381806⟩,
  ⟨4135997,4381711⟩,
  ⟨4135897,4381615⟩,
  ⟨4135797,4381520⟩,
  ⟨4135696,4381425⟩,
  ⟨4135596,4381330⟩
]

theorem screenB585100Block04544_04576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04544 screenB585100Boundary04576 screenB585100Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4544 screenB585100Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04576_04608 : List CellEndpoint := [
  ⟨4135495,4381234⟩,
  ⟨4135395,4381139⟩,
  ⟨4135295,4381044⟩,
  ⟨4135194,4380949⟩,
  ⟨4135094,4380854⟩,
  ⟨4134994,4380759⟩,
  ⟨4134894,4380663⟩,
  ⟨4134793,4380568⟩,
  ⟨4134693,4380473⟩,
  ⟨4134593,4380378⟩,
  ⟨4134493,4380283⟩,
  ⟨4134393,4380188⟩,
  ⟨4134293,4380093⟩,
  ⟨4134193,4379998⟩,
  ⟨4134093,4379903⟩,
  ⟨4133992,4379808⟩,
  ⟨4133892,4379713⟩,
  ⟨4133792,4379618⟩,
  ⟨4133692,4379524⟩,
  ⟨4133592,4379429⟩,
  ⟨4133492,4379334⟩,
  ⟨4133393,4379239⟩,
  ⟨4133293,4379144⟩,
  ⟨4133193,4379049⟩,
  ⟨4133093,4378955⟩,
  ⟨4132993,4378860⟩,
  ⟨4132893,4378765⟩,
  ⟨4132793,4378670⟩,
  ⟨4132694,4378576⟩,
  ⟨4132594,4378481⟩,
  ⟨4132494,4378386⟩,
  ⟨4132394,4378292⟩
]

theorem screenB585100Block04576_04608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04576 screenB585100Boundary04608 screenB585100Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4576 screenB585100Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04608_04640 : List CellEndpoint := [
  ⟨4132295,4378197⟩,
  ⟨4132195,4378103⟩,
  ⟨4132095,4378008⟩,
  ⟨4131995,4377913⟩,
  ⟨4131896,4377819⟩,
  ⟨4131796,4377724⟩,
  ⟨4131697,4377630⟩,
  ⟨4131597,4377535⟩,
  ⟨4131497,4377441⟩,
  ⟨4131398,4377346⟩,
  ⟨4131298,4377252⟩,
  ⟨4131199,4377158⟩,
  ⟨4131099,4377063⟩,
  ⟨4131000,4376969⟩,
  ⟨4130900,4376874⟩,
  ⟨4130801,4376780⟩,
  ⟨4130702,4376686⟩,
  ⟨4130602,4376591⟩,
  ⟨4130503,4376497⟩,
  ⟨4130403,4376403⟩,
  ⟨4130304,4376309⟩,
  ⟨4130205,4376214⟩,
  ⟨4130105,4376120⟩,
  ⟨4130006,4376026⟩,
  ⟨4129907,4375932⟩,
  ⟨4129808,4375838⟩,
  ⟨4129708,4375743⟩,
  ⟨4129609,4375649⟩,
  ⟨4129510,4375555⟩,
  ⟨4129411,4375461⟩,
  ⟨4129312,4375367⟩,
  ⟨4129213,4375273⟩
]

theorem screenB585100Block04608_04640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04608 screenB585100Boundary04640 screenB585100Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4608 screenB585100Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04640_04672 : List CellEndpoint := [
  ⟨4129114,4375179⟩,
  ⟨4129014,4375085⟩,
  ⟨4128915,4374991⟩,
  ⟨4128816,4374897⟩,
  ⟨4128717,4374803⟩,
  ⟨4128618,4374709⟩,
  ⟨4128519,4374615⟩,
  ⟨4128420,4374521⟩,
  ⟨4128321,4374427⟩,
  ⟨4128222,4374334⟩,
  ⟨4128123,4374240⟩,
  ⟨4128025,4374146⟩,
  ⟨4127926,4374052⟩,
  ⟨4127827,4373958⟩,
  ⟨4127728,4373864⟩,
  ⟨4127629,4373771⟩,
  ⟨4127530,4373677⟩,
  ⟨4127432,4373583⟩,
  ⟨4127333,4373490⟩,
  ⟨4127234,4373396⟩,
  ⟨4127135,4373302⟩,
  ⟨4127037,4373209⟩,
  ⟨4126938,4373115⟩,
  ⟨4126839,4373021⟩,
  ⟨4126741,4372928⟩,
  ⟨4126642,4372834⟩,
  ⟨4126543,4372741⟩,
  ⟨4126445,4372647⟩,
  ⟨4126346,4372554⟩,
  ⟨4126248,4372460⟩,
  ⟨4126149,4372367⟩,
  ⟨4126051,4372273⟩
]

theorem screenB585100Block04640_04672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04640 screenB585100Boundary04672 screenB585100Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4640 screenB585100Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04672_04704 : List CellEndpoint := [
  ⟨4125952,4372180⟩,
  ⟨4125854,4372086⟩,
  ⟨4125755,4371993⟩,
  ⟨4125657,4371899⟩,
  ⟨4125558,4371806⟩,
  ⟨4125460,4371713⟩,
  ⟨4125362,4371619⟩,
  ⟨4125263,4371526⟩,
  ⟨4125165,4371433⟩,
  ⟨4125067,4371340⟩,
  ⟨4124968,4371246⟩,
  ⟨4124870,4371153⟩,
  ⟨4124772,4371060⟩,
  ⟨4124673,4370967⟩,
  ⟨4124575,4370873⟩,
  ⟨4124477,4370780⟩,
  ⟨4124379,4370687⟩,
  ⟨4124281,4370594⟩,
  ⟨4124182,4370501⟩,
  ⟨4124084,4370408⟩,
  ⟨4123986,4370315⟩,
  ⟨4123888,4370222⟩,
  ⟨4123790,4370129⟩,
  ⟨4123692,4370035⟩,
  ⟨4123594,4369942⟩,
  ⟨4123496,4369849⟩,
  ⟨4123398,4369756⟩,
  ⟨4123300,4369664⟩,
  ⟨4123202,4369571⟩,
  ⟨4123104,4369478⟩,
  ⟨4123006,4369385⟩,
  ⟨4122908,4369292⟩
]

theorem screenB585100Block04672_04704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04672 screenB585100Boundary04704 screenB585100Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4672 screenB585100Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04704_04736 : List CellEndpoint := [
  ⟨4122810,4369199⟩,
  ⟨4122712,4369106⟩,
  ⟨4122614,4369013⟩,
  ⟨4122517,4368921⟩,
  ⟨4122419,4368828⟩,
  ⟨4122321,4368735⟩,
  ⟨4122223,4368642⟩,
  ⟨4122125,4368549⟩,
  ⟨4122028,4368457⟩,
  ⟨4121930,4368364⟩,
  ⟨4121832,4368271⟩,
  ⟨4121735,4368179⟩,
  ⟨4121637,4368086⟩,
  ⟨4121539,4367993⟩,
  ⟨4121442,4367901⟩,
  ⟨4121344,4367808⟩,
  ⟨4121246,4367716⟩,
  ⟨4121149,4367623⟩,
  ⟨4121051,4367530⟩,
  ⟨4120954,4367438⟩,
  ⟨4120856,4367345⟩,
  ⟨4120759,4367253⟩,
  ⟨4120661,4367160⟩,
  ⟨4120564,4367068⟩,
  ⟨4120466,4366976⟩,
  ⟨4120369,4366883⟩,
  ⟨4120271,4366791⟩,
  ⟨4120174,4366698⟩,
  ⟨4120077,4366606⟩,
  ⟨4119979,4366514⟩,
  ⟨4119882,4366421⟩,
  ⟨4119785,4366329⟩
]

theorem screenB585100Block04704_04736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04704 screenB585100Boundary04736 screenB585100Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4704 screenB585100Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04736_04768 : List CellEndpoint := [
  ⟨4119687,4366237⟩,
  ⟨4119590,4366144⟩,
  ⟨4119493,4366052⟩,
  ⟨4119396,4365960⟩,
  ⟨4119298,4365868⟩,
  ⟨4119201,4365775⟩,
  ⟨4119104,4365683⟩,
  ⟨4119007,4365591⟩,
  ⟨4118910,4365499⟩,
  ⟨4118813,4365407⟩,
  ⟨4118715,4365315⟩,
  ⟨4118618,4365223⟩,
  ⟨4118521,4365131⟩,
  ⟨4118424,4365038⟩,
  ⟨4118327,4364946⟩,
  ⟨4118230,4364854⟩,
  ⟨4118133,4364762⟩,
  ⟨4118036,4364670⟩,
  ⟨4117939,4364578⟩,
  ⟨4117842,4364486⟩,
  ⟨4117745,4364394⟩,
  ⟨4117648,4364303⟩,
  ⟨4117551,4364211⟩,
  ⟨4117455,4364119⟩,
  ⟨4117358,4364027⟩,
  ⟨4117261,4363935⟩,
  ⟨4117164,4363843⟩,
  ⟨4117067,4363751⟩,
  ⟨4116970,4363660⟩,
  ⟨4116874,4363568⟩,
  ⟨4116777,4363476⟩,
  ⟨4116680,4363384⟩
]

theorem screenB585100Block04736_04768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04736 screenB585100Boundary04768 screenB585100Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4736 screenB585100Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04768_04800 : List CellEndpoint := [
  ⟨4116583,4363293⟩,
  ⟨4116487,4363201⟩,
  ⟨4116390,4363109⟩,
  ⟨4116293,4363017⟩,
  ⟨4116197,4362926⟩,
  ⟨4116100,4362834⟩,
  ⟨4116004,4362742⟩,
  ⟨4115907,4362651⟩,
  ⟨4115810,4362559⟩,
  ⟨4115714,4362468⟩,
  ⟨4115617,4362376⟩,
  ⟨4115521,4362285⟩,
  ⟨4115424,4362193⟩,
  ⟨4115328,4362102⟩,
  ⟨4115231,4362010⟩,
  ⟨4115135,4361919⟩,
  ⟨4115039,4361827⟩,
  ⟨4114942,4361736⟩,
  ⟨4114846,4361644⟩,
  ⟨4114749,4361553⟩,
  ⟨4114653,4361462⟩,
  ⟨4114557,4361370⟩,
  ⟨4114460,4361279⟩,
  ⟨4114364,4361187⟩,
  ⟨4114268,4361096⟩,
  ⟨4114172,4361005⟩,
  ⟨4114075,4360914⟩,
  ⟨4113979,4360822⟩,
  ⟨4113883,4360731⟩,
  ⟨4113787,4360640⟩,
  ⟨4113690,4360549⟩,
  ⟨4113594,4360457⟩
]

theorem screenB585100Block04768_04800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04768 screenB585100Boundary04800 screenB585100Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4768 screenB585100Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04800_04832 : List CellEndpoint := [
  ⟨4113498,4360366⟩,
  ⟨4113402,4360275⟩,
  ⟨4113306,4360184⟩,
  ⟨4113210,4360093⟩,
  ⟨4113114,4360002⟩,
  ⟨4113018,4359911⟩,
  ⟨4112922,4359820⟩,
  ⟨4112826,4359728⟩,
  ⟨4112730,4359637⟩,
  ⟨4112634,4359546⟩,
  ⟨4112538,4359455⟩,
  ⟨4112442,4359364⟩,
  ⟨4112346,4359273⟩,
  ⟨4112250,4359182⟩,
  ⟨4112154,4359092⟩,
  ⟨4112058,4359001⟩,
  ⟨4111962,4358910⟩,
  ⟨4111867,4358819⟩,
  ⟨4111771,4358728⟩,
  ⟨4111675,4358637⟩,
  ⟨4111579,4358546⟩,
  ⟨4111483,4358455⟩,
  ⟨4111388,4358365⟩,
  ⟨4111292,4358274⟩,
  ⟨4111196,4358183⟩,
  ⟨4111101,4358092⟩,
  ⟨4111005,4358002⟩,
  ⟨4110909,4357911⟩,
  ⟨4110814,4357820⟩,
  ⟨4110718,4357730⟩,
  ⟨4110622,4357639⟩,
  ⟨4110527,4357548⟩
]

theorem screenB585100Block04800_04832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04800 screenB585100Boundary04832 screenB585100Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4800 screenB585100Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04832_04864 : List CellEndpoint := [
  ⟨4110431,4357458⟩,
  ⟨4110336,4357367⟩,
  ⟨4110240,4357276⟩,
  ⟨4110145,4357186⟩,
  ⟨4110049,4357095⟩,
  ⟨4109954,4357005⟩,
  ⟨4109858,4356914⟩,
  ⟨4109763,4356824⟩,
  ⟨4109667,4356733⟩,
  ⟨4109572,4356643⟩,
  ⟨4109477,4356552⟩,
  ⟨4109381,4356462⟩,
  ⟨4109286,4356371⟩,
  ⟨4109191,4356281⟩,
  ⟨4109095,4356191⟩,
  ⟨4109000,4356100⟩,
  ⟨4108905,4356010⟩,
  ⟨4108809,4355920⟩,
  ⟨4108714,4355829⟩,
  ⟨4108619,4355739⟩,
  ⟨4108524,4355649⟩,
  ⟨4108429,4355558⟩,
  ⟨4108333,4355468⟩,
  ⟨4108238,4355378⟩,
  ⟨4108143,4355288⟩,
  ⟨4108048,4355197⟩,
  ⟨4107953,4355107⟩,
  ⟨4107858,4355017⟩,
  ⟨4107763,4354927⟩,
  ⟨4107668,4354837⟩,
  ⟨4107573,4354747⟩,
  ⟨4107478,4354657⟩
]

theorem screenB585100Block04832_04864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04832 screenB585100Boundary04864 screenB585100Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4832 screenB585100Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04864_04896 : List CellEndpoint := [
  ⟨4107383,4354566⟩,
  ⟨4107288,4354476⟩,
  ⟨4107193,4354386⟩,
  ⟨4107098,4354296⟩,
  ⟨4107003,4354206⟩,
  ⟨4106908,4354116⟩,
  ⟨4106813,4354026⟩,
  ⟨4106718,4353936⟩,
  ⟨4106623,4353846⟩,
  ⟨4106528,4353756⟩,
  ⟨4106434,4353666⟩,
  ⟨4106339,4353577⟩,
  ⟨4106244,4353487⟩,
  ⟨4106149,4353397⟩,
  ⟨4106054,4353307⟩,
  ⟨4105960,4353217⟩,
  ⟨4105865,4353127⟩,
  ⟨4105770,4353037⟩,
  ⟨4105676,4352948⟩,
  ⟨4105581,4352858⟩,
  ⟨4105486,4352768⟩,
  ⟨4105392,4352678⟩,
  ⟨4105297,4352589⟩,
  ⟨4105202,4352499⟩,
  ⟨4105108,4352409⟩,
  ⟨4105013,4352320⟩,
  ⟨4104919,4352230⟩,
  ⟨4104824,4352140⟩,
  ⟨4104730,4352051⟩,
  ⟨4104635,4351961⟩,
  ⟨4104541,4351872⟩,
  ⟨4104446,4351782⟩
]

theorem screenB585100Block04864_04896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04864 screenB585100Boundary04896 screenB585100Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4864 screenB585100Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04896_04928 : List CellEndpoint := [
  ⟨4104352,4351692⟩,
  ⟨4104257,4351603⟩,
  ⟨4104163,4351513⟩,
  ⟨4104069,4351424⟩,
  ⟨4103974,4351334⟩,
  ⟨4103880,4351245⟩,
  ⟨4103786,4351155⟩,
  ⟨4103691,4351066⟩,
  ⟨4103597,4350977⟩,
  ⟨4103503,4350887⟩,
  ⟨4103408,4350798⟩,
  ⟨4103314,4350708⟩,
  ⟨4103220,4350619⟩,
  ⟨4103126,4350530⟩,
  ⟨4103031,4350440⟩,
  ⟨4102937,4350351⟩,
  ⟨4102843,4350262⟩,
  ⟨4102749,4350173⟩,
  ⟨4102655,4350083⟩,
  ⟨4102561,4349994⟩,
  ⟨4102467,4349905⟩,
  ⟨4102373,4349816⟩,
  ⟨4102278,4349726⟩,
  ⟨4102184,4349637⟩,
  ⟨4102090,4349548⟩,
  ⟨4101996,4349459⟩,
  ⟨4101902,4349370⟩,
  ⟨4101808,4349281⟩,
  ⟨4101714,4349192⟩,
  ⟨4101621,4349103⟩,
  ⟨4101527,4349014⟩,
  ⟨4101433,4348924⟩
]

theorem screenB585100Block04896_04928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04896 screenB585100Boundary04928 screenB585100Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4896 screenB585100Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04928_04960 : List CellEndpoint := [
  ⟨4101339,4348835⟩,
  ⟨4101245,4348746⟩,
  ⟨4101151,4348657⟩,
  ⟨4101057,4348568⟩,
  ⟨4100963,4348480⟩,
  ⟨4100870,4348391⟩,
  ⟨4100776,4348302⟩,
  ⟨4100682,4348213⟩,
  ⟨4100588,4348124⟩,
  ⟨4100495,4348035⟩,
  ⟨4100401,4347946⟩,
  ⟨4100307,4347857⟩,
  ⟨4100213,4347768⟩,
  ⟨4100120,4347680⟩,
  ⟨4100026,4347591⟩,
  ⟨4099932,4347502⟩,
  ⟨4099839,4347413⟩,
  ⟨4099745,4347325⟩,
  ⟨4099652,4347236⟩,
  ⟨4099558,4347147⟩,
  ⟨4099465,4347058⟩,
  ⟨4099371,4346970⟩,
  ⟨4099277,4346881⟩,
  ⟨4099184,4346792⟩,
  ⟨4099090,4346704⟩,
  ⟨4098997,4346615⟩,
  ⟨4098904,4346527⟩,
  ⟨4098810,4346438⟩,
  ⟨4098717,4346349⟩,
  ⟨4098623,4346261⟩,
  ⟨4098530,4346172⟩,
  ⟨4098437,4346084⟩
]

theorem screenB585100Block04928_04960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04928 screenB585100Boundary04960 screenB585100Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4928 screenB585100Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04960_04992 : List CellEndpoint := [
  ⟨4098343,4345995⟩,
  ⟨4098250,4345907⟩,
  ⟨4098157,4345818⟩,
  ⟨4098063,4345730⟩,
  ⟨4097970,4345641⟩,
  ⟨4097877,4345553⟩,
  ⟨4097783,4345465⟩,
  ⟨4097690,4345376⟩,
  ⟨4097597,4345288⟩,
  ⟨4097504,4345199⟩,
  ⟨4097411,4345111⟩,
  ⟨4097317,4345023⟩,
  ⟨4097224,4344935⟩,
  ⟨4097131,4344846⟩,
  ⟨4097038,4344758⟩,
  ⟨4096945,4344670⟩,
  ⟨4096852,4344581⟩,
  ⟨4096759,4344493⟩,
  ⟨4096666,4344405⟩,
  ⟨4096573,4344317⟩,
  ⟨4096480,4344229⟩,
  ⟨4096387,4344140⟩,
  ⟨4096294,4344052⟩,
  ⟨4096201,4343964⟩,
  ⟨4096108,4343876⟩,
  ⟨4096015,4343788⟩,
  ⟨4095922,4343700⟩,
  ⟨4095829,4343612⟩,
  ⟨4095736,4343524⟩,
  ⟨4095643,4343436⟩,
  ⟨4095551,4343348⟩,
  ⟨4095458,4343260⟩
]

theorem screenB585100Block04960_04992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04960 screenB585100Boundary04992 screenB585100Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4960 screenB585100Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04992_05024 : List CellEndpoint := [
  ⟨4095365,4343172⟩,
  ⟨4095272,4343084⟩,
  ⟨4095179,4342996⟩,
  ⟨4095087,4342908⟩,
  ⟨4094994,4342820⟩,
  ⟨4094901,4342732⟩,
  ⟨4094808,4342644⟩,
  ⟨4094716,4342556⟩,
  ⟨4094623,4342468⟩,
  ⟨4094530,4342381⟩,
  ⟨4094438,4342293⟩,
  ⟨4094345,4342205⟩,
  ⟨4094252,4342117⟩,
  ⟨4094160,4342029⟩,
  ⟨4094067,4341942⟩,
  ⟨4093975,4341854⟩,
  ⟨4093882,4341766⟩,
  ⟨4093790,4341678⟩,
  ⟨4093697,4341591⟩,
  ⟨4093605,4341503⟩,
  ⟨4093512,4341415⟩,
  ⟨4093420,4341328⟩,
  ⟨4093327,4341240⟩,
  ⟨4093235,4341152⟩,
  ⟨4093142,4341065⟩,
  ⟨4093050,4340977⟩,
  ⟨4092958,4340890⟩,
  ⟨4092865,4340802⟩,
  ⟨4092773,4340714⟩,
  ⟨4092681,4340627⟩,
  ⟨4092588,4340539⟩,
  ⟨4092496,4340452⟩
]

theorem screenB585100Block04992_05024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04992 screenB585100Boundary05024 screenB585100Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4992 screenB585100Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05024_05056 : List CellEndpoint := [
  ⟨4092404,4340364⟩,
  ⟨4092311,4340277⟩,
  ⟨4092219,4340190⟩,
  ⟨4092127,4340102⟩,
  ⟨4092035,4340015⟩,
  ⟨4091943,4339927⟩,
  ⟨4091850,4339840⟩,
  ⟨4091758,4339753⟩,
  ⟨4091666,4339665⟩,
  ⟨4091574,4339578⟩,
  ⟨4091482,4339491⟩,
  ⟨4091390,4339403⟩,
  ⟨4091298,4339316⟩,
  ⟨4091206,4339229⟩,
  ⟨4091114,4339141⟩,
  ⟨4091021,4339054⟩,
  ⟨4090929,4338967⟩,
  ⟨4090837,4338880⟩,
  ⟨4090745,4338793⟩,
  ⟨4090653,4338705⟩,
  ⟨4090562,4338618⟩,
  ⟨4090470,4338531⟩,
  ⟨4090378,4338444⟩,
  ⟨4090286,4338357⟩,
  ⟨4090194,4338270⟩,
  ⟨4090102,4338183⟩,
  ⟨4090010,4338096⟩,
  ⟨4089918,4338008⟩,
  ⟨4089826,4337921⟩,
  ⟨4089735,4337834⟩,
  ⟨4089643,4337747⟩,
  ⟨4089551,4337660⟩
]

theorem screenB585100Block05024_05056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05024 screenB585100Boundary05056 screenB585100Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5024 screenB585100Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05056_05088 : List CellEndpoint := [
  ⟨4089459,4337573⟩,
  ⟨4089368,4337486⟩,
  ⟨4089276,4337400⟩,
  ⟨4089184,4337313⟩,
  ⟨4089092,4337226⟩,
  ⟨4089001,4337139⟩,
  ⟨4088909,4337052⟩,
  ⟨4088818,4336965⟩,
  ⟨4088726,4336878⟩,
  ⟨4088634,4336791⟩,
  ⟨4088543,4336705⟩,
  ⟨4088451,4336618⟩,
  ⟨4088360,4336531⟩,
  ⟨4088268,4336444⟩,
  ⟨4088176,4336357⟩,
  ⟨4088085,4336271⟩,
  ⟨4087993,4336184⟩,
  ⟨4087902,4336097⟩,
  ⟨4087810,4336011⟩,
  ⟨4087719,4335924⟩,
  ⟨4087628,4335837⟩,
  ⟨4087536,4335751⟩,
  ⟨4087445,4335664⟩,
  ⟨4087353,4335577⟩,
  ⟨4087262,4335491⟩,
  ⟨4087171,4335404⟩,
  ⟨4087079,4335317⟩,
  ⟨4086988,4335231⟩,
  ⟨4086897,4335144⟩,
  ⟨4086805,4335058⟩,
  ⟨4086714,4334971⟩,
  ⟨4086623,4334885⟩
]

theorem screenB585100Block05056_05088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05056 screenB585100Boundary05088 screenB585100Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5056 screenB585100Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows05088_05120 : List CellEndpoint := [
  ⟨4086532,4334798⟩,
  ⟨4086440,4334712⟩,
  ⟨4086349,4334625⟩,
  ⟨4086258,4334539⟩,
  ⟨4086167,4334453⟩,
  ⟨4086076,4334366⟩,
  ⟨4085985,4334280⟩,
  ⟨4085893,4334193⟩,
  ⟨4085802,4334107⟩,
  ⟨4085711,4334021⟩,
  ⟨4085620,4333934⟩,
  ⟨4085529,4333848⟩,
  ⟨4085438,4333762⟩,
  ⟨4085347,4333676⟩,
  ⟨4085256,4333589⟩,
  ⟨4085165,4333503⟩,
  ⟨4085074,4333417⟩,
  ⟨4084983,4333331⟩,
  ⟨4084892,4333244⟩,
  ⟨4084801,4333158⟩,
  ⟨4084710,4333072⟩,
  ⟨4084619,4332986⟩,
  ⟨4084528,4332900⟩,
  ⟨4084438,4332814⟩,
  ⟨4084347,4332727⟩,
  ⟨4084256,4332641⟩,
  ⟨4084165,4332555⟩,
  ⟨4084074,4332469⟩,
  ⟨4083983,4332383⟩,
  ⟨4083893,4332297⟩,
  ⟨4083802,4332211⟩,
  ⟨4083711,4332125⟩
]

theorem screenB585100Block05088_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05088 screenB585100Boundary05120 screenB585100Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 5088 screenB585100Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04096_04160 : List CellEndpoint := screenB585100Rows04096_04128++screenB585100Rows04128_04160
theorem screenB585100Block04096_04160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary04160 screenB585100Rows04096_04160 :=
  screenB585100Block04096_04128.append screenB585100Block04128_04160

def screenB585100Rows04160_04224 : List CellEndpoint := screenB585100Rows04160_04192++screenB585100Rows04192_04224
theorem screenB585100Block04160_04224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04160 screenB585100Boundary04224 screenB585100Rows04160_04224 :=
  screenB585100Block04160_04192.append screenB585100Block04192_04224

def screenB585100Rows04096_04224 : List CellEndpoint := screenB585100Rows04096_04160++screenB585100Rows04160_04224
theorem screenB585100Block04096_04224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary04224 screenB585100Rows04096_04224 :=
  screenB585100Block04096_04160.append screenB585100Block04160_04224

def screenB585100Rows04224_04288 : List CellEndpoint := screenB585100Rows04224_04256++screenB585100Rows04256_04288
theorem screenB585100Block04224_04288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04224 screenB585100Boundary04288 screenB585100Rows04224_04288 :=
  screenB585100Block04224_04256.append screenB585100Block04256_04288

def screenB585100Rows04288_04352 : List CellEndpoint := screenB585100Rows04288_04320++screenB585100Rows04320_04352
theorem screenB585100Block04288_04352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04288 screenB585100Boundary04352 screenB585100Rows04288_04352 :=
  screenB585100Block04288_04320.append screenB585100Block04320_04352

def screenB585100Rows04224_04352 : List CellEndpoint := screenB585100Rows04224_04288++screenB585100Rows04288_04352
theorem screenB585100Block04224_04352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04224 screenB585100Boundary04352 screenB585100Rows04224_04352 :=
  screenB585100Block04224_04288.append screenB585100Block04288_04352

def screenB585100Rows04096_04352 : List CellEndpoint := screenB585100Rows04096_04224++screenB585100Rows04224_04352
theorem screenB585100Block04096_04352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary04352 screenB585100Rows04096_04352 :=
  screenB585100Block04096_04224.append screenB585100Block04224_04352

def screenB585100Rows04352_04416 : List CellEndpoint := screenB585100Rows04352_04384++screenB585100Rows04384_04416
theorem screenB585100Block04352_04416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04352 screenB585100Boundary04416 screenB585100Rows04352_04416 :=
  screenB585100Block04352_04384.append screenB585100Block04384_04416

def screenB585100Rows04416_04480 : List CellEndpoint := screenB585100Rows04416_04448++screenB585100Rows04448_04480
theorem screenB585100Block04416_04480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04416 screenB585100Boundary04480 screenB585100Rows04416_04480 :=
  screenB585100Block04416_04448.append screenB585100Block04448_04480

def screenB585100Rows04352_04480 : List CellEndpoint := screenB585100Rows04352_04416++screenB585100Rows04416_04480
theorem screenB585100Block04352_04480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04352 screenB585100Boundary04480 screenB585100Rows04352_04480 :=
  screenB585100Block04352_04416.append screenB585100Block04416_04480

def screenB585100Rows04480_04544 : List CellEndpoint := screenB585100Rows04480_04512++screenB585100Rows04512_04544
theorem screenB585100Block04480_04544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04480 screenB585100Boundary04544 screenB585100Rows04480_04544 :=
  screenB585100Block04480_04512.append screenB585100Block04512_04544

def screenB585100Rows04544_04608 : List CellEndpoint := screenB585100Rows04544_04576++screenB585100Rows04576_04608
theorem screenB585100Block04544_04608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04544 screenB585100Boundary04608 screenB585100Rows04544_04608 :=
  screenB585100Block04544_04576.append screenB585100Block04576_04608

def screenB585100Rows04480_04608 : List CellEndpoint := screenB585100Rows04480_04544++screenB585100Rows04544_04608
theorem screenB585100Block04480_04608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04480 screenB585100Boundary04608 screenB585100Rows04480_04608 :=
  screenB585100Block04480_04544.append screenB585100Block04544_04608

def screenB585100Rows04352_04608 : List CellEndpoint := screenB585100Rows04352_04480++screenB585100Rows04480_04608
theorem screenB585100Block04352_04608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04352 screenB585100Boundary04608 screenB585100Rows04352_04608 :=
  screenB585100Block04352_04480.append screenB585100Block04480_04608

def screenB585100Rows04096_04608 : List CellEndpoint := screenB585100Rows04096_04352++screenB585100Rows04352_04608
theorem screenB585100Block04096_04608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary04608 screenB585100Rows04096_04608 :=
  screenB585100Block04096_04352.append screenB585100Block04352_04608

def screenB585100Rows04608_04672 : List CellEndpoint := screenB585100Rows04608_04640++screenB585100Rows04640_04672
theorem screenB585100Block04608_04672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04608 screenB585100Boundary04672 screenB585100Rows04608_04672 :=
  screenB585100Block04608_04640.append screenB585100Block04640_04672

def screenB585100Rows04672_04736 : List CellEndpoint := screenB585100Rows04672_04704++screenB585100Rows04704_04736
theorem screenB585100Block04672_04736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04672 screenB585100Boundary04736 screenB585100Rows04672_04736 :=
  screenB585100Block04672_04704.append screenB585100Block04704_04736

def screenB585100Rows04608_04736 : List CellEndpoint := screenB585100Rows04608_04672++screenB585100Rows04672_04736
theorem screenB585100Block04608_04736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04608 screenB585100Boundary04736 screenB585100Rows04608_04736 :=
  screenB585100Block04608_04672.append screenB585100Block04672_04736

def screenB585100Rows04736_04800 : List CellEndpoint := screenB585100Rows04736_04768++screenB585100Rows04768_04800
theorem screenB585100Block04736_04800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04736 screenB585100Boundary04800 screenB585100Rows04736_04800 :=
  screenB585100Block04736_04768.append screenB585100Block04768_04800

def screenB585100Rows04800_04864 : List CellEndpoint := screenB585100Rows04800_04832++screenB585100Rows04832_04864
theorem screenB585100Block04800_04864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04800 screenB585100Boundary04864 screenB585100Rows04800_04864 :=
  screenB585100Block04800_04832.append screenB585100Block04832_04864

def screenB585100Rows04736_04864 : List CellEndpoint := screenB585100Rows04736_04800++screenB585100Rows04800_04864
theorem screenB585100Block04736_04864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04736 screenB585100Boundary04864 screenB585100Rows04736_04864 :=
  screenB585100Block04736_04800.append screenB585100Block04800_04864

def screenB585100Rows04608_04864 : List CellEndpoint := screenB585100Rows04608_04736++screenB585100Rows04736_04864
theorem screenB585100Block04608_04864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04608 screenB585100Boundary04864 screenB585100Rows04608_04864 :=
  screenB585100Block04608_04736.append screenB585100Block04736_04864

def screenB585100Rows04864_04928 : List CellEndpoint := screenB585100Rows04864_04896++screenB585100Rows04896_04928
theorem screenB585100Block04864_04928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04864 screenB585100Boundary04928 screenB585100Rows04864_04928 :=
  screenB585100Block04864_04896.append screenB585100Block04896_04928

def screenB585100Rows04928_04992 : List CellEndpoint := screenB585100Rows04928_04960++screenB585100Rows04960_04992
theorem screenB585100Block04928_04992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04928 screenB585100Boundary04992 screenB585100Rows04928_04992 :=
  screenB585100Block04928_04960.append screenB585100Block04960_04992

def screenB585100Rows04864_04992 : List CellEndpoint := screenB585100Rows04864_04928++screenB585100Rows04928_04992
theorem screenB585100Block04864_04992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04864 screenB585100Boundary04992 screenB585100Rows04864_04992 :=
  screenB585100Block04864_04928.append screenB585100Block04928_04992

def screenB585100Rows04992_05056 : List CellEndpoint := screenB585100Rows04992_05024++screenB585100Rows05024_05056
theorem screenB585100Block04992_05056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04992 screenB585100Boundary05056 screenB585100Rows04992_05056 :=
  screenB585100Block04992_05024.append screenB585100Block05024_05056

def screenB585100Rows05056_05120 : List CellEndpoint := screenB585100Rows05056_05088++screenB585100Rows05088_05120
theorem screenB585100Block05056_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary05056 screenB585100Boundary05120 screenB585100Rows05056_05120 :=
  screenB585100Block05056_05088.append screenB585100Block05088_05120

def screenB585100Rows04992_05120 : List CellEndpoint := screenB585100Rows04992_05056++screenB585100Rows05056_05120
theorem screenB585100Block04992_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04992 screenB585100Boundary05120 screenB585100Rows04992_05120 :=
  screenB585100Block04992_05056.append screenB585100Block05056_05120

def screenB585100Rows04864_05120 : List CellEndpoint := screenB585100Rows04864_04992++screenB585100Rows04992_05120
theorem screenB585100Block04864_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04864 screenB585100Boundary05120 screenB585100Rows04864_05120 :=
  screenB585100Block04864_04992.append screenB585100Block04992_05120

def screenB585100Rows04608_05120 : List CellEndpoint := screenB585100Rows04608_04864++screenB585100Rows04864_05120
theorem screenB585100Block04608_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04608 screenB585100Boundary05120 screenB585100Rows04608_05120 :=
  screenB585100Block04608_04864.append screenB585100Block04864_05120

def screenB585100Rows04096_05120 : List CellEndpoint := screenB585100Rows04096_04608++screenB585100Rows04608_05120
theorem screenB585100Block04096_05120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary05120 screenB585100Rows04096_05120 :=
  screenB585100Block04096_04608.append screenB585100Block04608_05120

end V8.RealModel.ScreenGrid
