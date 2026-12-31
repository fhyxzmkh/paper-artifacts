import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows04096_04128 : List CellEndpoint := [
  ⟨4180329,4423800⟩,
  ⟨4180218,4423695⟩,
  ⟨4180107,4423589⟩,
  ⟨4179997,4423484⟩,
  ⟨4179886,4423379⟩,
  ⟨4179775,4423273⟩,
  ⟨4179664,4423168⟩,
  ⟨4179553,4423063⟩,
  ⟨4179442,4422957⟩,
  ⟨4179331,4422852⟩,
  ⟨4179221,4422747⟩,
  ⟨4179110,4422642⟩,
  ⟨4178999,4422537⟩,
  ⟨4178888,4422431⟩,
  ⟨4178778,4422326⟩,
  ⟨4178667,4422221⟩,
  ⟨4178557,4422116⟩,
  ⟨4178446,4422011⟩,
  ⟨4178335,4421906⟩,
  ⟨4178225,4421801⟩,
  ⟨4178114,4421696⟩,
  ⟨4178004,4421591⟩,
  ⟨4177893,4421486⟩,
  ⟨4177783,4421381⟩,
  ⟨4177672,4421276⟩,
  ⟨4177562,4421172⟩,
  ⟨4177452,4421067⟩,
  ⟨4177341,4420962⟩,
  ⟨4177231,4420857⟩,
  ⟨4177121,4420752⟩,
  ⟨4177010,4420648⟩,
  ⟨4176900,4420543⟩
]

theorem screenB570600Block04096_04128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary04128 screenB570600Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4096 screenB570600Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04128_04160 : List CellEndpoint := [
  ⟨4176790,4420438⟩,
  ⟨4176680,4420333⟩,
  ⟨4176569,4420229⟩,
  ⟨4176459,4420124⟩,
  ⟨4176349,4420020⟩,
  ⟨4176239,4419915⟩,
  ⟨4176129,4419810⟩,
  ⟨4176019,4419706⟩,
  ⟨4175909,4419601⟩,
  ⟨4175799,4419497⟩,
  ⟨4175689,4419392⟩,
  ⟨4175579,4419288⟩,
  ⟨4175469,4419184⟩,
  ⟨4175359,4419079⟩,
  ⟨4175249,4418975⟩,
  ⟨4175139,4418870⟩,
  ⟨4175029,4418766⟩,
  ⟨4174919,4418662⟩,
  ⟨4174810,4418557⟩,
  ⟨4174700,4418453⟩,
  ⟨4174590,4418349⟩,
  ⟨4174480,4418245⟩,
  ⟨4174371,4418141⟩,
  ⟨4174261,4418036⟩,
  ⟨4174151,4417932⟩,
  ⟨4174042,4417828⟩,
  ⟨4173932,4417724⟩,
  ⟨4173822,4417620⟩,
  ⟨4173713,4417516⟩,
  ⟨4173603,4417412⟩,
  ⟨4173494,4417308⟩,
  ⟨4173384,4417204⟩
]

theorem screenB570600Block04128_04160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04128 screenB570600Boundary04160 screenB570600Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4128 screenB570600Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04160_04192 : List CellEndpoint := [
  ⟨4173275,4417100⟩,
  ⟨4173165,4416996⟩,
  ⟨4173056,4416892⟩,
  ⟨4172946,4416788⟩,
  ⟨4172837,4416684⟩,
  ⟨4172728,4416580⟩,
  ⟨4172618,4416476⟩,
  ⟨4172509,4416373⟩,
  ⟨4172400,4416269⟩,
  ⟨4172291,4416165⟩,
  ⟨4172181,4416061⟩,
  ⟨4172072,4415958⟩,
  ⟨4171963,4415854⟩,
  ⟨4171854,4415750⟩,
  ⟨4171745,4415647⟩,
  ⟨4171635,4415543⟩,
  ⟨4171526,4415439⟩,
  ⟨4171417,4415336⟩,
  ⟨4171308,4415232⟩,
  ⟨4171199,4415129⟩,
  ⟨4171090,4415025⟩,
  ⟨4170981,4414922⟩,
  ⟨4170872,4414818⟩,
  ⟨4170763,4414715⟩,
  ⟨4170654,4414611⟩,
  ⟨4170546,4414508⟩,
  ⟨4170437,4414405⟩,
  ⟨4170328,4414301⟩,
  ⟨4170219,4414198⟩,
  ⟨4170110,4414095⟩,
  ⟨4170001,4413991⟩,
  ⟨4169893,4413888⟩
]

theorem screenB570600Block04160_04192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04160 screenB570600Boundary04192 screenB570600Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4160 screenB570600Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04192_04224 : List CellEndpoint := [
  ⟨4169784,4413785⟩,
  ⟨4169675,4413682⟩,
  ⟨4169567,4413578⟩,
  ⟨4169458,4413475⟩,
  ⟨4169349,4413372⟩,
  ⟨4169241,4413269⟩,
  ⟨4169132,4413166⟩,
  ⟨4169024,4413063⟩,
  ⟨4168915,4412960⟩,
  ⟨4168807,4412857⟩,
  ⟨4168698,4412754⟩,
  ⟨4168590,4412651⟩,
  ⟨4168481,4412548⟩,
  ⟨4168373,4412445⟩,
  ⟨4168264,4412342⟩,
  ⟨4168156,4412239⟩,
  ⟨4168048,4412136⟩,
  ⟨4167939,4412033⟩,
  ⟨4167831,4411930⟩,
  ⟨4167723,4411827⟩,
  ⟨4167614,4411725⟩,
  ⟨4167506,4411622⟩,
  ⟨4167398,4411519⟩,
  ⟨4167290,4411416⟩,
  ⟨4167182,4411314⟩,
  ⟨4167074,4411211⟩,
  ⟨4166965,4411108⟩,
  ⟨4166857,4411006⟩,
  ⟨4166749,4410903⟩,
  ⟨4166641,4410800⟩,
  ⟨4166533,4410698⟩,
  ⟨4166425,4410595⟩
]

theorem screenB570600Block04192_04224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04192 screenB570600Boundary04224 screenB570600Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4192 screenB570600Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04224_04256 : List CellEndpoint := [
  ⟨4166317,4410493⟩,
  ⟨4166209,4410390⟩,
  ⟨4166101,4410288⟩,
  ⟨4165993,4410185⟩,
  ⟨4165885,4410083⟩,
  ⟨4165778,4409980⟩,
  ⟨4165670,4409878⟩,
  ⟨4165562,4409776⟩,
  ⟨4165454,4409673⟩,
  ⟨4165346,4409571⟩,
  ⟨4165239,4409469⟩,
  ⟨4165131,4409366⟩,
  ⟨4165023,4409264⟩,
  ⟨4164916,4409162⟩,
  ⟨4164808,4409060⟩,
  ⟨4164700,4408957⟩,
  ⟨4164593,4408855⟩,
  ⟨4164485,4408753⟩,
  ⟨4164377,4408651⟩,
  ⟨4164270,4408549⟩,
  ⟨4164162,4408447⟩,
  ⟨4164055,4408345⟩,
  ⟨4163947,4408243⟩,
  ⟨4163840,4408140⟩,
  ⟨4163733,4408038⟩,
  ⟨4163625,4407937⟩,
  ⟨4163518,4407835⟩,
  ⟨4163410,4407733⟩,
  ⟨4163303,4407631⟩,
  ⟨4163196,4407529⟩,
  ⟨4163088,4407427⟩,
  ⟨4162981,4407325⟩
]

theorem screenB570600Block04224_04256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04224 screenB570600Boundary04256 screenB570600Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4224 screenB570600Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04256_04288 : List CellEndpoint := [
  ⟨4162874,4407223⟩,
  ⟨4162767,4407121⟩,
  ⟨4162659,4407020⟩,
  ⟨4162552,4406918⟩,
  ⟨4162445,4406816⟩,
  ⟨4162338,4406714⟩,
  ⟨4162231,4406613⟩,
  ⟨4162124,4406511⟩,
  ⟨4162017,4406409⟩,
  ⟨4161910,4406308⟩,
  ⟨4161803,4406206⟩,
  ⟨4161696,4406105⟩,
  ⟨4161589,4406003⟩,
  ⟨4161482,4405901⟩,
  ⟨4161375,4405800⟩,
  ⟨4161268,4405698⟩,
  ⟨4161161,4405597⟩,
  ⟨4161054,4405495⟩,
  ⟨4160947,4405394⟩,
  ⟨4160840,4405293⟩,
  ⟨4160734,4405191⟩,
  ⟨4160627,4405090⟩,
  ⟨4160520,4404988⟩,
  ⟨4160413,4404887⟩,
  ⟨4160307,4404786⟩,
  ⟨4160200,4404684⟩,
  ⟨4160093,4404583⟩,
  ⟨4159987,4404482⟩,
  ⟨4159880,4404381⟩,
  ⟨4159773,4404280⟩,
  ⟨4159667,4404178⟩,
  ⟨4159560,4404077⟩
]

theorem screenB570600Block04256_04288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04256 screenB570600Boundary04288 screenB570600Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4256 screenB570600Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04288_04320 : List CellEndpoint := [
  ⟨4159454,4403976⟩,
  ⟨4159347,4403875⟩,
  ⟨4159241,4403774⟩,
  ⟨4159134,4403673⟩,
  ⟨4159028,4403572⟩,
  ⟨4158921,4403471⟩,
  ⟨4158815,4403370⟩,
  ⟨4158709,4403269⟩,
  ⟨4158602,4403168⟩,
  ⟨4158496,4403067⟩,
  ⟨4158390,4402966⟩,
  ⟨4158283,4402865⟩,
  ⟨4158177,4402764⟩,
  ⟨4158071,4402663⟩,
  ⟨4157965,4402562⟩,
  ⟨4157859,4402462⟩,
  ⟨4157752,4402361⟩,
  ⟨4157646,4402260⟩,
  ⟨4157540,4402159⟩,
  ⟨4157434,4402058⟩,
  ⟨4157328,4401958⟩,
  ⟨4157222,4401857⟩,
  ⟨4157116,4401756⟩,
  ⟨4157010,4401656⟩,
  ⟨4156904,4401555⟩,
  ⟨4156798,4401454⟩,
  ⟨4156692,4401354⟩,
  ⟨4156586,4401253⟩,
  ⟨4156480,4401153⟩,
  ⟨4156374,4401052⟩,
  ⟨4156268,4400952⟩,
  ⟨4156162,4400851⟩
]

theorem screenB570600Block04288_04320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04288 screenB570600Boundary04320 screenB570600Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4288 screenB570600Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04320_04352 : List CellEndpoint := [
  ⟨4156057,4400751⟩,
  ⟨4155951,4400650⟩,
  ⟨4155845,4400550⟩,
  ⟨4155739,4400450⟩,
  ⟨4155634,4400349⟩,
  ⟨4155528,4400249⟩,
  ⟨4155422,4400149⟩,
  ⟨4155317,4400048⟩,
  ⟨4155211,4399948⟩,
  ⟨4155105,4399848⟩,
  ⟨4155000,4399747⟩,
  ⟨4154894,4399647⟩,
  ⟨4154789,4399547⟩,
  ⟨4154683,4399447⟩,
  ⟨4154577,4399347⟩,
  ⟨4154472,4399246⟩,
  ⟨4154367,4399146⟩,
  ⟨4154261,4399046⟩,
  ⟨4154156,4398946⟩,
  ⟨4154050,4398846⟩,
  ⟨4153945,4398746⟩,
  ⟨4153840,4398646⟩,
  ⟨4153734,4398546⟩,
  ⟨4153629,4398446⟩,
  ⟨4153524,4398346⟩,
  ⟨4153418,4398246⟩,
  ⟨4153313,4398146⟩,
  ⟨4153208,4398046⟩,
  ⟨4153103,4397947⟩,
  ⟨4152997,4397847⟩,
  ⟨4152892,4397747⟩,
  ⟨4152787,4397647⟩
]

theorem screenB570600Block04320_04352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04320 screenB570600Boundary04352 screenB570600Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4320 screenB570600Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04352_04384 : List CellEndpoint := [
  ⟨4152682,4397547⟩,
  ⟨4152577,4397448⟩,
  ⟨4152472,4397348⟩,
  ⟨4152367,4397248⟩,
  ⟨4152262,4397148⟩,
  ⟨4152157,4397049⟩,
  ⟨4152052,4396949⟩,
  ⟨4151947,4396849⟩,
  ⟨4151842,4396750⟩,
  ⟨4151737,4396650⟩,
  ⟨4151632,4396551⟩,
  ⟨4151527,4396451⟩,
  ⟨4151422,4396351⟩,
  ⟨4151317,4396252⟩,
  ⟨4151213,4396152⟩,
  ⟨4151108,4396053⟩,
  ⟨4151003,4395954⟩,
  ⟨4150898,4395854⟩,
  ⟨4150794,4395755⟩,
  ⟨4150689,4395655⟩,
  ⟨4150584,4395556⟩,
  ⟨4150480,4395457⟩,
  ⟨4150375,4395357⟩,
  ⟨4150270,4395258⟩,
  ⟨4150166,4395159⟩,
  ⟨4150061,4395059⟩,
  ⟨4149957,4394960⟩,
  ⟨4149852,4394861⟩,
  ⟨4149747,4394762⟩,
  ⟨4149643,4394663⟩,
  ⟨4149539,4394563⟩,
  ⟨4149434,4394464⟩
]

theorem screenB570600Block04352_04384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04352 screenB570600Boundary04384 screenB570600Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4352 screenB570600Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04384_04416 : List CellEndpoint := [
  ⟨4149330,4394365⟩,
  ⟨4149225,4394266⟩,
  ⟨4149121,4394167⟩,
  ⟨4149016,4394068⟩,
  ⟨4148912,4393969⟩,
  ⟨4148808,4393870⟩,
  ⟨4148704,4393771⟩,
  ⟨4148599,4393672⟩,
  ⟨4148495,4393573⟩,
  ⟨4148391,4393474⟩,
  ⟨4148287,4393375⟩,
  ⟨4148182,4393276⟩,
  ⟨4148078,4393177⟩,
  ⟨4147974,4393078⟩,
  ⟨4147870,4392980⟩,
  ⟨4147766,4392881⟩,
  ⟨4147662,4392782⟩,
  ⟨4147558,4392683⟩,
  ⟨4147454,4392584⟩,
  ⟨4147350,4392486⟩,
  ⟨4147246,4392387⟩,
  ⟨4147142,4392288⟩,
  ⟨4147038,4392190⟩,
  ⟨4146934,4392091⟩,
  ⟨4146830,4391992⟩,
  ⟨4146726,4391894⟩,
  ⟨4146622,4391795⟩,
  ⟨4146518,4391696⟩,
  ⟨4146414,4391598⟩,
  ⟨4146310,4391499⟩,
  ⟨4146207,4391401⟩,
  ⟨4146103,4391302⟩
]

theorem screenB570600Block04384_04416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04384 screenB570600Boundary04416 screenB570600Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4384 screenB570600Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04416_04448 : List CellEndpoint := [
  ⟨4145999,4391204⟩,
  ⟨4145895,4391105⟩,
  ⟨4145792,4391007⟩,
  ⟨4145688,4390909⟩,
  ⟨4145584,4390810⟩,
  ⟨4145481,4390712⟩,
  ⟨4145377,4390614⟩,
  ⟨4145274,4390515⟩,
  ⟨4145170,4390417⟩,
  ⟨4145066,4390319⟩,
  ⟨4144963,4390220⟩,
  ⟨4144859,4390122⟩,
  ⟨4144756,4390024⟩,
  ⟨4144652,4389926⟩,
  ⟨4144549,4389827⟩,
  ⟨4144446,4389729⟩,
  ⟨4144342,4389631⟩,
  ⟨4144239,4389533⟩,
  ⟨4144135,4389435⟩,
  ⟨4144032,4389337⟩,
  ⟨4143929,4389239⟩,
  ⟨4143825,4389141⟩,
  ⟨4143722,4389043⟩,
  ⟨4143619,4388945⟩,
  ⟨4143516,4388847⟩,
  ⟨4143412,4388749⟩,
  ⟨4143309,4388651⟩,
  ⟨4143206,4388553⟩,
  ⟨4143103,4388455⟩,
  ⟨4143000,4388357⟩,
  ⟨4142897,4388259⟩,
  ⟨4142793,4388161⟩
]

theorem screenB570600Block04416_04448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04416 screenB570600Boundary04448 screenB570600Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4416 screenB570600Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04448_04480 : List CellEndpoint := [
  ⟨4142690,4388064⟩,
  ⟨4142587,4387966⟩,
  ⟨4142484,4387868⟩,
  ⟨4142381,4387770⟩,
  ⟨4142278,4387672⟩,
  ⟨4142175,4387575⟩,
  ⟨4142072,4387477⟩,
  ⟨4141969,4387379⟩,
  ⟨4141867,4387282⟩,
  ⟨4141764,4387184⟩,
  ⟨4141661,4387086⟩,
  ⟨4141558,4386989⟩,
  ⟨4141455,4386891⟩,
  ⟨4141352,4386794⟩,
  ⟨4141250,4386696⟩,
  ⟨4141147,4386599⟩,
  ⟨4141044,4386501⟩,
  ⟨4140941,4386404⟩,
  ⟨4140839,4386306⟩,
  ⟨4140736,4386209⟩,
  ⟨4140633,4386111⟩,
  ⟨4140531,4386014⟩,
  ⟨4140428,4385916⟩,
  ⟨4140325,4385819⟩,
  ⟨4140223,4385722⟩,
  ⟨4140120,4385624⟩,
  ⟨4140018,4385527⟩,
  ⟨4139915,4385430⟩,
  ⟨4139813,4385333⟩,
  ⟨4139710,4385235⟩,
  ⟨4139608,4385138⟩,
  ⟨4139505,4385041⟩
]

theorem screenB570600Block04448_04480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04448 screenB570600Boundary04480 screenB570600Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4448 screenB570600Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04480_04512 : List CellEndpoint := [
  ⟨4139403,4384944⟩,
  ⟨4139301,4384846⟩,
  ⟨4139198,4384749⟩,
  ⟨4139096,4384652⟩,
  ⟨4138993,4384555⟩,
  ⟨4138891,4384458⟩,
  ⟨4138789,4384361⟩,
  ⟨4138687,4384264⟩,
  ⟨4138584,4384167⟩,
  ⟨4138482,4384070⟩,
  ⟨4138380,4383973⟩,
  ⟨4138278,4383876⟩,
  ⟨4138176,4383779⟩,
  ⟨4138073,4383682⟩,
  ⟨4137971,4383585⟩,
  ⟨4137869,4383488⟩,
  ⟨4137767,4383391⟩,
  ⟨4137665,4383294⟩,
  ⟨4137563,4383198⟩,
  ⟨4137461,4383101⟩,
  ⟨4137359,4383004⟩,
  ⟨4137257,4382907⟩,
  ⟨4137155,4382810⟩,
  ⟨4137053,4382714⟩,
  ⟨4136951,4382617⟩,
  ⟨4136849,4382520⟩,
  ⟨4136747,4382424⟩,
  ⟨4136645,4382327⟩,
  ⟨4136544,4382230⟩,
  ⟨4136442,4382134⟩,
  ⟨4136340,4382037⟩,
  ⟨4136238,4381940⟩
]

theorem screenB570600Block04480_04512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04480 screenB570600Boundary04512 screenB570600Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4480 screenB570600Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04512_04544 : List CellEndpoint := [
  ⟨4136136,4381844⟩,
  ⟨4136035,4381747⟩,
  ⟨4135933,4381651⟩,
  ⟨4135831,4381554⟩,
  ⟨4135730,4381458⟩,
  ⟨4135628,4381361⟩,
  ⟨4135526,4381265⟩,
  ⟨4135425,4381169⟩,
  ⟨4135323,4381072⟩,
  ⟨4135222,4380976⟩,
  ⟨4135120,4380879⟩,
  ⟨4135018,4380783⟩,
  ⟨4134917,4380687⟩,
  ⟨4134815,4380590⟩,
  ⟨4134714,4380494⟩,
  ⟨4134612,4380398⟩,
  ⟨4134511,4380302⟩,
  ⟨4134410,4380205⟩,
  ⟨4134308,4380109⟩,
  ⟨4134207,4380013⟩,
  ⟨4134106,4379917⟩,
  ⟨4134004,4379821⟩,
  ⟨4133903,4379724⟩,
  ⟨4133802,4379628⟩,
  ⟨4133700,4379532⟩,
  ⟨4133599,4379436⟩,
  ⟨4133498,4379340⟩,
  ⟨4133397,4379244⟩,
  ⟨4133295,4379148⟩,
  ⟨4133194,4379052⟩,
  ⟨4133093,4378956⟩,
  ⟨4132992,4378860⟩
]

theorem screenB570600Block04512_04544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04512 screenB570600Boundary04544 screenB570600Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4512 screenB570600Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04544_04576 : List CellEndpoint := [
  ⟨4132891,4378764⟩,
  ⟨4132790,4378668⟩,
  ⟨4132689,4378572⟩,
  ⟨4132588,4378476⟩,
  ⟨4132487,4378381⟩,
  ⟨4132386,4378285⟩,
  ⟨4132285,4378189⟩,
  ⟨4132184,4378093⟩,
  ⟨4132083,4377997⟩,
  ⟨4131982,4377901⟩,
  ⟨4131881,4377806⟩,
  ⟨4131780,4377710⟩,
  ⟨4131679,4377614⟩,
  ⟨4131578,4377519⟩,
  ⟨4131477,4377423⟩,
  ⟨4131376,4377327⟩,
  ⟨4131276,4377232⟩,
  ⟨4131175,4377136⟩,
  ⟨4131074,4377040⟩,
  ⟨4130973,4376945⟩,
  ⟨4130873,4376849⟩,
  ⟨4130772,4376754⟩,
  ⟨4130671,4376658⟩,
  ⟨4130571,4376563⟩,
  ⟨4130470,4376467⟩,
  ⟨4130369,4376372⟩,
  ⟨4130269,4376276⟩,
  ⟨4130168,4376181⟩,
  ⟨4130068,4376085⟩,
  ⟨4129967,4375990⟩,
  ⟨4129867,4375895⟩,
  ⟨4129766,4375799⟩
]

theorem screenB570600Block04544_04576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04544 screenB570600Boundary04576 screenB570600Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4544 screenB570600Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04576_04608 : List CellEndpoint := [
  ⟨4129666,4375704⟩,
  ⟨4129565,4375609⟩,
  ⟨4129465,4375513⟩,
  ⟨4129364,4375418⟩,
  ⟨4129264,4375323⟩,
  ⟨4129163,4375228⟩,
  ⟨4129063,4375132⟩,
  ⟨4128963,4375037⟩,
  ⟨4128862,4374942⟩,
  ⟨4128762,4374847⟩,
  ⟨4128662,4374752⟩,
  ⟨4128562,4374657⟩,
  ⟨4128461,4374561⟩,
  ⟨4128361,4374466⟩,
  ⟨4128261,4374371⟩,
  ⟨4128161,4374276⟩,
  ⟨4128061,4374181⟩,
  ⟨4127960,4374086⟩,
  ⟨4127860,4373991⟩,
  ⟨4127760,4373896⟩,
  ⟨4127660,4373801⟩,
  ⟨4127560,4373706⟩,
  ⟨4127460,4373611⟩,
  ⟨4127360,4373516⟩,
  ⟨4127260,4373422⟩,
  ⟨4127160,4373327⟩,
  ⟨4127060,4373232⟩,
  ⟨4126960,4373137⟩,
  ⟨4126860,4373042⟩,
  ⟨4126760,4372947⟩,
  ⟨4126660,4372853⟩,
  ⟨4126560,4372758⟩
]

theorem screenB570600Block04576_04608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04576 screenB570600Boundary04608 screenB570600Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4576 screenB570600Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04608_04640 : List CellEndpoint := [
  ⟨4126461,4372663⟩,
  ⟨4126361,4372568⟩,
  ⟨4126261,4372474⟩,
  ⟨4126161,4372379⟩,
  ⟨4126061,4372284⟩,
  ⟨4125962,4372190⟩,
  ⟨4125862,4372095⟩,
  ⟨4125762,4372001⟩,
  ⟨4125662,4371906⟩,
  ⟨4125563,4371811⟩,
  ⟨4125463,4371717⟩,
  ⟨4125363,4371622⟩,
  ⟨4125264,4371528⟩,
  ⟨4125164,4371433⟩,
  ⟨4125065,4371339⟩,
  ⟨4124965,4371244⟩,
  ⟨4124866,4371150⟩,
  ⟨4124766,4371056⟩,
  ⟨4124667,4370961⟩,
  ⟨4124567,4370867⟩,
  ⟨4124468,4370772⟩,
  ⟨4124368,4370678⟩,
  ⟨4124269,4370584⟩,
  ⟨4124169,4370489⟩,
  ⟨4124070,4370395⟩,
  ⟨4123971,4370301⟩,
  ⟨4123871,4370207⟩,
  ⟨4123772,4370112⟩,
  ⟨4123673,4370018⟩,
  ⟨4123573,4369924⟩,
  ⟨4123474,4369830⟩,
  ⟨4123375,4369736⟩
]

theorem screenB570600Block04608_04640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04608 screenB570600Boundary04640 screenB570600Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4608 screenB570600Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04640_04672 : List CellEndpoint := [
  ⟨4123275,4369642⟩,
  ⟨4123176,4369547⟩,
  ⟨4123077,4369453⟩,
  ⟨4122978,4369359⟩,
  ⟨4122879,4369265⟩,
  ⟨4122780,4369171⟩,
  ⟨4122680,4369077⟩,
  ⟨4122581,4368983⟩,
  ⟨4122482,4368889⟩,
  ⟨4122383,4368795⟩,
  ⟨4122284,4368701⟩,
  ⟨4122185,4368607⟩,
  ⟨4122086,4368513⟩,
  ⟨4121987,4368419⟩,
  ⟨4121888,4368326⟩,
  ⟨4121789,4368232⟩,
  ⟨4121690,4368138⟩,
  ⟨4121591,4368044⟩,
  ⟨4121493,4367950⟩,
  ⟨4121394,4367856⟩,
  ⟨4121295,4367763⟩,
  ⟨4121196,4367669⟩,
  ⟨4121097,4367575⟩,
  ⟨4120998,4367481⟩,
  ⟨4120900,4367388⟩,
  ⟨4120801,4367294⟩,
  ⟨4120702,4367200⟩,
  ⟨4120603,4367107⟩,
  ⟨4120505,4367013⟩,
  ⟨4120406,4366920⟩,
  ⟨4120307,4366826⟩,
  ⟨4120209,4366732⟩
]

theorem screenB570600Block04640_04672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04640 screenB570600Boundary04672 screenB570600Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4640 screenB570600Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04672_04704 : List CellEndpoint := [
  ⟨4120110,4366639⟩,
  ⟨4120011,4366545⟩,
  ⟨4119913,4366452⟩,
  ⟨4119814,4366358⟩,
  ⟨4119716,4366265⟩,
  ⟨4119617,4366171⟩,
  ⟨4119519,4366078⟩,
  ⟨4119420,4365984⟩,
  ⟨4119322,4365891⟩,
  ⟨4119223,4365798⟩,
  ⟨4119125,4365704⟩,
  ⟨4119026,4365611⟩,
  ⟨4118928,4365518⟩,
  ⟨4118830,4365424⟩,
  ⟨4118731,4365331⟩,
  ⟨4118633,4365238⟩,
  ⟨4118535,4365144⟩,
  ⟨4118436,4365051⟩,
  ⟨4118338,4364958⟩,
  ⟨4118240,4364865⟩,
  ⟨4118142,4364772⟩,
  ⟨4118043,4364678⟩,
  ⟨4117945,4364585⟩,
  ⟨4117847,4364492⟩,
  ⟨4117749,4364399⟩,
  ⟨4117651,4364306⟩,
  ⟨4117552,4364213⟩,
  ⟨4117454,4364120⟩,
  ⟨4117356,4364027⟩,
  ⟨4117258,4363934⟩,
  ⟨4117160,4363841⟩,
  ⟨4117062,4363748⟩
]

theorem screenB570600Block04672_04704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04672 screenB570600Boundary04704 screenB570600Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4672 screenB570600Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04704_04736 : List CellEndpoint := [
  ⟨4116964,4363655⟩,
  ⟨4116866,4363562⟩,
  ⟨4116768,4363469⟩,
  ⟨4116670,4363376⟩,
  ⟨4116572,4363283⟩,
  ⟨4116474,4363190⟩,
  ⟨4116376,4363097⟩,
  ⟨4116278,4363004⟩,
  ⟨4116181,4362912⟩,
  ⟨4116083,4362819⟩,
  ⟨4115985,4362726⟩,
  ⟨4115887,4362633⟩,
  ⟨4115789,4362540⟩,
  ⟨4115691,4362448⟩,
  ⟨4115594,4362355⟩,
  ⟨4115496,4362262⟩,
  ⟨4115398,4362169⟩,
  ⟨4115301,4362077⟩,
  ⟨4115203,4361984⟩,
  ⟨4115105,4361892⟩,
  ⟨4115008,4361799⟩,
  ⟨4114910,4361706⟩,
  ⟨4114812,4361614⟩,
  ⟨4114715,4361521⟩,
  ⟨4114617,4361429⟩,
  ⟨4114520,4361336⟩,
  ⟨4114422,4361244⟩,
  ⟨4114324,4361151⟩,
  ⟨4114227,4361059⟩,
  ⟨4114130,4360966⟩,
  ⟨4114032,4360874⟩,
  ⟨4113935,4360781⟩
]

theorem screenB570600Block04704_04736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04704 screenB570600Boundary04736 screenB570600Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4704 screenB570600Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04736_04768 : List CellEndpoint := [
  ⟨4113837,4360689⟩,
  ⟨4113740,4360597⟩,
  ⟨4113642,4360504⟩,
  ⟨4113545,4360412⟩,
  ⟨4113448,4360319⟩,
  ⟨4113350,4360227⟩,
  ⟨4113253,4360135⟩,
  ⟨4113156,4360043⟩,
  ⟨4113058,4359950⟩,
  ⟨4112961,4359858⟩,
  ⟨4112864,4359766⟩,
  ⟨4112767,4359674⟩,
  ⟨4112669,4359581⟩,
  ⟨4112572,4359489⟩,
  ⟨4112475,4359397⟩,
  ⟨4112378,4359305⟩,
  ⟨4112281,4359213⟩,
  ⟨4112184,4359121⟩,
  ⟨4112087,4359029⟩,
  ⟨4111990,4358937⟩,
  ⟨4111893,4358845⟩,
  ⟨4111795,4358752⟩,
  ⟨4111698,4358660⟩,
  ⟨4111601,4358568⟩,
  ⟨4111504,4358477⟩,
  ⟨4111407,4358385⟩,
  ⟨4111311,4358293⟩,
  ⟨4111214,4358201⟩,
  ⟨4111117,4358109⟩,
  ⟨4111020,4358017⟩,
  ⟨4110923,4357925⟩,
  ⟨4110826,4357833⟩
]

theorem screenB570600Block04736_04768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04736 screenB570600Boundary04768 screenB570600Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4736 screenB570600Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04768_04800 : List CellEndpoint := [
  ⟨4110729,4357741⟩,
  ⟨4110632,4357649⟩,
  ⟨4110536,4357558⟩,
  ⟨4110439,4357466⟩,
  ⟨4110342,4357374⟩,
  ⟨4110245,4357282⟩,
  ⟨4110149,4357191⟩,
  ⟨4110052,4357099⟩,
  ⟨4109955,4357007⟩,
  ⟨4109858,4356916⟩,
  ⟨4109762,4356824⟩,
  ⟨4109665,4356732⟩,
  ⟨4109569,4356641⟩,
  ⟨4109472,4356549⟩,
  ⟨4109375,4356457⟩,
  ⟨4109279,4356366⟩,
  ⟨4109182,4356274⟩,
  ⟨4109086,4356183⟩,
  ⟨4108989,4356091⟩,
  ⟨4108893,4356000⟩,
  ⟨4108796,4355908⟩,
  ⟨4108700,4355817⟩,
  ⟨4108603,4355725⟩,
  ⟨4108507,4355634⟩,
  ⟨4108411,4355542⟩,
  ⟨4108314,4355451⟩,
  ⟨4108218,4355360⟩,
  ⟨4108121,4355268⟩,
  ⟨4108025,4355177⟩,
  ⟨4107929,4355085⟩,
  ⟨4107832,4354994⟩,
  ⟨4107736,4354903⟩
]

theorem screenB570600Block04768_04800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04768 screenB570600Boundary04800 screenB570600Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4768 screenB570600Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04800_04832 : List CellEndpoint := [
  ⟨4107640,4354812⟩,
  ⟨4107544,4354720⟩,
  ⟨4107447,4354629⟩,
  ⟨4107351,4354538⟩,
  ⟨4107255,4354447⟩,
  ⟨4107159,4354355⟩,
  ⟨4107063,4354264⟩,
  ⟨4106967,4354173⟩,
  ⟨4106870,4354082⟩,
  ⟨4106774,4353991⟩,
  ⟨4106678,4353900⟩,
  ⟨4106582,4353809⟩,
  ⟨4106486,4353718⟩,
  ⟨4106390,4353626⟩,
  ⟨4106294,4353535⟩,
  ⟨4106198,4353444⟩,
  ⟨4106102,4353353⟩,
  ⟨4106006,4353262⟩,
  ⟨4105910,4353171⟩,
  ⟨4105814,4353080⟩,
  ⟨4105718,4352990⟩,
  ⟨4105623,4352899⟩,
  ⟨4105527,4352808⟩,
  ⟨4105431,4352717⟩,
  ⟨4105335,4352626⟩,
  ⟨4105239,4352535⟩,
  ⟨4105143,4352444⟩,
  ⟨4105048,4352353⟩,
  ⟨4104952,4352263⟩,
  ⟨4104856,4352172⟩,
  ⟨4104760,4352081⟩,
  ⟨4104665,4351990⟩
]

theorem screenB570600Block04800_04832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04800 screenB570600Boundary04832 screenB570600Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4800 screenB570600Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04832_04864 : List CellEndpoint := [
  ⟨4104569,4351900⟩,
  ⟨4104473,4351809⟩,
  ⟨4104378,4351718⟩,
  ⟨4104282,4351627⟩,
  ⟨4104186,4351537⟩,
  ⟨4104091,4351446⟩,
  ⟨4103995,4351355⟩,
  ⟨4103900,4351265⟩,
  ⟨4103804,4351174⟩,
  ⟨4103709,4351084⟩,
  ⟨4103613,4350993⟩,
  ⟨4103518,4350903⟩,
  ⟨4103422,4350812⟩,
  ⟨4103327,4350722⟩,
  ⟨4103231,4350631⟩,
  ⟨4103136,4350541⟩,
  ⟨4103040,4350450⟩,
  ⟨4102945,4350360⟩,
  ⟨4102850,4350269⟩,
  ⟨4102754,4350179⟩,
  ⟨4102659,4350088⟩,
  ⟨4102564,4349998⟩,
  ⟨4102468,4349908⟩,
  ⟨4102373,4349817⟩,
  ⟨4102278,4349727⟩,
  ⟨4102183,4349637⟩,
  ⟨4102087,4349546⟩,
  ⟨4101992,4349456⟩,
  ⟨4101897,4349366⟩,
  ⟨4101802,4349276⟩,
  ⟨4101707,4349185⟩,
  ⟨4101611,4349095⟩
]

theorem screenB570600Block04832_04864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04832 screenB570600Boundary04864 screenB570600Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4832 screenB570600Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04864_04896 : List CellEndpoint := [
  ⟨4101516,4349005⟩,
  ⟨4101421,4348915⟩,
  ⟨4101326,4348825⟩,
  ⟨4101231,4348735⟩,
  ⟨4101136,4348644⟩,
  ⟨4101041,4348554⟩,
  ⟨4100946,4348464⟩,
  ⟨4100851,4348374⟩,
  ⟨4100756,4348284⟩,
  ⟨4100661,4348194⟩,
  ⟨4100566,4348104⟩,
  ⟨4100471,4348014⟩,
  ⟨4100376,4347924⟩,
  ⟨4100281,4347834⟩,
  ⟨4100186,4347744⟩,
  ⟨4100092,4347654⟩,
  ⟨4099997,4347564⟩,
  ⟨4099902,4347474⟩,
  ⟨4099807,4347384⟩,
  ⟨4099712,4347294⟩,
  ⟨4099618,4347205⟩,
  ⟨4099523,4347115⟩,
  ⟨4099428,4347025⟩,
  ⟨4099333,4346935⟩,
  ⟨4099239,4346845⟩,
  ⟨4099144,4346756⟩,
  ⟨4099049,4346666⟩,
  ⟨4098955,4346576⟩,
  ⟨4098860,4346486⟩,
  ⟨4098765,4346397⟩,
  ⟨4098671,4346307⟩,
  ⟨4098576,4346217⟩
]

theorem screenB570600Block04864_04896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04864 screenB570600Boundary04896 screenB570600Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4864 screenB570600Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04896_04928 : List CellEndpoint := [
  ⟨4098482,4346128⟩,
  ⟨4098387,4346038⟩,
  ⟨4098293,4345948⟩,
  ⟨4098198,4345859⟩,
  ⟨4098104,4345769⟩,
  ⟨4098009,4345680⟩,
  ⟨4097915,4345590⟩,
  ⟨4097820,4345501⟩,
  ⟨4097726,4345411⟩,
  ⟨4097631,4345321⟩,
  ⟨4097537,4345232⟩,
  ⟨4097443,4345143⟩,
  ⟨4097348,4345053⟩,
  ⟨4097254,4344964⟩,
  ⟨4097160,4344874⟩,
  ⟨4097065,4344785⟩,
  ⟨4096971,4344695⟩,
  ⟨4096877,4344606⟩,
  ⟨4096782,4344517⟩,
  ⟨4096688,4344427⟩,
  ⟨4096594,4344338⟩,
  ⟨4096500,4344249⟩,
  ⟨4096406,4344159⟩,
  ⟨4096311,4344070⟩,
  ⟨4096217,4343981⟩,
  ⟨4096123,4343892⟩,
  ⟨4096029,4343802⟩,
  ⟨4095935,4343713⟩,
  ⟨4095841,4343624⟩,
  ⟨4095747,4343535⟩,
  ⟨4095653,4343446⟩,
  ⟨4095559,4343356⟩
]

theorem screenB570600Block04896_04928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04896 screenB570600Boundary04928 screenB570600Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4896 screenB570600Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04928_04960 : List CellEndpoint := [
  ⟨4095465,4343267⟩,
  ⟨4095371,4343178⟩,
  ⟨4095277,4343089⟩,
  ⟨4095183,4343000⟩,
  ⟨4095089,4342911⟩,
  ⟨4094995,4342822⟩,
  ⟨4094901,4342733⟩,
  ⟨4094807,4342644⟩,
  ⟨4094713,4342555⟩,
  ⟨4094619,4342466⟩,
  ⟨4094525,4342377⟩,
  ⟨4094432,4342288⟩,
  ⟨4094338,4342199⟩,
  ⟨4094244,4342110⟩,
  ⟨4094150,4342021⟩,
  ⟨4094056,4341932⟩,
  ⟨4093963,4341843⟩,
  ⟨4093869,4341755⟩,
  ⟨4093775,4341666⟩,
  ⟨4093682,4341577⟩,
  ⟨4093588,4341488⟩,
  ⟨4093494,4341399⟩,
  ⟨4093401,4341311⟩,
  ⟨4093307,4341222⟩,
  ⟨4093213,4341133⟩,
  ⟨4093120,4341044⟩,
  ⟨4093026,4340956⟩,
  ⟨4092933,4340867⟩,
  ⟨4092839,4340778⟩,
  ⟨4092746,4340690⟩,
  ⟨4092652,4340601⟩,
  ⟨4092559,4340512⟩
]

theorem screenB570600Block04928_04960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04928 screenB570600Boundary04960 screenB570600Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4928 screenB570600Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04960_04992 : List CellEndpoint := [
  ⟨4092465,4340424⟩,
  ⟨4092372,4340335⟩,
  ⟨4092278,4340247⟩,
  ⟨4092185,4340158⟩,
  ⟨4092091,4340070⟩,
  ⟨4091998,4339981⟩,
  ⟨4091905,4339893⟩,
  ⟨4091811,4339804⟩,
  ⟨4091718,4339716⟩,
  ⟨4091625,4339627⟩,
  ⟨4091531,4339539⟩,
  ⟨4091438,4339450⟩,
  ⟨4091345,4339362⟩,
  ⟨4091252,4339273⟩,
  ⟨4091158,4339185⟩,
  ⟨4091065,4339097⟩,
  ⟨4090972,4339008⟩,
  ⟨4090879,4338920⟩,
  ⟨4090786,4338832⟩,
  ⟨4090692,4338743⟩,
  ⟨4090599,4338655⟩,
  ⟨4090506,4338567⟩,
  ⟨4090413,4338479⟩,
  ⟨4090320,4338390⟩,
  ⟨4090227,4338302⟩,
  ⟨4090134,4338214⟩,
  ⟨4090041,4338126⟩,
  ⟨4089948,4338038⟩,
  ⟨4089855,4337949⟩,
  ⟨4089762,4337861⟩,
  ⟨4089669,4337773⟩,
  ⟨4089576,4337685⟩
]

theorem screenB570600Block04960_04992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04960 screenB570600Boundary04992 screenB570600Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4960 screenB570600Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04992_05024 : List CellEndpoint := [
  ⟨4089483,4337597⟩,
  ⟨4089390,4337509⟩,
  ⟨4089297,4337421⟩,
  ⟨4089204,4337333⟩,
  ⟨4089111,4337245⟩,
  ⟨4089019,4337157⟩,
  ⟨4088926,4337069⟩,
  ⟨4088833,4336981⟩,
  ⟨4088740,4336893⟩,
  ⟨4088647,4336805⟩,
  ⟨4088555,4336717⟩,
  ⟨4088462,4336629⟩,
  ⟨4088369,4336541⟩,
  ⟨4088276,4336453⟩,
  ⟨4088184,4336365⟩,
  ⟨4088091,4336277⟩,
  ⟨4087998,4336190⟩,
  ⟨4087906,4336102⟩,
  ⟨4087813,4336014⟩,
  ⟨4087720,4335926⟩,
  ⟨4087628,4335838⟩,
  ⟨4087535,4335751⟩,
  ⟨4087443,4335663⟩,
  ⟨4087350,4335575⟩,
  ⟨4087258,4335487⟩,
  ⟨4087165,4335400⟩,
  ⟨4087072,4335312⟩,
  ⟨4086980,4335224⟩,
  ⟨4086888,4335137⟩,
  ⟨4086795,4335049⟩,
  ⟨4086703,4334962⟩,
  ⟨4086610,4334874⟩
]

theorem screenB570600Block04992_05024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04992 screenB570600Boundary05024 screenB570600Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4992 screenB570600Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05024_05056 : List CellEndpoint := [
  ⟨4086518,4334786⟩,
  ⟨4086425,4334699⟩,
  ⟨4086333,4334611⟩,
  ⟨4086241,4334524⟩,
  ⟨4086148,4334436⟩,
  ⟨4086056,4334349⟩,
  ⟨4085964,4334261⟩,
  ⟨4085871,4334174⟩,
  ⟨4085779,4334086⟩,
  ⟨4085687,4333999⟩,
  ⟨4085595,4333911⟩,
  ⟨4085502,4333824⟩,
  ⟨4085410,4333737⟩,
  ⟨4085318,4333649⟩,
  ⟨4085226,4333562⟩,
  ⟨4085134,4333475⟩,
  ⟨4085042,4333387⟩,
  ⟨4084949,4333300⟩,
  ⟨4084857,4333213⟩,
  ⟨4084765,4333125⟩,
  ⟨4084673,4333038⟩,
  ⟨4084581,4332951⟩,
  ⟨4084489,4332864⟩,
  ⟨4084397,4332776⟩,
  ⟨4084305,4332689⟩,
  ⟨4084213,4332602⟩,
  ⟨4084121,4332515⟩,
  ⟨4084029,4332428⟩,
  ⟨4083937,4332340⟩,
  ⟨4083845,4332253⟩,
  ⟨4083753,4332166⟩,
  ⟨4083661,4332079⟩
]

theorem screenB570600Block05024_05056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05024 screenB570600Boundary05056 screenB570600Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5024 screenB570600Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05056_05088 : List CellEndpoint := [
  ⟨4083570,4331992⟩,
  ⟨4083478,4331905⟩,
  ⟨4083386,4331818⟩,
  ⟨4083294,4331731⟩,
  ⟨4083202,4331644⟩,
  ⟨4083110,4331557⟩,
  ⟨4083019,4331470⟩,
  ⟨4082927,4331383⟩,
  ⟨4082835,4331296⟩,
  ⟨4082743,4331209⟩,
  ⟨4082652,4331122⟩,
  ⟨4082560,4331035⟩,
  ⟨4082468,4330948⟩,
  ⟨4082377,4330861⟩,
  ⟨4082285,4330775⟩,
  ⟨4082193,4330688⟩,
  ⟨4082102,4330601⟩,
  ⟨4082010,4330514⟩,
  ⟨4081919,4330427⟩,
  ⟨4081827,4330341⟩,
  ⟨4081735,4330254⟩,
  ⟨4081644,4330167⟩,
  ⟨4081552,4330080⟩,
  ⟨4081461,4329994⟩,
  ⟨4081369,4329907⟩,
  ⟨4081278,4329820⟩,
  ⟨4081186,4329733⟩,
  ⟨4081095,4329647⟩,
  ⟨4081004,4329560⟩,
  ⟨4080912,4329474⟩,
  ⟨4080821,4329387⟩,
  ⟨4080729,4329300⟩
]

theorem screenB570600Block05056_05088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05056 screenB570600Boundary05088 screenB570600Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5056 screenB570600Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows05088_05120 : List CellEndpoint := [
  ⟨4080638,4329214⟩,
  ⟨4080547,4329127⟩,
  ⟨4080455,4329041⟩,
  ⟨4080364,4328954⟩,
  ⟨4080273,4328868⟩,
  ⟨4080181,4328781⟩,
  ⟨4080090,4328695⟩,
  ⟨4079999,4328608⟩,
  ⟨4079908,4328522⟩,
  ⟨4079816,4328435⟩,
  ⟨4079725,4328349⟩,
  ⟨4079634,4328262⟩,
  ⟨4079543,4328176⟩,
  ⟨4079452,4328090⟩,
  ⟨4079361,4328003⟩,
  ⟨4079269,4327917⟩,
  ⟨4079178,4327830⟩,
  ⟨4079087,4327744⟩,
  ⟨4078996,4327658⟩,
  ⟨4078905,4327572⟩,
  ⟨4078814,4327485⟩,
  ⟨4078723,4327399⟩,
  ⟨4078632,4327313⟩,
  ⟨4078541,4327227⟩,
  ⟨4078450,4327140⟩,
  ⟨4078359,4327054⟩,
  ⟨4078268,4326968⟩,
  ⟨4078177,4326882⟩,
  ⟨4078086,4326796⟩,
  ⟨4077995,4326710⟩,
  ⟨4077905,4326623⟩,
  ⟨4077814,4326537⟩
]

theorem screenB570600Block05088_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05088 screenB570600Boundary05120 screenB570600Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 5088 screenB570600Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04096_04160 : List CellEndpoint := screenB570600Rows04096_04128++screenB570600Rows04128_04160
theorem screenB570600Block04096_04160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary04160 screenB570600Rows04096_04160 :=
  screenB570600Block04096_04128.append screenB570600Block04128_04160

def screenB570600Rows04160_04224 : List CellEndpoint := screenB570600Rows04160_04192++screenB570600Rows04192_04224
theorem screenB570600Block04160_04224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04160 screenB570600Boundary04224 screenB570600Rows04160_04224 :=
  screenB570600Block04160_04192.append screenB570600Block04192_04224

def screenB570600Rows04096_04224 : List CellEndpoint := screenB570600Rows04096_04160++screenB570600Rows04160_04224
theorem screenB570600Block04096_04224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary04224 screenB570600Rows04096_04224 :=
  screenB570600Block04096_04160.append screenB570600Block04160_04224

def screenB570600Rows04224_04288 : List CellEndpoint := screenB570600Rows04224_04256++screenB570600Rows04256_04288
theorem screenB570600Block04224_04288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04224 screenB570600Boundary04288 screenB570600Rows04224_04288 :=
  screenB570600Block04224_04256.append screenB570600Block04256_04288

def screenB570600Rows04288_04352 : List CellEndpoint := screenB570600Rows04288_04320++screenB570600Rows04320_04352
theorem screenB570600Block04288_04352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04288 screenB570600Boundary04352 screenB570600Rows04288_04352 :=
  screenB570600Block04288_04320.append screenB570600Block04320_04352

def screenB570600Rows04224_04352 : List CellEndpoint := screenB570600Rows04224_04288++screenB570600Rows04288_04352
theorem screenB570600Block04224_04352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04224 screenB570600Boundary04352 screenB570600Rows04224_04352 :=
  screenB570600Block04224_04288.append screenB570600Block04288_04352

def screenB570600Rows04096_04352 : List CellEndpoint := screenB570600Rows04096_04224++screenB570600Rows04224_04352
theorem screenB570600Block04096_04352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary04352 screenB570600Rows04096_04352 :=
  screenB570600Block04096_04224.append screenB570600Block04224_04352

def screenB570600Rows04352_04416 : List CellEndpoint := screenB570600Rows04352_04384++screenB570600Rows04384_04416
theorem screenB570600Block04352_04416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04352 screenB570600Boundary04416 screenB570600Rows04352_04416 :=
  screenB570600Block04352_04384.append screenB570600Block04384_04416

def screenB570600Rows04416_04480 : List CellEndpoint := screenB570600Rows04416_04448++screenB570600Rows04448_04480
theorem screenB570600Block04416_04480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04416 screenB570600Boundary04480 screenB570600Rows04416_04480 :=
  screenB570600Block04416_04448.append screenB570600Block04448_04480

def screenB570600Rows04352_04480 : List CellEndpoint := screenB570600Rows04352_04416++screenB570600Rows04416_04480
theorem screenB570600Block04352_04480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04352 screenB570600Boundary04480 screenB570600Rows04352_04480 :=
  screenB570600Block04352_04416.append screenB570600Block04416_04480

def screenB570600Rows04480_04544 : List CellEndpoint := screenB570600Rows04480_04512++screenB570600Rows04512_04544
theorem screenB570600Block04480_04544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04480 screenB570600Boundary04544 screenB570600Rows04480_04544 :=
  screenB570600Block04480_04512.append screenB570600Block04512_04544

def screenB570600Rows04544_04608 : List CellEndpoint := screenB570600Rows04544_04576++screenB570600Rows04576_04608
theorem screenB570600Block04544_04608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04544 screenB570600Boundary04608 screenB570600Rows04544_04608 :=
  screenB570600Block04544_04576.append screenB570600Block04576_04608

def screenB570600Rows04480_04608 : List CellEndpoint := screenB570600Rows04480_04544++screenB570600Rows04544_04608
theorem screenB570600Block04480_04608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04480 screenB570600Boundary04608 screenB570600Rows04480_04608 :=
  screenB570600Block04480_04544.append screenB570600Block04544_04608

def screenB570600Rows04352_04608 : List CellEndpoint := screenB570600Rows04352_04480++screenB570600Rows04480_04608
theorem screenB570600Block04352_04608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04352 screenB570600Boundary04608 screenB570600Rows04352_04608 :=
  screenB570600Block04352_04480.append screenB570600Block04480_04608

def screenB570600Rows04096_04608 : List CellEndpoint := screenB570600Rows04096_04352++screenB570600Rows04352_04608
theorem screenB570600Block04096_04608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary04608 screenB570600Rows04096_04608 :=
  screenB570600Block04096_04352.append screenB570600Block04352_04608

def screenB570600Rows04608_04672 : List CellEndpoint := screenB570600Rows04608_04640++screenB570600Rows04640_04672
theorem screenB570600Block04608_04672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04608 screenB570600Boundary04672 screenB570600Rows04608_04672 :=
  screenB570600Block04608_04640.append screenB570600Block04640_04672

def screenB570600Rows04672_04736 : List CellEndpoint := screenB570600Rows04672_04704++screenB570600Rows04704_04736
theorem screenB570600Block04672_04736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04672 screenB570600Boundary04736 screenB570600Rows04672_04736 :=
  screenB570600Block04672_04704.append screenB570600Block04704_04736

def screenB570600Rows04608_04736 : List CellEndpoint := screenB570600Rows04608_04672++screenB570600Rows04672_04736
theorem screenB570600Block04608_04736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04608 screenB570600Boundary04736 screenB570600Rows04608_04736 :=
  screenB570600Block04608_04672.append screenB570600Block04672_04736

def screenB570600Rows04736_04800 : List CellEndpoint := screenB570600Rows04736_04768++screenB570600Rows04768_04800
theorem screenB570600Block04736_04800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04736 screenB570600Boundary04800 screenB570600Rows04736_04800 :=
  screenB570600Block04736_04768.append screenB570600Block04768_04800

def screenB570600Rows04800_04864 : List CellEndpoint := screenB570600Rows04800_04832++screenB570600Rows04832_04864
theorem screenB570600Block04800_04864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04800 screenB570600Boundary04864 screenB570600Rows04800_04864 :=
  screenB570600Block04800_04832.append screenB570600Block04832_04864

def screenB570600Rows04736_04864 : List CellEndpoint := screenB570600Rows04736_04800++screenB570600Rows04800_04864
theorem screenB570600Block04736_04864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04736 screenB570600Boundary04864 screenB570600Rows04736_04864 :=
  screenB570600Block04736_04800.append screenB570600Block04800_04864

def screenB570600Rows04608_04864 : List CellEndpoint := screenB570600Rows04608_04736++screenB570600Rows04736_04864
theorem screenB570600Block04608_04864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04608 screenB570600Boundary04864 screenB570600Rows04608_04864 :=
  screenB570600Block04608_04736.append screenB570600Block04736_04864

def screenB570600Rows04864_04928 : List CellEndpoint := screenB570600Rows04864_04896++screenB570600Rows04896_04928
theorem screenB570600Block04864_04928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04864 screenB570600Boundary04928 screenB570600Rows04864_04928 :=
  screenB570600Block04864_04896.append screenB570600Block04896_04928

def screenB570600Rows04928_04992 : List CellEndpoint := screenB570600Rows04928_04960++screenB570600Rows04960_04992
theorem screenB570600Block04928_04992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04928 screenB570600Boundary04992 screenB570600Rows04928_04992 :=
  screenB570600Block04928_04960.append screenB570600Block04960_04992

def screenB570600Rows04864_04992 : List CellEndpoint := screenB570600Rows04864_04928++screenB570600Rows04928_04992
theorem screenB570600Block04864_04992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04864 screenB570600Boundary04992 screenB570600Rows04864_04992 :=
  screenB570600Block04864_04928.append screenB570600Block04928_04992

def screenB570600Rows04992_05056 : List CellEndpoint := screenB570600Rows04992_05024++screenB570600Rows05024_05056
theorem screenB570600Block04992_05056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04992 screenB570600Boundary05056 screenB570600Rows04992_05056 :=
  screenB570600Block04992_05024.append screenB570600Block05024_05056

def screenB570600Rows05056_05120 : List CellEndpoint := screenB570600Rows05056_05088++screenB570600Rows05088_05120
theorem screenB570600Block05056_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary05056 screenB570600Boundary05120 screenB570600Rows05056_05120 :=
  screenB570600Block05056_05088.append screenB570600Block05088_05120

def screenB570600Rows04992_05120 : List CellEndpoint := screenB570600Rows04992_05056++screenB570600Rows05056_05120
theorem screenB570600Block04992_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04992 screenB570600Boundary05120 screenB570600Rows04992_05120 :=
  screenB570600Block04992_05056.append screenB570600Block05056_05120

def screenB570600Rows04864_05120 : List CellEndpoint := screenB570600Rows04864_04992++screenB570600Rows04992_05120
theorem screenB570600Block04864_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04864 screenB570600Boundary05120 screenB570600Rows04864_05120 :=
  screenB570600Block04864_04992.append screenB570600Block04992_05120

def screenB570600Rows04608_05120 : List CellEndpoint := screenB570600Rows04608_04864++screenB570600Rows04864_05120
theorem screenB570600Block04608_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04608 screenB570600Boundary05120 screenB570600Rows04608_05120 :=
  screenB570600Block04608_04864.append screenB570600Block04864_05120

def screenB570600Rows04096_05120 : List CellEndpoint := screenB570600Rows04096_04608++screenB570600Rows04608_05120
theorem screenB570600Block04096_05120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary05120 screenB570600Rows04096_05120 :=
  screenB570600Block04096_04608.append screenB570600Block04608_05120

end V8.RealModel.ScreenGrid
