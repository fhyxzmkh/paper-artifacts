import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows03584_03616 : List CellEndpoint := [
  ⟨4200027,4442524⟩,
  ⟨4199901,4442404⟩,
  ⟨4199775,4442284⟩,
  ⟨4199648,4442164⟩,
  ⟨4199522,4442044⟩,
  ⟨4199396,4441924⟩,
  ⟨4199270,4441804⟩,
  ⟨4199144,4441684⟩,
  ⟨4199018,4441565⟩,
  ⟨4198892,4441445⟩,
  ⟨4198766,4441325⟩,
  ⟨4198640,4441205⟩,
  ⟨4198514,4441086⟩,
  ⟨4198388,4440966⟩,
  ⟨4198262,4440846⟩,
  ⟨4198136,4440727⟩,
  ⟨4198010,4440607⟩,
  ⟨4197884,4440488⟩,
  ⟨4197759,4440368⟩,
  ⟨4197633,4440249⟩,
  ⟨4197507,4440129⟩,
  ⟨4197382,4440010⟩,
  ⟨4197256,4439891⟩,
  ⟨4197130,4439771⟩,
  ⟨4197005,4439652⟩,
  ⟨4196879,4439533⟩,
  ⟨4196754,4439413⟩,
  ⟨4196628,4439294⟩,
  ⟨4196503,4439175⟩,
  ⟨4196377,4439056⟩,
  ⟨4196252,4438937⟩,
  ⟨4196127,4438818⟩
]

theorem screenA482200Block03584_03616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03584 screenA482200Boundary03616 screenA482200Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3584 screenA482200Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03616_03648 : List CellEndpoint := [
  ⟨4196001,4438698⟩,
  ⟨4195876,4438579⟩,
  ⟨4195751,4438460⟩,
  ⟨4195626,4438341⟩,
  ⟨4195500,4438222⟩,
  ⟨4195375,4438104⟩,
  ⟨4195250,4437985⟩,
  ⟨4195125,4437866⟩,
  ⟨4195000,4437747⟩,
  ⟨4194875,4437628⟩,
  ⟨4194750,4437509⟩,
  ⟨4194625,4437391⟩,
  ⟨4194500,4437272⟩,
  ⟨4194375,4437153⟩,
  ⟨4194250,4437034⟩,
  ⟨4194125,4436916⟩,
  ⟨4194000,4436797⟩,
  ⟨4193876,4436679⟩,
  ⟨4193751,4436560⟩,
  ⟨4193626,4436442⟩,
  ⟨4193501,4436323⟩,
  ⟨4193377,4436205⟩,
  ⟨4193252,4436086⟩,
  ⟨4193127,4435968⟩,
  ⟨4193003,4435850⟩,
  ⟨4192878,4435731⟩,
  ⟨4192754,4435613⟩,
  ⟨4192629,4435495⟩,
  ⟨4192505,4435376⟩,
  ⟨4192381,4435258⟩,
  ⟨4192256,4435140⟩,
  ⟨4192132,4435022⟩
]

theorem screenA482200Block03616_03648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03616 screenA482200Boundary03648 screenA482200Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3616 screenA482200Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03648_03680 : List CellEndpoint := [
  ⟨4192007,4434904⟩,
  ⟨4191883,4434786⟩,
  ⟨4191759,4434668⟩,
  ⟨4191635,4434550⟩,
  ⟨4191510,4434431⟩,
  ⟨4191386,4434314⟩,
  ⟨4191262,4434196⟩,
  ⟨4191138,4434078⟩,
  ⟨4191014,4433960⟩,
  ⟨4190890,4433842⟩,
  ⟨4190766,4433724⟩,
  ⟨4190642,4433606⟩,
  ⟨4190518,4433488⟩,
  ⟨4190394,4433371⟩,
  ⟨4190270,4433253⟩,
  ⟨4190146,4433135⟩,
  ⟨4190022,4433018⟩,
  ⟨4189899,4432900⟩,
  ⟨4189775,4432782⟩,
  ⟨4189651,4432665⟩,
  ⟨4189527,4432547⟩,
  ⟨4189404,4432430⟩,
  ⟨4189280,4432312⟩,
  ⟨4189156,4432195⟩,
  ⟨4189033,4432077⟩,
  ⟨4188909,4431960⟩,
  ⟨4188786,4431843⟩,
  ⟨4188662,4431725⟩,
  ⟨4188539,4431608⟩,
  ⟨4188415,4431491⟩,
  ⟨4188292,4431374⟩,
  ⟨4188168,4431256⟩
]

theorem screenA482200Block03648_03680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03648 screenA482200Boundary03680 screenA482200Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3648 screenA482200Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03680_03712 : List CellEndpoint := [
  ⟨4188045,4431139⟩,
  ⟨4187922,4431022⟩,
  ⟨4187798,4430905⟩,
  ⟨4187675,4430788⟩,
  ⟨4187552,4430671⟩,
  ⟨4187429,4430554⟩,
  ⟨4187306,4430437⟩,
  ⟨4187182,4430320⟩,
  ⟨4187059,4430203⟩,
  ⟨4186936,4430086⟩,
  ⟨4186813,4429969⟩,
  ⟨4186690,4429852⟩,
  ⟨4186567,4429735⟩,
  ⟨4186444,4429618⟩,
  ⟨4186321,4429502⟩,
  ⟨4186198,4429385⟩,
  ⟨4186075,4429268⟩,
  ⟨4185953,4429151⟩,
  ⟨4185830,4429035⟩,
  ⟨4185707,4428918⟩,
  ⟨4185584,4428801⟩,
  ⟨4185462,4428685⟩,
  ⟨4185339,4428568⟩,
  ⟨4185216,4428452⟩,
  ⟨4185094,4428335⟩,
  ⟨4184971,4428219⟩,
  ⟨4184848,4428102⟩,
  ⟨4184726,4427986⟩,
  ⟨4184603,4427870⟩,
  ⟨4184481,4427753⟩,
  ⟨4184358,4427637⟩,
  ⟨4184236,4427521⟩
]

theorem screenA482200Block03680_03712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03680 screenA482200Boundary03712 screenA482200Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3680 screenA482200Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03712_03744 : List CellEndpoint := [
  ⟨4184114,4427404⟩,
  ⟨4183991,4427288⟩,
  ⟨4183869,4427172⟩,
  ⟨4183747,4427056⟩,
  ⟨4183624,4426940⟩,
  ⟨4183502,4426823⟩,
  ⟨4183380,4426707⟩,
  ⟨4183258,4426591⟩,
  ⟨4183135,4426475⟩,
  ⟨4183013,4426359⟩,
  ⟨4182891,4426243⟩,
  ⟨4182769,4426127⟩,
  ⟨4182647,4426011⟩,
  ⟨4182525,4425895⟩,
  ⟨4182403,4425780⟩,
  ⟨4182281,4425664⟩,
  ⟨4182159,4425548⟩,
  ⟨4182037,4425432⟩,
  ⟨4181915,4425316⟩,
  ⟨4181794,4425201⟩,
  ⟨4181672,4425085⟩,
  ⟨4181550,4424969⟩,
  ⟨4181428,4424854⟩,
  ⟨4181307,4424738⟩,
  ⟨4181185,4424622⟩,
  ⟨4181063,4424507⟩,
  ⟨4180942,4424391⟩,
  ⟨4180820,4424276⟩,
  ⟨4180698,4424160⟩,
  ⟨4180577,4424045⟩,
  ⟨4180455,4423929⟩,
  ⟨4180334,4423814⟩
]

theorem screenA482200Block03712_03744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03712 screenA482200Boundary03744 screenA482200Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3712 screenA482200Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03744_03776 : List CellEndpoint := [
  ⟨4180212,4423699⟩,
  ⟨4180091,4423583⟩,
  ⟨4179970,4423468⟩,
  ⟨4179848,4423353⟩,
  ⟨4179727,4423238⟩,
  ⟨4179606,4423122⟩,
  ⟨4179484,4423007⟩,
  ⟨4179363,4422892⟩,
  ⟨4179242,4422777⟩,
  ⟨4179121,4422662⟩,
  ⟨4179000,4422547⟩,
  ⟨4178878,4422432⟩,
  ⟨4178757,4422316⟩,
  ⟨4178636,4422201⟩,
  ⟨4178515,4422087⟩,
  ⟨4178394,4421972⟩,
  ⟨4178273,4421857⟩,
  ⟨4178152,4421742⟩,
  ⟨4178031,4421627⟩,
  ⟨4177910,4421512⟩,
  ⟨4177790,4421397⟩,
  ⟨4177669,4421282⟩,
  ⟨4177548,4421168⟩,
  ⟨4177427,4421053⟩,
  ⟨4177306,4420938⟩,
  ⟨4177186,4420824⟩,
  ⟨4177065,4420709⟩,
  ⟨4176944,4420594⟩,
  ⟨4176824,4420480⟩,
  ⟨4176703,4420365⟩,
  ⟨4176582,4420251⟩,
  ⟨4176462,4420136⟩
]

theorem screenA482200Block03744_03776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03744 screenA482200Boundary03776 screenA482200Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3744 screenA482200Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03776_03808 : List CellEndpoint := [
  ⟨4176341,4420022⟩,
  ⟨4176221,4419907⟩,
  ⟨4176100,4419793⟩,
  ⟨4175980,4419679⟩,
  ⟨4175860,4419564⟩,
  ⟨4175739,4419450⟩,
  ⟨4175619,4419335⟩,
  ⟨4175498,4419221⟩,
  ⟨4175378,4419107⟩,
  ⟨4175258,4418993⟩,
  ⟨4175138,4418879⟩,
  ⟨4175017,4418764⟩,
  ⟨4174897,4418650⟩,
  ⟨4174777,4418536⟩,
  ⟨4174657,4418422⟩,
  ⟨4174537,4418308⟩,
  ⟨4174417,4418194⟩,
  ⟨4174297,4418080⟩,
  ⟨4174177,4417966⟩,
  ⟨4174057,4417852⟩,
  ⟨4173937,4417738⟩,
  ⟨4173817,4417624⟩,
  ⟨4173697,4417510⟩,
  ⟨4173577,4417396⟩,
  ⟨4173457,4417283⟩,
  ⟨4173338,4417169⟩,
  ⟨4173218,4417055⟩,
  ⟨4173098,4416941⟩,
  ⟨4172978,4416828⟩,
  ⟨4172859,4416714⟩,
  ⟨4172739,4416600⟩,
  ⟨4172619,4416487⟩
]

theorem screenA482200Block03776_03808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03776 screenA482200Boundary03808 screenA482200Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3776 screenA482200Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03808_03840 : List CellEndpoint := [
  ⟨4172500,4416373⟩,
  ⟨4172380,4416260⟩,
  ⟨4172261,4416146⟩,
  ⟨4172141,4416032⟩,
  ⟨4172021,4415919⟩,
  ⟨4171902,4415806⟩,
  ⟨4171783,4415692⟩,
  ⟨4171663,4415579⟩,
  ⟨4171544,4415465⟩,
  ⟨4171424,4415352⟩,
  ⟨4171305,4415239⟩,
  ⟨4171186,4415125⟩,
  ⟨4171066,4415012⟩,
  ⟨4170947,4414899⟩,
  ⟨4170828,4414786⟩,
  ⟨4170709,4414672⟩,
  ⟨4170590,4414559⟩,
  ⟨4170471,4414446⟩,
  ⟨4170351,4414333⟩,
  ⟨4170232,4414220⟩,
  ⟨4170113,4414107⟩,
  ⟨4169994,4413994⟩,
  ⟨4169875,4413881⟩,
  ⟨4169756,4413768⟩,
  ⟨4169637,4413655⟩,
  ⟨4169518,4413542⟩,
  ⟨4169400,4413429⟩,
  ⟨4169281,4413316⟩,
  ⟨4169162,4413203⟩,
  ⟨4169043,4413091⟩,
  ⟨4168924,4412978⟩,
  ⟨4168806,4412865⟩
]

theorem screenA482200Block03808_03840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03808 screenA482200Boundary03840 screenA482200Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3808 screenA482200Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03840_03872 : List CellEndpoint := [
  ⟨4168687,4412752⟩,
  ⟨4168568,4412640⟩,
  ⟨4168450,4412527⟩,
  ⟨4168331,4412414⟩,
  ⟨4168212,4412302⟩,
  ⟨4168094,4412189⟩,
  ⟨4167975,4412076⟩,
  ⟨4167857,4411964⟩,
  ⟨4167738,4411851⟩,
  ⟨4167620,4411739⟩,
  ⟨4167501,4411626⟩,
  ⟨4167383,4411514⟩,
  ⟨4167264,4411402⟩,
  ⟨4167146,4411289⟩,
  ⟨4167028,4411177⟩,
  ⟨4166910,4411064⟩,
  ⟨4166791,4410952⟩,
  ⟨4166673,4410840⟩,
  ⟨4166555,4410728⟩,
  ⟨4166437,4410615⟩,
  ⟨4166318,4410503⟩,
  ⟨4166200,4410391⟩,
  ⟨4166082,4410279⟩,
  ⟨4165964,4410167⟩,
  ⟨4165846,4410055⟩,
  ⟨4165728,4409943⟩,
  ⟨4165610,4409830⟩,
  ⟨4165492,4409718⟩,
  ⟨4165374,4409606⟩,
  ⟨4165256,4409494⟩,
  ⟨4165138,4409383⟩,
  ⟨4165020,4409271⟩
]

theorem screenA482200Block03840_03872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03840 screenA482200Boundary03872 screenA482200Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3840 screenA482200Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03872_03904 : List CellEndpoint := [
  ⟨4164903,4409159⟩,
  ⟨4164785,4409047⟩,
  ⟨4164667,4408935⟩,
  ⟨4164549,4408823⟩,
  ⟨4164432,4408711⟩,
  ⟨4164314,4408600⟩,
  ⟨4164196,4408488⟩,
  ⟨4164079,4408376⟩,
  ⟨4163961,4408265⟩,
  ⟨4163843,4408153⟩,
  ⟨4163726,4408041⟩,
  ⟨4163608,4407930⟩,
  ⟨4163491,4407818⟩,
  ⟨4163373,4407707⟩,
  ⟨4163256,4407595⟩,
  ⟨4163138,4407484⟩,
  ⟨4163021,4407372⟩,
  ⟨4162904,4407261⟩,
  ⟨4162786,4407149⟩,
  ⟨4162669,4407038⟩,
  ⟨4162552,4406927⟩,
  ⟨4162435,4406815⟩,
  ⟨4162317,4406704⟩,
  ⟨4162200,4406593⟩,
  ⟨4162083,4406481⟩,
  ⟨4161966,4406370⟩,
  ⟨4161849,4406259⟩,
  ⟨4161732,4406148⟩,
  ⟨4161614,4406037⟩,
  ⟨4161497,4405925⟩,
  ⟨4161380,4405814⟩,
  ⟨4161263,4405703⟩
]

theorem screenA482200Block03872_03904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03872 screenA482200Boundary03904 screenA482200Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3872 screenA482200Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03904_03936 : List CellEndpoint := [
  ⟨4161146,4405592⟩,
  ⟨4161030,4405481⟩,
  ⟨4160913,4405370⟩,
  ⟨4160796,4405259⟩,
  ⟨4160679,4405148⟩,
  ⟨4160562,4405037⟩,
  ⟨4160445,4404926⟩,
  ⟨4160328,4404816⟩,
  ⟨4160212,4404705⟩,
  ⟨4160095,4404594⟩,
  ⟨4159978,4404483⟩,
  ⟨4159862,4404372⟩,
  ⟨4159745,4404262⟩,
  ⟨4159628,4404151⟩,
  ⟨4159512,4404040⟩,
  ⟨4159395,4403929⟩,
  ⟨4159279,4403819⟩,
  ⟨4159162,4403708⟩,
  ⟨4159046,4403598⟩,
  ⟨4158929,4403487⟩,
  ⟨4158813,4403377⟩,
  ⟨4158696,4403266⟩,
  ⟨4158580,4403156⟩,
  ⟨4158464,4403045⟩,
  ⟨4158347,4402935⟩,
  ⟨4158231,4402824⟩,
  ⟨4158115,4402714⟩,
  ⟨4157999,4402603⟩,
  ⟨4157882,4402493⟩,
  ⟨4157766,4402383⟩,
  ⟨4157650,4402273⟩,
  ⟨4157534,4402162⟩
]

theorem screenA482200Block03904_03936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03904 screenA482200Boundary03936 screenA482200Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3904 screenA482200Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03936_03968 : List CellEndpoint := [
  ⟨4157418,4402052⟩,
  ⟨4157302,4401942⟩,
  ⟨4157186,4401832⟩,
  ⟨4157070,4401722⟩,
  ⟨4156954,4401611⟩,
  ⟨4156838,4401501⟩,
  ⟨4156722,4401391⟩,
  ⟨4156606,4401281⟩,
  ⟨4156490,4401171⟩,
  ⟨4156374,4401061⟩,
  ⟨4156258,4400951⟩,
  ⟨4156142,4400841⟩,
  ⟨4156027,4400731⟩,
  ⟨4155911,4400621⟩,
  ⟨4155795,4400512⟩,
  ⟨4155679,4400402⟩,
  ⟨4155564,4400292⟩,
  ⟨4155448,4400182⟩,
  ⟨4155333,4400072⟩,
  ⟨4155217,4399963⟩,
  ⟨4155101,4399853⟩,
  ⟨4154986,4399743⟩,
  ⟨4154870,4399633⟩,
  ⟨4154755,4399524⟩,
  ⟨4154639,4399414⟩,
  ⟨4154524,4399305⟩,
  ⟨4154408,4399195⟩,
  ⟨4154293,4399085⟩,
  ⟨4154178,4398976⟩,
  ⟨4154062,4398866⟩,
  ⟨4153947,4398757⟩,
  ⟨4153832,4398648⟩
]

theorem screenA482200Block03936_03968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03936 screenA482200Boundary03968 screenA482200Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3936 screenA482200Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03968_04000 : List CellEndpoint := [
  ⟨4153716,4398538⟩,
  ⟨4153601,4398429⟩,
  ⟨4153486,4398319⟩,
  ⟨4153371,4398210⟩,
  ⟨4153256,4398101⟩,
  ⟨4153141,4397991⟩,
  ⟨4153025,4397882⟩,
  ⟨4152910,4397773⟩,
  ⟨4152795,4397664⟩,
  ⟨4152680,4397554⟩,
  ⟨4152565,4397445⟩,
  ⟨4152450,4397336⟩,
  ⟨4152335,4397227⟩,
  ⟨4152220,4397118⟩,
  ⟨4152106,4397009⟩,
  ⟨4151991,4396900⟩,
  ⟨4151876,4396791⟩,
  ⟨4151761,4396682⟩,
  ⟨4151646,4396573⟩,
  ⟨4151531,4396464⟩,
  ⟨4151417,4396355⟩,
  ⟨4151302,4396246⟩,
  ⟨4151187,4396137⟩,
  ⟨4151073,4396028⟩,
  ⟨4150958,4395919⟩,
  ⟨4150843,4395811⟩,
  ⟨4150729,4395702⟩,
  ⟨4150614,4395593⟩,
  ⟨4150500,4395484⟩,
  ⟨4150385,4395376⟩,
  ⟨4150271,4395267⟩,
  ⟨4150156,4395158⟩
]

theorem screenA482200Block03968_04000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03968 screenA482200Boundary04000 screenA482200Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 3968 screenA482200Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04000_04032 : List CellEndpoint := [
  ⟨4150042,4395050⟩,
  ⟨4149927,4394941⟩,
  ⟨4149813,4394833⟩,
  ⟨4149699,4394724⟩,
  ⟨4149584,4394616⟩,
  ⟨4149470,4394507⟩,
  ⟨4149356,4394399⟩,
  ⟨4149242,4394290⟩,
  ⟨4149127,4394182⟩,
  ⟨4149013,4394073⟩,
  ⟨4148899,4393965⟩,
  ⟨4148785,4393857⟩,
  ⟨4148671,4393748⟩,
  ⟨4148557,4393640⟩,
  ⟨4148442,4393532⟩,
  ⟨4148328,4393423⟩,
  ⟨4148214,4393315⟩,
  ⟨4148100,4393207⟩,
  ⟨4147986,4393099⟩,
  ⟨4147872,4392991⟩,
  ⟨4147759,4392882⟩,
  ⟨4147645,4392774⟩,
  ⟨4147531,4392666⟩,
  ⟨4147417,4392558⟩,
  ⟨4147303,4392450⟩,
  ⟨4147189,4392342⟩,
  ⟨4147076,4392234⟩,
  ⟨4146962,4392126⟩,
  ⟨4146848,4392018⟩,
  ⟨4146734,4391910⟩,
  ⟨4146621,4391802⟩,
  ⟨4146507,4391695⟩
]

theorem screenA482200Block04000_04032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04000 screenA482200Boundary04032 screenA482200Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4000 screenA482200Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04032_04064 : List CellEndpoint := [
  ⟨4146394,4391587⟩,
  ⟨4146280,4391479⟩,
  ⟨4146166,4391371⟩,
  ⟨4146053,4391263⟩,
  ⟨4145939,4391156⟩,
  ⟨4145826,4391048⟩,
  ⟨4145712,4390940⟩,
  ⟨4145599,4390833⟩,
  ⟨4145486,4390725⟩,
  ⟨4145372,4390617⟩,
  ⟨4145259,4390510⟩,
  ⟨4145145,4390402⟩,
  ⟨4145032,4390295⟩,
  ⟨4144919,4390187⟩,
  ⟨4144806,4390080⟩,
  ⟨4144692,4389972⟩,
  ⟨4144579,4389865⟩,
  ⟨4144466,4389757⟩,
  ⟨4144353,4389650⟩,
  ⟨4144240,4389542⟩,
  ⟨4144127,4389435⟩,
  ⟨4144013,4389328⟩,
  ⟨4143900,4389220⟩,
  ⟨4143787,4389113⟩,
  ⟨4143674,4389006⟩,
  ⟨4143561,4388899⟩,
  ⟨4143448,4388791⟩,
  ⟨4143335,4388684⟩,
  ⟨4143223,4388577⟩,
  ⟨4143110,4388470⟩,
  ⟨4142997,4388363⟩,
  ⟨4142884,4388256⟩
]

theorem screenA482200Block04032_04064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04032 screenA482200Boundary04064 screenA482200Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4032 screenA482200Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04064_04096 : List CellEndpoint := [
  ⟨4142771,4388149⟩,
  ⟨4142658,4388042⟩,
  ⟨4142546,4387935⟩,
  ⟨4142433,4387828⟩,
  ⟨4142320,4387721⟩,
  ⟨4142208,4387614⟩,
  ⟨4142095,4387507⟩,
  ⟨4141982,4387400⟩,
  ⟨4141870,4387293⟩,
  ⟨4141757,4387186⟩,
  ⟨4141644,4387079⟩,
  ⟨4141532,4386972⟩,
  ⟨4141419,4386866⟩,
  ⟨4141307,4386759⟩,
  ⟨4141194,4386652⟩,
  ⟨4141082,4386545⟩,
  ⟨4140970,4386439⟩,
  ⟨4140857,4386332⟩,
  ⟨4140745,4386226⟩,
  ⟨4140633,4386119⟩,
  ⟨4140520,4386012⟩,
  ⟨4140408,4385906⟩,
  ⟨4140296,4385799⟩,
  ⟨4140183,4385693⟩,
  ⟨4140071,4385586⟩,
  ⟨4139959,4385480⟩,
  ⟨4139847,4385373⟩,
  ⟨4139735,4385267⟩,
  ⟨4139623,4385160⟩,
  ⟨4139511,4385054⟩,
  ⟨4139398,4384948⟩,
  ⟨4139286,4384841⟩
]

theorem screenA482200Block04064_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04064 screenA482200Boundary04096 screenA482200Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4064 screenA482200Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows03584_03648 : List CellEndpoint := screenA482200Rows03584_03616++screenA482200Rows03616_03648
theorem screenA482200Block03584_03648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03584 screenA482200Boundary03648 screenA482200Rows03584_03648 :=
  screenA482200Block03584_03616.append screenA482200Block03616_03648

def screenA482200Rows03648_03712 : List CellEndpoint := screenA482200Rows03648_03680++screenA482200Rows03680_03712
theorem screenA482200Block03648_03712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03648 screenA482200Boundary03712 screenA482200Rows03648_03712 :=
  screenA482200Block03648_03680.append screenA482200Block03680_03712

def screenA482200Rows03584_03712 : List CellEndpoint := screenA482200Rows03584_03648++screenA482200Rows03648_03712
theorem screenA482200Block03584_03712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03584 screenA482200Boundary03712 screenA482200Rows03584_03712 :=
  screenA482200Block03584_03648.append screenA482200Block03648_03712

def screenA482200Rows03712_03776 : List CellEndpoint := screenA482200Rows03712_03744++screenA482200Rows03744_03776
theorem screenA482200Block03712_03776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03712 screenA482200Boundary03776 screenA482200Rows03712_03776 :=
  screenA482200Block03712_03744.append screenA482200Block03744_03776

def screenA482200Rows03776_03840 : List CellEndpoint := screenA482200Rows03776_03808++screenA482200Rows03808_03840
theorem screenA482200Block03776_03840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03776 screenA482200Boundary03840 screenA482200Rows03776_03840 :=
  screenA482200Block03776_03808.append screenA482200Block03808_03840

def screenA482200Rows03712_03840 : List CellEndpoint := screenA482200Rows03712_03776++screenA482200Rows03776_03840
theorem screenA482200Block03712_03840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03712 screenA482200Boundary03840 screenA482200Rows03712_03840 :=
  screenA482200Block03712_03776.append screenA482200Block03776_03840

def screenA482200Rows03584_03840 : List CellEndpoint := screenA482200Rows03584_03712++screenA482200Rows03712_03840
theorem screenA482200Block03584_03840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03584 screenA482200Boundary03840 screenA482200Rows03584_03840 :=
  screenA482200Block03584_03712.append screenA482200Block03712_03840

def screenA482200Rows03840_03904 : List CellEndpoint := screenA482200Rows03840_03872++screenA482200Rows03872_03904
theorem screenA482200Block03840_03904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03840 screenA482200Boundary03904 screenA482200Rows03840_03904 :=
  screenA482200Block03840_03872.append screenA482200Block03872_03904

def screenA482200Rows03904_03968 : List CellEndpoint := screenA482200Rows03904_03936++screenA482200Rows03936_03968
theorem screenA482200Block03904_03968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03904 screenA482200Boundary03968 screenA482200Rows03904_03968 :=
  screenA482200Block03904_03936.append screenA482200Block03936_03968

def screenA482200Rows03840_03968 : List CellEndpoint := screenA482200Rows03840_03904++screenA482200Rows03904_03968
theorem screenA482200Block03840_03968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03840 screenA482200Boundary03968 screenA482200Rows03840_03968 :=
  screenA482200Block03840_03904.append screenA482200Block03904_03968

def screenA482200Rows03968_04032 : List CellEndpoint := screenA482200Rows03968_04000++screenA482200Rows04000_04032
theorem screenA482200Block03968_04032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03968 screenA482200Boundary04032 screenA482200Rows03968_04032 :=
  screenA482200Block03968_04000.append screenA482200Block04000_04032

def screenA482200Rows04032_04096 : List CellEndpoint := screenA482200Rows04032_04064++screenA482200Rows04064_04096
theorem screenA482200Block04032_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04032 screenA482200Boundary04096 screenA482200Rows04032_04096 :=
  screenA482200Block04032_04064.append screenA482200Block04064_04096

def screenA482200Rows03968_04096 : List CellEndpoint := screenA482200Rows03968_04032++screenA482200Rows04032_04096
theorem screenA482200Block03968_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03968 screenA482200Boundary04096 screenA482200Rows03968_04096 :=
  screenA482200Block03968_04032.append screenA482200Block04032_04096

def screenA482200Rows03840_04096 : List CellEndpoint := screenA482200Rows03840_03968++screenA482200Rows03968_04096
theorem screenA482200Block03840_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03840 screenA482200Boundary04096 screenA482200Rows03840_04096 :=
  screenA482200Block03840_03968.append screenA482200Block03968_04096

def screenA482200Rows03584_04096 : List CellEndpoint := screenA482200Rows03584_03840++screenA482200Rows03840_04096
theorem screenA482200Block03584_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03584 screenA482200Boundary04096 screenA482200Rows03584_04096 :=
  screenA482200Block03584_03840.append screenA482200Block03840_04096

end V8.RealModel.ScreenGrid
