import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows03072_03104 : List CellEndpoint := [
  ⟨3950346,4205980⟩,
  ⟨3950190,4205833⟩,
  ⟨3950034,4205686⟩,
  ⟨3949879,4205539⟩,
  ⟨3949723,4205392⟩,
  ⟨3949567,4205245⟩,
  ⟨3949412,4205098⟩,
  ⟨3949256,4204951⟩,
  ⟨3949101,4204804⟩,
  ⟨3948946,4204657⟩,
  ⟨3948790,4204510⟩,
  ⟨3948635,4204364⟩,
  ⟨3948480,4204217⟩,
  ⟨3948324,4204070⟩,
  ⟨3948169,4203924⟩,
  ⟨3948014,4203777⟩,
  ⟨3947859,4203630⟩,
  ⟨3947704,4203484⟩,
  ⟨3947549,4203337⟩,
  ⟨3947394,4203191⟩,
  ⟨3947239,4203045⟩,
  ⟨3947084,4202898⟩,
  ⟨3946930,4202752⟩,
  ⟨3946775,4202606⟩,
  ⟨3946620,4202460⟩,
  ⟨3946465,4202313⟩,
  ⟨3946311,4202167⟩,
  ⟨3946156,4202021⟩,
  ⟨3946002,4201875⟩,
  ⟨3945847,4201729⟩,
  ⟨3945693,4201583⟩,
  ⟨3945538,4201437⟩
]

theorem screenA130300Block03072_03104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary03104 screenA130300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3072 screenA130300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03104_03136 : List CellEndpoint := [
  ⟨3945384,4201291⟩,
  ⟨3945230,4201146⟩,
  ⟨3945075,4201000⟩,
  ⟨3944921,4200854⟩,
  ⟨3944767,4200708⟩,
  ⟨3944613,4200563⟩,
  ⟨3944459,4200417⟩,
  ⟨3944305,4200272⟩,
  ⟨3944151,4200126⟩,
  ⟨3943997,4199981⟩,
  ⟨3943843,4199835⟩,
  ⟨3943689,4199690⟩,
  ⟨3943535,4199544⟩,
  ⟨3943381,4199399⟩,
  ⟨3943228,4199254⟩,
  ⟨3943074,4199108⟩,
  ⟨3942920,4198963⟩,
  ⟨3942767,4198818⟩,
  ⟨3942613,4198673⟩,
  ⟨3942460,4198528⟩,
  ⟨3942306,4198383⟩,
  ⟨3942153,4198238⟩,
  ⟨3941999,4198093⟩,
  ⟨3941846,4197948⟩,
  ⟨3941693,4197803⟩,
  ⟨3941539,4197658⟩,
  ⟨3941386,4197514⟩,
  ⟨3941233,4197369⟩,
  ⟨3941080,4197224⟩,
  ⟨3940927,4197080⟩,
  ⟨3940774,4196935⟩,
  ⟨3940621,4196790⟩
]

theorem screenA130300Block03104_03136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03104 screenA130300Boundary03136 screenA130300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3104 screenA130300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03136_03168 : List CellEndpoint := [
  ⟨3940468,4196646⟩,
  ⟨3940315,4196501⟩,
  ⟨3940162,4196357⟩,
  ⟨3940009,4196213⟩,
  ⟨3939856,4196068⟩,
  ⟨3939704,4195924⟩,
  ⟨3939551,4195780⟩,
  ⟨3939398,4195635⟩,
  ⟨3939246,4195491⟩,
  ⟨3939093,4195347⟩,
  ⟨3938941,4195203⟩,
  ⟨3938788,4195059⟩,
  ⟨3938636,4194915⟩,
  ⟨3938483,4194771⟩,
  ⟨3938331,4194627⟩,
  ⟨3938179,4194483⟩,
  ⟨3938026,4194339⟩,
  ⟨3937874,4194195⟩,
  ⟨3937722,4194052⟩,
  ⟨3937570,4193908⟩,
  ⟨3937418,4193764⟩,
  ⟨3937266,4193620⟩,
  ⟨3937114,4193477⟩,
  ⟨3936962,4193333⟩,
  ⟨3936810,4193190⟩,
  ⟨3936658,4193046⟩,
  ⟨3936506,4192903⟩,
  ⟨3936354,4192759⟩,
  ⟨3936202,4192616⟩,
  ⟨3936051,4192473⟩,
  ⟨3935899,4192329⟩,
  ⟨3935747,4192186⟩
]

theorem screenA130300Block03136_03168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03136 screenA130300Boundary03168 screenA130300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3136 screenA130300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03168_03200 : List CellEndpoint := [
  ⟨3935596,4192043⟩,
  ⟨3935444,4191900⟩,
  ⟨3935293,4191757⟩,
  ⟨3935141,4191614⟩,
  ⟨3934990,4191470⟩,
  ⟨3934839,4191327⟩,
  ⟨3934687,4191184⟩,
  ⟨3934536,4191042⟩,
  ⟨3934385,4190899⟩,
  ⟨3934234,4190756⟩,
  ⟨3934082,4190613⟩,
  ⟨3933931,4190470⟩,
  ⟨3933780,4190328⟩,
  ⟨3933629,4190185⟩,
  ⟨3933478,4190042⟩,
  ⟨3933327,4189900⟩,
  ⟨3933176,4189757⟩,
  ⟨3933025,4189615⟩,
  ⟨3932875,4189472⟩,
  ⟨3932724,4189330⟩,
  ⟨3932573,4189187⟩,
  ⟨3932422,4189045⟩,
  ⟨3932272,4188903⟩,
  ⟨3932121,4188760⟩,
  ⟨3931971,4188618⟩,
  ⟨3931820,4188476⟩,
  ⟨3931670,4188334⟩,
  ⟨3931519,4188192⟩,
  ⟨3931369,4188050⟩,
  ⟨3931218,4187907⟩,
  ⟨3931068,4187765⟩,
  ⟨3930918,4187624⟩
]

theorem screenA130300Block03168_03200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03168 screenA130300Boundary03200 screenA130300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3168 screenA130300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03200_03232 : List CellEndpoint := [
  ⟨3930768,4187482⟩,
  ⟨3930617,4187340⟩,
  ⟨3930467,4187198⟩,
  ⟨3930317,4187056⟩,
  ⟨3930167,4186914⟩,
  ⟨3930017,4186773⟩,
  ⟨3929867,4186631⟩,
  ⟨3929717,4186489⟩,
  ⟨3929567,4186348⟩,
  ⟨3929417,4186206⟩,
  ⟨3929268,4186065⟩,
  ⟨3929118,4185923⟩,
  ⟨3928968,4185782⟩,
  ⟨3928818,4185640⟩,
  ⟨3928669,4185499⟩,
  ⟨3928519,4185358⟩,
  ⟨3928370,4185216⟩,
  ⟨3928220,4185075⟩,
  ⟨3928070,4184934⟩,
  ⟨3927921,4184793⟩,
  ⟨3927772,4184652⟩,
  ⟨3927622,4184511⟩,
  ⟨3927473,4184370⟩,
  ⟨3927324,4184229⟩,
  ⟨3927174,4184088⟩,
  ⟨3927025,4183947⟩,
  ⟨3926876,4183806⟩,
  ⟨3926727,4183665⟩,
  ⟨3926578,4183524⟩,
  ⟨3926429,4183383⟩,
  ⟨3926280,4183243⟩,
  ⟨3926131,4183102⟩
]

theorem screenA130300Block03200_03232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03200 screenA130300Boundary03232 screenA130300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3200 screenA130300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03232_03264 : List CellEndpoint := [
  ⟨3925982,4182961⟩,
  ⟨3925833,4182821⟩,
  ⟨3925684,4182680⟩,
  ⟨3925536,4182540⟩,
  ⟨3925387,4182399⟩,
  ⟨3925238,4182259⟩,
  ⟨3925089,4182118⟩,
  ⟨3924941,4181978⟩,
  ⟨3924792,4181838⟩,
  ⟨3924644,4181697⟩,
  ⟨3924495,4181557⟩,
  ⟨3924347,4181417⟩,
  ⟨3924198,4181277⟩,
  ⟨3924050,4181136⟩,
  ⟨3923902,4180996⟩,
  ⟨3923753,4180856⟩,
  ⟨3923605,4180716⟩,
  ⟨3923457,4180576⟩,
  ⟨3923309,4180436⟩,
  ⟨3923161,4180296⟩,
  ⟨3923012,4180157⟩,
  ⟨3922864,4180017⟩,
  ⟨3922716,4179877⟩,
  ⟨3922568,4179737⟩,
  ⟨3922420,4179597⟩,
  ⟨3922273,4179458⟩,
  ⟨3922125,4179318⟩,
  ⟨3921977,4179179⟩,
  ⟨3921829,4179039⟩,
  ⟨3921681,4178899⟩,
  ⟨3921534,4178760⟩,
  ⟨3921386,4178621⟩
]

theorem screenA130300Block03232_03264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03232 screenA130300Boundary03264 screenA130300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3232 screenA130300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03264_03296 : List CellEndpoint := [
  ⟨3921238,4178481⟩,
  ⟨3921091,4178342⟩,
  ⟨3920943,4178202⟩,
  ⟨3920796,4178063⟩,
  ⟨3920648,4177924⟩,
  ⟨3920501,4177785⟩,
  ⟨3920354,4177645⟩,
  ⟨3920206,4177506⟩,
  ⟨3920059,4177367⟩,
  ⟨3919912,4177228⟩,
  ⟨3919765,4177089⟩,
  ⟨3919617,4176950⟩,
  ⟨3919470,4176811⟩,
  ⟨3919323,4176672⟩,
  ⟨3919176,4176533⟩,
  ⟨3919029,4176395⟩,
  ⟨3918882,4176256⟩,
  ⟨3918735,4176117⟩,
  ⟨3918588,4175978⟩,
  ⟨3918441,4175840⟩,
  ⟨3918295,4175701⟩,
  ⟨3918148,4175562⟩,
  ⟨3918001,4175424⟩,
  ⟨3917854,4175285⟩,
  ⟨3917708,4175147⟩,
  ⟨3917561,4175008⟩,
  ⟨3917415,4174870⟩,
  ⟨3917268,4174732⟩,
  ⟨3917122,4174593⟩,
  ⟨3916975,4174455⟩,
  ⟨3916829,4174317⟩,
  ⟨3916682,4174179⟩
]

theorem screenA130300Block03264_03296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03264 screenA130300Boundary03296 screenA130300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3264 screenA130300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03296_03328 : List CellEndpoint := [
  ⟨3916536,4174040⟩,
  ⟨3916390,4173902⟩,
  ⟨3916243,4173764⟩,
  ⟨3916097,4173626⟩,
  ⟨3915951,4173488⟩,
  ⟨3915805,4173350⟩,
  ⟨3915659,4173212⟩,
  ⟨3915513,4173074⟩,
  ⟨3915367,4172936⟩,
  ⟨3915221,4172798⟩,
  ⟨3915075,4172661⟩,
  ⟨3914929,4172523⟩,
  ⟨3914783,4172385⟩,
  ⟨3914637,4172247⟩,
  ⟨3914491,4172110⟩,
  ⟨3914346,4171972⟩,
  ⟨3914200,4171835⟩,
  ⟨3914054,4171697⟩,
  ⟨3913909,4171559⟩,
  ⟨3913763,4171422⟩,
  ⟨3913618,4171285⟩,
  ⟨3913472,4171147⟩,
  ⟨3913327,4171010⟩,
  ⟨3913181,4170872⟩,
  ⟨3913036,4170735⟩,
  ⟨3912890,4170598⟩,
  ⟨3912745,4170461⟩,
  ⟨3912600,4170324⟩,
  ⟨3912455,4170186⟩,
  ⟨3912309,4170049⟩,
  ⟨3912164,4169912⟩,
  ⟨3912019,4169775⟩
]

theorem screenA130300Block03296_03328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03296 screenA130300Boundary03328 screenA130300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3296 screenA130300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03328_03360 : List CellEndpoint := [
  ⟨3911874,4169638⟩,
  ⟨3911729,4169501⟩,
  ⟨3911584,4169364⟩,
  ⟨3911439,4169228⟩,
  ⟨3911294,4169091⟩,
  ⟨3911149,4168954⟩,
  ⟨3911004,4168817⟩,
  ⟨3910860,4168680⟩,
  ⟨3910715,4168544⟩,
  ⟨3910570,4168407⟩,
  ⟨3910425,4168270⟩,
  ⟨3910281,4168134⟩,
  ⟨3910136,4167997⟩,
  ⟨3909991,4167861⟩,
  ⟨3909847,4167724⟩,
  ⟨3909702,4167588⟩,
  ⟨3909558,4167451⟩,
  ⟨3909413,4167315⟩,
  ⟨3909269,4167179⟩,
  ⟨3909125,4167043⟩,
  ⟨3908980,4166906⟩,
  ⟨3908836,4166770⟩,
  ⟨3908692,4166634⟩,
  ⟨3908548,4166498⟩,
  ⟨3908404,4166362⟩,
  ⟨3908259,4166226⟩,
  ⟨3908115,4166090⟩,
  ⟨3907971,4165954⟩,
  ⟨3907827,4165818⟩,
  ⟨3907683,4165682⟩,
  ⟨3907539,4165546⟩,
  ⟨3907396,4165410⟩
]

theorem screenA130300Block03328_03360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03328 screenA130300Boundary03360 screenA130300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3328 screenA130300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03360_03392 : List CellEndpoint := [
  ⟨3907252,4165274⟩,
  ⟨3907108,4165138⟩,
  ⟨3906964,4165003⟩,
  ⟨3906820,4164867⟩,
  ⟨3906677,4164731⟩,
  ⟨3906533,4164596⟩,
  ⟨3906389,4164460⟩,
  ⟨3906246,4164324⟩,
  ⟨3906102,4164189⟩,
  ⟨3905959,4164053⟩,
  ⟨3905815,4163918⟩,
  ⟨3905672,4163783⟩,
  ⟨3905528,4163647⟩,
  ⟨3905385,4163512⟩,
  ⟨3905242,4163377⟩,
  ⟨3905098,4163241⟩,
  ⟨3904955,4163106⟩,
  ⟨3904812,4162971⟩,
  ⟨3904669,4162836⟩,
  ⟨3904526,4162701⟩,
  ⟨3904382,4162565⟩,
  ⟨3904239,4162430⟩,
  ⟨3904096,4162295⟩,
  ⟨3903953,4162160⟩,
  ⟨3903810,4162025⟩,
  ⟨3903668,4161891⟩,
  ⟨3903525,4161756⟩,
  ⟨3903382,4161621⟩,
  ⟨3903239,4161486⟩,
  ⟨3903096,4161351⟩,
  ⟨3902954,4161217⟩,
  ⟨3902811,4161082⟩
]

theorem screenA130300Block03360_03392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03360 screenA130300Boundary03392 screenA130300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3360 screenA130300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03392_03424 : List CellEndpoint := [
  ⟨3902668,4160947⟩,
  ⟨3902526,4160813⟩,
  ⟨3902383,4160678⟩,
  ⟨3902240,4160543⟩,
  ⟨3902098,4160409⟩,
  ⟨3901956,4160274⟩,
  ⟨3901813,4160140⟩,
  ⟨3901671,4160006⟩,
  ⟨3901528,4159871⟩,
  ⟨3901386,4159737⟩,
  ⟨3901244,4159603⟩,
  ⟨3901102,4159468⟩,
  ⟨3900959,4159334⟩,
  ⟨3900817,4159200⟩,
  ⟨3900675,4159066⟩,
  ⟨3900533,4158932⟩,
  ⟨3900391,4158798⟩,
  ⟨3900249,4158664⟩,
  ⟨3900107,4158529⟩,
  ⟨3899965,4158396⟩,
  ⟨3899823,4158262⟩,
  ⟨3899681,4158128⟩,
  ⟨3899539,4157994⟩,
  ⟨3899398,4157860⟩,
  ⟨3899256,4157726⟩,
  ⟨3899114,4157592⟩,
  ⟨3898972,4157459⟩,
  ⟨3898831,4157325⟩,
  ⟨3898689,4157191⟩,
  ⟨3898548,4157058⟩,
  ⟨3898406,4156924⟩,
  ⟨3898264,4156790⟩
]

theorem screenA130300Block03392_03424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03392 screenA130300Boundary03424 screenA130300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3392 screenA130300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03424_03456 : List CellEndpoint := [
  ⟨3898123,4156657⟩,
  ⟨3897982,4156523⟩,
  ⟨3897840,4156390⟩,
  ⟨3897699,4156257⟩,
  ⟨3897558,4156123⟩,
  ⟨3897416,4155990⟩,
  ⟨3897275,4155857⟩,
  ⟨3897134,4155723⟩,
  ⟨3896993,4155590⟩,
  ⟨3896851,4155457⟩,
  ⟨3896710,4155324⟩,
  ⟨3896569,4155190⟩,
  ⟨3896428,4155057⟩,
  ⟨3896287,4154924⟩,
  ⟨3896146,4154791⟩,
  ⟨3896005,4154658⟩,
  ⟨3895865,4154525⟩,
  ⟨3895724,4154392⟩,
  ⟨3895583,4154259⟩,
  ⟨3895442,4154127⟩,
  ⟨3895301,4153994⟩,
  ⟨3895161,4153861⟩,
  ⟨3895020,4153728⟩,
  ⟨3894879,4153596⟩,
  ⟨3894739,4153463⟩,
  ⟨3894598,4153330⟩,
  ⟨3894458,4153198⟩,
  ⟨3894317,4153065⟩,
  ⟨3894177,4152932⟩,
  ⟨3894036,4152800⟩,
  ⟨3893896,4152667⟩,
  ⟨3893756,4152535⟩
]

theorem screenA130300Block03424_03456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03424 screenA130300Boundary03456 screenA130300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3424 screenA130300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03456_03488 : List CellEndpoint := [
  ⟨3893615,4152403⟩,
  ⟨3893475,4152270⟩,
  ⟨3893335,4152138⟩,
  ⟨3893195,4152006⟩,
  ⟨3893055,4151873⟩,
  ⟨3892914,4151741⟩,
  ⟨3892774,4151609⟩,
  ⟨3892634,4151477⟩,
  ⟨3892494,4151345⟩,
  ⟨3892354,4151212⟩,
  ⟨3892214,4151080⟩,
  ⟨3892074,4150948⟩,
  ⟨3891935,4150816⟩,
  ⟨3891795,4150684⟩,
  ⟨3891655,4150552⟩,
  ⟨3891515,4150421⟩,
  ⟨3891375,4150289⟩,
  ⟨3891236,4150157⟩,
  ⟨3891096,4150025⟩,
  ⟨3890956,4149893⟩,
  ⟨3890817,4149762⟩,
  ⟨3890677,4149630⟩,
  ⟨3890538,4149498⟩,
  ⟨3890398,4149367⟩,
  ⟨3890259,4149235⟩,
  ⟨3890119,4149103⟩,
  ⟨3889980,4148972⟩,
  ⟨3889841,4148840⟩,
  ⟨3889701,4148709⟩,
  ⟨3889562,4148578⟩,
  ⟨3889423,4148446⟩,
  ⟨3889284,4148315⟩
]

theorem screenA130300Block03456_03488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03456 screenA130300Boundary03488 screenA130300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3456 screenA130300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03488_03520 : List CellEndpoint := [
  ⟨3889145,4148184⟩,
  ⟨3889005,4148052⟩,
  ⟨3888866,4147921⟩,
  ⟨3888727,4147790⟩,
  ⟨3888588,4147659⟩,
  ⟨3888449,4147527⟩,
  ⟨3888310,4147396⟩,
  ⟨3888171,4147265⟩,
  ⟨3888033,4147134⟩,
  ⟨3887894,4147003⟩,
  ⟨3887755,4146872⟩,
  ⟨3887616,4146741⟩,
  ⟨3887477,4146610⟩,
  ⟨3887339,4146480⟩,
  ⟨3887200,4146349⟩,
  ⟨3887061,4146218⟩,
  ⟨3886923,4146087⟩,
  ⟨3886784,4145956⟩,
  ⟨3886646,4145826⟩,
  ⟨3886507,4145695⟩,
  ⟨3886369,4145564⟩,
  ⟨3886230,4145434⟩,
  ⟨3886092,4145303⟩,
  ⟨3885954,4145173⟩,
  ⟨3885815,4145042⟩,
  ⟨3885677,4144912⟩,
  ⟨3885539,4144781⟩,
  ⟨3885401,4144651⟩,
  ⟨3885262,4144520⟩,
  ⟨3885124,4144390⟩,
  ⟨3884986,4144260⟩,
  ⟨3884848,4144129⟩
]

theorem screenA130300Block03488_03520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03488 screenA130300Boundary03520 screenA130300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3488 screenA130300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03520_03552 : List CellEndpoint := [
  ⟨3884710,4143999⟩,
  ⟨3884572,4143869⟩,
  ⟨3884434,4143739⟩,
  ⟨3884296,4143609⟩,
  ⟨3884158,4143479⟩,
  ⟨3884020,4143349⟩,
  ⟨3883883,4143218⟩,
  ⟨3883745,4143088⟩,
  ⟨3883607,4142958⟩,
  ⟨3883469,4142829⟩,
  ⟨3883332,4142699⟩,
  ⟨3883194,4142569⟩,
  ⟨3883056,4142439⟩,
  ⟨3882919,4142309⟩,
  ⟨3882781,4142179⟩,
  ⟨3882644,4142050⟩,
  ⟨3882506,4141920⟩,
  ⟨3882369,4141790⟩,
  ⟨3882231,4141661⟩,
  ⟨3882094,4141531⟩,
  ⟨3881957,4141401⟩,
  ⟨3881819,4141272⟩,
  ⟨3881682,4141142⟩,
  ⟨3881545,4141013⟩,
  ⟨3881408,4140883⟩,
  ⟨3881270,4140754⟩,
  ⟨3881133,4140625⟩,
  ⟨3880996,4140495⟩,
  ⟨3880859,4140366⟩,
  ⟨3880722,4140237⟩,
  ⟨3880585,4140107⟩,
  ⟨3880448,4139978⟩
]

theorem screenA130300Block03520_03552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03520 screenA130300Boundary03552 screenA130300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3520 screenA130300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03552_03584 : List CellEndpoint := [
  ⟨3880311,4139849⟩,
  ⟨3880174,4139720⟩,
  ⟨3880037,4139591⟩,
  ⟨3879901,4139462⟩,
  ⟨3879764,4139333⟩,
  ⟨3879627,4139204⟩,
  ⟨3879490,4139075⟩,
  ⟨3879354,4138946⟩,
  ⟨3879217,4138817⟩,
  ⟨3879080,4138688⟩,
  ⟨3878944,4138559⟩,
  ⟨3878807,4138430⟩,
  ⟨3878671,4138301⟩,
  ⟨3878534,4138172⟩,
  ⟨3878398,4138044⟩,
  ⟨3878261,4137915⟩,
  ⟨3878125,4137786⟩,
  ⟨3877988,4137658⟩,
  ⟨3877852,4137529⟩,
  ⟨3877716,4137401⟩,
  ⟨3877580,4137272⟩,
  ⟨3877443,4137144⟩,
  ⟨3877307,4137015⟩,
  ⟨3877171,4136887⟩,
  ⟨3877035,4136758⟩,
  ⟨3876899,4136630⟩,
  ⟨3876763,4136502⟩,
  ⟨3876627,4136373⟩,
  ⟨3876491,4136245⟩,
  ⟨3876355,4136117⟩,
  ⟨3876219,4135988⟩,
  ⟨3876083,4135860⟩
]

theorem screenA130300Block03552_03584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03552 screenA130300Boundary03584 screenA130300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3552 screenA130300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03072_03136 : List CellEndpoint := screenA130300Rows03072_03104++screenA130300Rows03104_03136
theorem screenA130300Block03072_03136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary03136 screenA130300Rows03072_03136 :=
  screenA130300Block03072_03104.append screenA130300Block03104_03136

def screenA130300Rows03136_03200 : List CellEndpoint := screenA130300Rows03136_03168++screenA130300Rows03168_03200
theorem screenA130300Block03136_03200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03136 screenA130300Boundary03200 screenA130300Rows03136_03200 :=
  screenA130300Block03136_03168.append screenA130300Block03168_03200

def screenA130300Rows03072_03200 : List CellEndpoint := screenA130300Rows03072_03136++screenA130300Rows03136_03200
theorem screenA130300Block03072_03200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary03200 screenA130300Rows03072_03200 :=
  screenA130300Block03072_03136.append screenA130300Block03136_03200

def screenA130300Rows03200_03264 : List CellEndpoint := screenA130300Rows03200_03232++screenA130300Rows03232_03264
theorem screenA130300Block03200_03264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03200 screenA130300Boundary03264 screenA130300Rows03200_03264 :=
  screenA130300Block03200_03232.append screenA130300Block03232_03264

def screenA130300Rows03264_03328 : List CellEndpoint := screenA130300Rows03264_03296++screenA130300Rows03296_03328
theorem screenA130300Block03264_03328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03264 screenA130300Boundary03328 screenA130300Rows03264_03328 :=
  screenA130300Block03264_03296.append screenA130300Block03296_03328

def screenA130300Rows03200_03328 : List CellEndpoint := screenA130300Rows03200_03264++screenA130300Rows03264_03328
theorem screenA130300Block03200_03328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03200 screenA130300Boundary03328 screenA130300Rows03200_03328 :=
  screenA130300Block03200_03264.append screenA130300Block03264_03328

def screenA130300Rows03072_03328 : List CellEndpoint := screenA130300Rows03072_03200++screenA130300Rows03200_03328
theorem screenA130300Block03072_03328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary03328 screenA130300Rows03072_03328 :=
  screenA130300Block03072_03200.append screenA130300Block03200_03328

def screenA130300Rows03328_03392 : List CellEndpoint := screenA130300Rows03328_03360++screenA130300Rows03360_03392
theorem screenA130300Block03328_03392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03328 screenA130300Boundary03392 screenA130300Rows03328_03392 :=
  screenA130300Block03328_03360.append screenA130300Block03360_03392

def screenA130300Rows03392_03456 : List CellEndpoint := screenA130300Rows03392_03424++screenA130300Rows03424_03456
theorem screenA130300Block03392_03456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03392 screenA130300Boundary03456 screenA130300Rows03392_03456 :=
  screenA130300Block03392_03424.append screenA130300Block03424_03456

def screenA130300Rows03328_03456 : List CellEndpoint := screenA130300Rows03328_03392++screenA130300Rows03392_03456
theorem screenA130300Block03328_03456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03328 screenA130300Boundary03456 screenA130300Rows03328_03456 :=
  screenA130300Block03328_03392.append screenA130300Block03392_03456

def screenA130300Rows03456_03520 : List CellEndpoint := screenA130300Rows03456_03488++screenA130300Rows03488_03520
theorem screenA130300Block03456_03520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03456 screenA130300Boundary03520 screenA130300Rows03456_03520 :=
  screenA130300Block03456_03488.append screenA130300Block03488_03520

def screenA130300Rows03520_03584 : List CellEndpoint := screenA130300Rows03520_03552++screenA130300Rows03552_03584
theorem screenA130300Block03520_03584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03520 screenA130300Boundary03584 screenA130300Rows03520_03584 :=
  screenA130300Block03520_03552.append screenA130300Block03552_03584

def screenA130300Rows03456_03584 : List CellEndpoint := screenA130300Rows03456_03520++screenA130300Rows03520_03584
theorem screenA130300Block03456_03584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03456 screenA130300Boundary03584 screenA130300Rows03456_03584 :=
  screenA130300Block03456_03520.append screenA130300Block03520_03584

def screenA130300Rows03328_03584 : List CellEndpoint := screenA130300Rows03328_03456++screenA130300Rows03456_03584
theorem screenA130300Block03328_03584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03328 screenA130300Boundary03584 screenA130300Rows03328_03584 :=
  screenA130300Block03328_03456.append screenA130300Block03456_03584

def screenA130300Rows03072_03584 : List CellEndpoint := screenA130300Rows03072_03328++screenA130300Rows03328_03584
theorem screenA130300Block03072_03584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary03584 screenA130300Rows03072_03584 :=
  screenA130300Block03072_03328.append screenA130300Block03328_03584

end V8.RealModel.ScreenGrid
