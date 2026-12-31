import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows03584_03616 : List CellEndpoint := [
  ⟨3951460,4207014⟩,
  ⟨3951326,4206888⟩,
  ⟨3951193,4206762⟩,
  ⟨3951059,4206636⟩,
  ⟨3950926,4206509⟩,
  ⟨3950793,4206383⟩,
  ⟨3950659,4206257⟩,
  ⟨3950526,4206132⟩,
  ⟨3950393,4206006⟩,
  ⟨3950260,4205880⟩,
  ⟨3950126,4205754⟩,
  ⟨3949993,4205628⟩,
  ⟨3949860,4205502⟩,
  ⟨3949727,4205376⟩,
  ⟨3949594,4205251⟩,
  ⟨3949461,4205125⟩,
  ⟨3949328,4204999⟩,
  ⟨3949195,4204874⟩,
  ⟨3949062,4204748⟩,
  ⟨3948929,4204623⟩,
  ⟨3948797,4204497⟩,
  ⟨3948664,4204372⟩,
  ⟨3948531,4204246⟩,
  ⟨3948398,4204121⟩,
  ⟨3948265,4203995⟩,
  ⟨3948133,4203870⟩,
  ⟨3948000,4203744⟩,
  ⟨3947867,4203619⟩,
  ⟨3947735,4203494⟩,
  ⟨3947602,4203369⟩,
  ⟨3947470,4203243⟩,
  ⟨3947337,4203118⟩
]

theorem screenA175400Block03584_03616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03584 screenA175400Boundary03616 screenA175400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3584 screenA175400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03616_03648 : List CellEndpoint := [
  ⟨3947205,4202993⟩,
  ⟨3947072,4202868⟩,
  ⟨3946940,4202743⟩,
  ⟨3946808,4202618⟩,
  ⟨3946675,4202493⟩,
  ⟨3946543,4202368⟩,
  ⟨3946411,4202243⟩,
  ⟨3946279,4202118⟩,
  ⟨3946146,4201993⟩,
  ⟨3946014,4201868⟩,
  ⟨3945882,4201743⟩,
  ⟨3945750,4201618⟩,
  ⟨3945618,4201493⟩,
  ⟨3945486,4201369⟩,
  ⟨3945354,4201244⟩,
  ⟨3945222,4201119⟩,
  ⟨3945090,4200995⟩,
  ⟨3944958,4200870⟩,
  ⟨3944826,4200745⟩,
  ⟨3944694,4200621⟩,
  ⟨3944563,4200496⟩,
  ⟨3944431,4200372⟩,
  ⟨3944299,4200247⟩,
  ⟨3944167,4200123⟩,
  ⟨3944036,4199998⟩,
  ⟨3943904,4199874⟩,
  ⟨3943772,4199750⟩,
  ⟨3943641,4199625⟩,
  ⟨3943509,4199501⟩,
  ⟨3943378,4199377⟩,
  ⟨3943246,4199252⟩,
  ⟨3943115,4199128⟩
]

theorem screenA175400Block03616_03648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03616 screenA175400Boundary03648 screenA175400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3616 screenA175400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03648_03680 : List CellEndpoint := [
  ⟨3942983,4199004⟩,
  ⟨3942852,4198880⟩,
  ⟨3942721,4198756⟩,
  ⟨3942589,4198632⟩,
  ⟨3942458,4198508⟩,
  ⟨3942327,4198384⟩,
  ⟨3942196,4198260⟩,
  ⟨3942064,4198136⟩,
  ⟨3941933,4198012⟩,
  ⟨3941802,4197888⟩,
  ⟨3941671,4197764⟩,
  ⟨3941540,4197640⟩,
  ⟨3941409,4197516⟩,
  ⟨3941278,4197393⟩,
  ⟨3941147,4197269⟩,
  ⟨3941016,4197145⟩,
  ⟨3940885,4197021⟩,
  ⟨3940754,4196898⟩,
  ⟨3940623,4196774⟩,
  ⟨3940492,4196651⟩,
  ⟨3940362,4196527⟩,
  ⟨3940231,4196403⟩,
  ⟨3940100,4196280⟩,
  ⟨3939970,4196157⟩,
  ⟨3939839,4196033⟩,
  ⟨3939708,4195910⟩,
  ⟨3939578,4195786⟩,
  ⟨3939447,4195663⟩,
  ⟨3939317,4195540⟩,
  ⟨3939186,4195416⟩,
  ⟨3939056,4195293⟩,
  ⟨3938925,4195170⟩
]

theorem screenA175400Block03648_03680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03648 screenA175400Boundary03680 screenA175400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3648 screenA175400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03680_03712 : List CellEndpoint := [
  ⟨3938795,4195047⟩,
  ⟨3938664,4194923⟩,
  ⟨3938534,4194800⟩,
  ⟨3938404,4194677⟩,
  ⟨3938273,4194554⟩,
  ⟨3938143,4194431⟩,
  ⟨3938013,4194308⟩,
  ⟨3937883,4194185⟩,
  ⟨3937753,4194062⟩,
  ⟨3937623,4193939⟩,
  ⟨3937492,4193816⟩,
  ⟨3937362,4193693⟩,
  ⟨3937232,4193571⟩,
  ⟨3937102,4193448⟩,
  ⟨3936972,4193325⟩,
  ⟨3936842,4193202⟩,
  ⟨3936713,4193080⟩,
  ⟨3936583,4192957⟩,
  ⟨3936453,4192834⟩,
  ⟨3936323,4192712⟩,
  ⟨3936193,4192589⟩,
  ⟨3936063,4192466⟩,
  ⟨3935934,4192344⟩,
  ⟨3935804,4192221⟩,
  ⟨3935674,4192099⟩,
  ⟨3935545,4191976⟩,
  ⟨3935415,4191854⟩,
  ⟨3935286,4191732⟩,
  ⟨3935156,4191609⟩,
  ⟨3935027,4191487⟩,
  ⟨3934897,4191365⟩,
  ⟨3934768,4191242⟩
]

theorem screenA175400Block03680_03712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03680 screenA175400Boundary03712 screenA175400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3680 screenA175400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03712_03744 : List CellEndpoint := [
  ⟨3934638,4191120⟩,
  ⟨3934509,4190998⟩,
  ⟨3934380,4190876⟩,
  ⟨3934250,4190754⟩,
  ⟨3934121,4190631⟩,
  ⟨3933992,4190509⟩,
  ⟨3933863,4190387⟩,
  ⟨3933733,4190265⟩,
  ⟨3933604,4190143⟩,
  ⟨3933475,4190021⟩,
  ⟨3933346,4189899⟩,
  ⟨3933217,4189777⟩,
  ⟨3933088,4189655⟩,
  ⟨3932959,4189534⟩,
  ⟨3932830,4189412⟩,
  ⟨3932701,4189290⟩,
  ⟨3932572,4189168⟩,
  ⟨3932443,4189046⟩,
  ⟨3932314,4188925⟩,
  ⟨3932186,4188803⟩,
  ⟨3932057,4188681⟩,
  ⟨3931928,4188560⟩,
  ⟨3931799,4188438⟩,
  ⟨3931671,4188317⟩,
  ⟨3931542,4188195⟩,
  ⟨3931413,4188074⟩,
  ⟨3931285,4187952⟩,
  ⟨3931156,4187831⟩,
  ⟨3931028,4187709⟩,
  ⟨3930899,4187588⟩,
  ⟨3930771,4187467⟩,
  ⟨3930642,4187345⟩
]

theorem screenA175400Block03712_03744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03712 screenA175400Boundary03744 screenA175400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3712 screenA175400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03744_03776 : List CellEndpoint := [
  ⟨3930514,4187224⟩,
  ⟨3930385,4187103⟩,
  ⟨3930257,4186981⟩,
  ⟨3930129,4186860⟩,
  ⟨3930000,4186739⟩,
  ⟨3929872,4186618⟩,
  ⟨3929744,4186497⟩,
  ⟨3929616,4186376⟩,
  ⟨3929487,4186255⟩,
  ⟨3929359,4186134⟩,
  ⟨3929231,4186013⟩,
  ⟨3929103,4185892⟩,
  ⟨3928975,4185771⟩,
  ⟨3928847,4185650⟩,
  ⟨3928719,4185529⟩,
  ⟨3928591,4185408⟩,
  ⟨3928463,4185287⟩,
  ⟨3928335,4185166⟩,
  ⟨3928207,4185045⟩,
  ⟨3928079,4184925⟩,
  ⟨3927952,4184804⟩,
  ⟨3927824,4184683⟩,
  ⟨3927696,4184563⟩,
  ⟨3927568,4184442⟩,
  ⟨3927441,4184321⟩,
  ⟨3927313,4184201⟩,
  ⟨3927185,4184080⟩,
  ⟨3927058,4183960⟩,
  ⟨3926930,4183839⟩,
  ⟨3926803,4183719⟩,
  ⟨3926675,4183598⟩,
  ⟨3926548,4183478⟩
]

theorem screenA175400Block03744_03776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03744 screenA175400Boundary03776 screenA175400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3744 screenA175400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03776_03808 : List CellEndpoint := [
  ⟨3926420,4183358⟩,
  ⟨3926293,4183237⟩,
  ⟨3926165,4183117⟩,
  ⟨3926038,4182997⟩,
  ⟨3925911,4182876⟩,
  ⟨3925783,4182756⟩,
  ⟨3925656,4182636⟩,
  ⟨3925529,4182516⟩,
  ⟨3925402,4182396⟩,
  ⟨3925275,4182276⟩,
  ⟨3925147,4182155⟩,
  ⟨3925020,4182035⟩,
  ⟨3924893,4181915⟩,
  ⟨3924766,4181795⟩,
  ⟨3924639,4181675⟩,
  ⟨3924512,4181555⟩,
  ⟨3924385,4181436⟩,
  ⟨3924258,4181316⟩,
  ⟨3924131,4181196⟩,
  ⟨3924004,4181076⟩,
  ⟨3923877,4180956⟩,
  ⟨3923751,4180836⟩,
  ⟨3923624,4180717⟩,
  ⟨3923497,4180597⟩,
  ⟨3923370,4180477⟩,
  ⟨3923244,4180358⟩,
  ⟨3923117,4180238⟩,
  ⟨3922990,4180118⟩,
  ⟨3922864,4179999⟩,
  ⟨3922737,4179879⟩,
  ⟨3922611,4179760⟩,
  ⟨3922484,4179640⟩
]

theorem screenA175400Block03776_03808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03776 screenA175400Boundary03808 screenA175400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3776 screenA175400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03808_03840 : List CellEndpoint := [
  ⟨3922358,4179521⟩,
  ⟨3922231,4179401⟩,
  ⟨3922105,4179282⟩,
  ⟨3921978,4179163⟩,
  ⟨3921852,4179043⟩,
  ⟨3921725,4178924⟩,
  ⟨3921599,4178805⟩,
  ⟨3921473,4178685⟩,
  ⟨3921347,4178566⟩,
  ⟨3921220,4178447⟩,
  ⟨3921094,4178328⟩,
  ⟨3920968,4178209⟩,
  ⟨3920842,4178089⟩,
  ⟨3920716,4177970⟩,
  ⟨3920590,4177851⟩,
  ⟨3920464,4177732⟩,
  ⟨3920338,4177613⟩,
  ⟨3920212,4177494⟩,
  ⟨3920086,4177375⟩,
  ⟨3919960,4177256⟩,
  ⟨3919834,4177137⟩,
  ⟨3919708,4177019⟩,
  ⟨3919582,4176900⟩,
  ⟨3919456,4176781⟩,
  ⟨3919330,4176662⟩,
  ⟨3919205,4176543⟩,
  ⟨3919079,4176425⟩,
  ⟨3918953,4176306⟩,
  ⟨3918827,4176187⟩,
  ⟨3918702,4176069⟩,
  ⟨3918576,4175950⟩,
  ⟨3918451,4175831⟩
]

theorem screenA175400Block03808_03840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03808 screenA175400Boundary03840 screenA175400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3808 screenA175400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03840_03872 : List CellEndpoint := [
  ⟨3918325,4175713⟩,
  ⟨3918200,4175594⟩,
  ⟨3918074,4175476⟩,
  ⟨3917949,4175357⟩,
  ⟨3917823,4175239⟩,
  ⟨3917698,4175120⟩,
  ⟨3917572,4175002⟩,
  ⟨3917447,4174884⟩,
  ⟨3917322,4174765⟩,
  ⟨3917196,4174647⟩,
  ⟨3917071,4174529⟩,
  ⟨3916946,4174411⟩,
  ⟨3916821,4174292⟩,
  ⟨3916695,4174174⟩,
  ⟨3916570,4174056⟩,
  ⟨3916445,4173938⟩,
  ⟨3916320,4173820⟩,
  ⟨3916195,4173702⟩,
  ⟨3916070,4173583⟩,
  ⟨3915945,4173465⟩,
  ⟨3915820,4173347⟩,
  ⟨3915695,4173229⟩,
  ⟨3915570,4173112⟩,
  ⟨3915445,4172994⟩,
  ⟨3915320,4172876⟩,
  ⟨3915195,4172758⟩,
  ⟨3915071,4172640⟩,
  ⟨3914946,4172522⟩,
  ⟨3914821,4172404⟩,
  ⟨3914696,4172287⟩,
  ⟨3914572,4172169⟩,
  ⟨3914447,4172051⟩
]

theorem screenA175400Block03840_03872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03840 screenA175400Boundary03872 screenA175400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3840 screenA175400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03872_03904 : List CellEndpoint := [
  ⟨3914322,4171933⟩,
  ⟨3914198,4171816⟩,
  ⟨3914073,4171698⟩,
  ⟨3913949,4171581⟩,
  ⟨3913824,4171463⟩,
  ⟨3913700,4171345⟩,
  ⟨3913575,4171228⟩,
  ⟨3913451,4171110⟩,
  ⟨3913326,4170993⟩,
  ⟨3913202,4170876⟩,
  ⟨3913078,4170758⟩,
  ⟨3912953,4170641⟩,
  ⟨3912829,4170523⟩,
  ⟨3912705,4170406⟩,
  ⟨3912580,4170289⟩,
  ⟨3912456,4170172⟩,
  ⟨3912332,4170054⟩,
  ⟨3912208,4169937⟩,
  ⟨3912084,4169820⟩,
  ⟨3911960,4169703⟩,
  ⟨3911836,4169586⟩,
  ⟨3911711,4169468⟩,
  ⟨3911587,4169351⟩,
  ⟨3911463,4169234⟩,
  ⟨3911340,4169117⟩,
  ⟨3911216,4169000⟩,
  ⟨3911092,4168883⟩,
  ⟨3910968,4168766⟩,
  ⟨3910844,4168649⟩,
  ⟨3910720,4168533⟩,
  ⟨3910596,4168416⟩,
  ⟨3910473,4168299⟩
]

theorem screenA175400Block03872_03904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03872 screenA175400Boundary03904 screenA175400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3872 screenA175400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03904_03936 : List CellEndpoint := [
  ⟨3910349,4168182⟩,
  ⟨3910225,4168065⟩,
  ⟨3910101,4167949⟩,
  ⟨3909978,4167832⟩,
  ⟨3909854,4167715⟩,
  ⟨3909731,4167598⟩,
  ⟨3909607,4167482⟩,
  ⟨3909484,4167365⟩,
  ⟨3909360,4167249⟩,
  ⟨3909237,4167132⟩,
  ⟨3909113,4167015⟩,
  ⟨3908990,4166899⟩,
  ⟨3908866,4166782⟩,
  ⟨3908743,4166666⟩,
  ⟨3908620,4166550⟩,
  ⟨3908496,4166433⟩,
  ⟨3908373,4166317⟩,
  ⟨3908250,4166200⟩,
  ⟨3908126,4166084⟩,
  ⟨3908003,4165968⟩,
  ⟨3907880,4165852⟩,
  ⟨3907757,4165735⟩,
  ⟨3907634,4165619⟩,
  ⟨3907511,4165503⟩,
  ⟨3907388,4165387⟩,
  ⟨3907265,4165271⟩,
  ⟨3907142,4165154⟩,
  ⟨3907019,4165038⟩,
  ⟨3906896,4164922⟩,
  ⟨3906773,4164806⟩,
  ⟨3906650,4164690⟩,
  ⟨3906527,4164574⟩
]

theorem screenA175400Block03904_03936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03904 screenA175400Boundary03936 screenA175400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3904 screenA175400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03936_03968 : List CellEndpoint := [
  ⟨3906404,4164458⟩,
  ⟨3906281,4164342⟩,
  ⟨3906159,4164226⟩,
  ⟨3906036,4164111⟩,
  ⟨3905913,4163995⟩,
  ⟨3905790,4163879⟩,
  ⟨3905668,4163763⟩,
  ⟨3905545,4163647⟩,
  ⟨3905422,4163532⟩,
  ⟨3905300,4163416⟩,
  ⟨3905177,4163300⟩,
  ⟨3905055,4163185⟩,
  ⟨3904932,4163069⟩,
  ⟨3904810,4162953⟩,
  ⟨3904687,4162838⟩,
  ⟨3904565,4162722⟩,
  ⟨3904443,4162607⟩,
  ⟨3904320,4162491⟩,
  ⟨3904198,4162376⟩,
  ⟨3904076,4162260⟩,
  ⟨3903953,4162145⟩,
  ⟨3903831,4162029⟩,
  ⟨3903709,4161914⟩,
  ⟨3903587,4161799⟩,
  ⟨3903464,4161683⟩,
  ⟨3903342,4161568⟩,
  ⟨3903220,4161453⟩,
  ⟨3903098,4161337⟩,
  ⟨3902976,4161222⟩,
  ⟨3902854,4161107⟩,
  ⟨3902732,4160992⟩,
  ⟨3902610,4160877⟩
]

theorem screenA175400Block03936_03968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03936 screenA175400Boundary03968 screenA175400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3936 screenA175400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03968_04000 : List CellEndpoint := [
  ⟨3902488,4160762⟩,
  ⟨3902366,4160647⟩,
  ⟨3902244,4160532⟩,
  ⟨3902122,4160416⟩,
  ⟨3902000,4160301⟩,
  ⟨3901879,4160186⟩,
  ⟨3901757,4160072⟩,
  ⟨3901635,4159957⟩,
  ⟨3901513,4159842⟩,
  ⟨3901392,4159727⟩,
  ⟨3901270,4159612⟩,
  ⟨3901148,4159497⟩,
  ⟨3901027,4159382⟩,
  ⟨3900905,4159268⟩,
  ⟨3900783,4159153⟩,
  ⟨3900662,4159038⟩,
  ⟨3900540,4158923⟩,
  ⟨3900419,4158809⟩,
  ⟨3900297,4158694⟩,
  ⟨3900176,4158579⟩,
  ⟨3900054,4158465⟩,
  ⟨3899933,4158350⟩,
  ⟨3899812,4158236⟩,
  ⟨3899690,4158121⟩,
  ⟨3899569,4158007⟩,
  ⟨3899448,4157892⟩,
  ⟨3899327,4157778⟩,
  ⟨3899205,4157663⟩,
  ⟨3899084,4157549⟩,
  ⟨3898963,4157435⟩,
  ⟨3898842,4157320⟩,
  ⟨3898721,4157206⟩
]

theorem screenA175400Block03968_04000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03968 screenA175400Boundary04000 screenA175400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3968 screenA175400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04000_04032 : List CellEndpoint := [
  ⟨3898600,4157092⟩,
  ⟨3898479,4156978⟩,
  ⟨3898357,4156863⟩,
  ⟨3898236,4156749⟩,
  ⟨3898115,4156635⟩,
  ⟨3897995,4156521⟩,
  ⟨3897874,4156407⟩,
  ⟨3897753,4156293⟩,
  ⟨3897632,4156178⟩,
  ⟨3897511,4156064⟩,
  ⟨3897390,4155950⟩,
  ⟨3897269,4155836⟩,
  ⟨3897149,4155722⟩,
  ⟨3897028,4155608⟩,
  ⟨3896907,4155494⟩,
  ⟨3896786,4155381⟩,
  ⟨3896666,4155267⟩,
  ⟨3896545,4155153⟩,
  ⟨3896424,4155039⟩,
  ⟨3896304,4154925⟩,
  ⟨3896183,4154811⟩,
  ⟨3896063,4154698⟩,
  ⟨3895942,4154584⟩,
  ⟨3895822,4154470⟩,
  ⟨3895701,4154357⟩,
  ⟨3895581,4154243⟩,
  ⟨3895461,4154129⟩,
  ⟨3895340,4154016⟩,
  ⟨3895220,4153902⟩,
  ⟨3895099,4153789⟩,
  ⟨3894979,4153675⟩,
  ⟨3894859,4153562⟩
]

theorem screenA175400Block04000_04032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04000 screenA175400Boundary04032 screenA175400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4000 screenA175400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04032_04064 : List CellEndpoint := [
  ⟨3894739,4153448⟩,
  ⟨3894618,4153335⟩,
  ⟨3894498,4153221⟩,
  ⟨3894378,4153108⟩,
  ⟨3894258,4152995⟩,
  ⟨3894138,4152881⟩,
  ⟨3894018,4152768⟩,
  ⟨3893898,4152655⟩,
  ⟨3893778,4152541⟩,
  ⟨3893658,4152428⟩,
  ⟨3893538,4152315⟩,
  ⟨3893418,4152202⟩,
  ⟨3893298,4152089⟩,
  ⟨3893178,4151975⟩,
  ⟨3893058,4151862⟩,
  ⟨3892938,4151749⟩,
  ⟨3892818,4151636⟩,
  ⟨3892699,4151523⟩,
  ⟨3892579,4151410⟩,
  ⟨3892459,4151297⟩,
  ⟨3892339,4151184⟩,
  ⟨3892220,4151071⟩,
  ⟨3892100,4150958⟩,
  ⟨3891980,4150845⟩,
  ⟨3891861,4150733⟩,
  ⟨3891741,4150620⟩,
  ⟨3891622,4150507⟩,
  ⟨3891502,4150394⟩,
  ⟨3891383,4150281⟩,
  ⟨3891263,4150169⟩,
  ⟨3891144,4150056⟩,
  ⟨3891024,4149943⟩
]

theorem screenA175400Block04032_04064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04032 screenA175400Boundary04064 screenA175400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4032 screenA175400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04064_04096 : List CellEndpoint := [
  ⟨3890905,4149831⟩,
  ⟨3890786,4149718⟩,
  ⟨3890666,4149605⟩,
  ⟨3890547,4149493⟩,
  ⟨3890428,4149380⟩,
  ⟨3890308,4149268⟩,
  ⟨3890189,4149155⟩,
  ⟨3890070,4149043⟩,
  ⟨3889951,4148930⟩,
  ⟨3889832,4148818⟩,
  ⟨3889712,4148705⟩,
  ⟨3889593,4148593⟩,
  ⟨3889474,4148481⟩,
  ⟨3889355,4148368⟩,
  ⟨3889236,4148256⟩,
  ⟨3889117,4148144⟩,
  ⟨3888998,4148031⟩,
  ⟨3888879,4147919⟩,
  ⟨3888760,4147807⟩,
  ⟨3888641,4147695⟩,
  ⟨3888522,4147583⟩,
  ⟨3888404,4147470⟩,
  ⟨3888285,4147358⟩,
  ⟨3888166,4147246⟩,
  ⟨3888047,4147134⟩,
  ⟨3887928,4147022⟩,
  ⟨3887810,4146910⟩,
  ⟨3887691,4146798⟩,
  ⟨3887572,4146686⟩,
  ⟨3887454,4146574⟩,
  ⟨3887335,4146462⟩,
  ⟨3887216,4146350⟩
]

theorem screenA175400Block04064_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04064 screenA175400Boundary04096 screenA175400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4064 screenA175400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03584_03648 : List CellEndpoint := screenA175400Rows03584_03616++screenA175400Rows03616_03648
theorem screenA175400Block03584_03648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03584 screenA175400Boundary03648 screenA175400Rows03584_03648 :=
  screenA175400Block03584_03616.append screenA175400Block03616_03648

def screenA175400Rows03648_03712 : List CellEndpoint := screenA175400Rows03648_03680++screenA175400Rows03680_03712
theorem screenA175400Block03648_03712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03648 screenA175400Boundary03712 screenA175400Rows03648_03712 :=
  screenA175400Block03648_03680.append screenA175400Block03680_03712

def screenA175400Rows03584_03712 : List CellEndpoint := screenA175400Rows03584_03648++screenA175400Rows03648_03712
theorem screenA175400Block03584_03712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03584 screenA175400Boundary03712 screenA175400Rows03584_03712 :=
  screenA175400Block03584_03648.append screenA175400Block03648_03712

def screenA175400Rows03712_03776 : List CellEndpoint := screenA175400Rows03712_03744++screenA175400Rows03744_03776
theorem screenA175400Block03712_03776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03712 screenA175400Boundary03776 screenA175400Rows03712_03776 :=
  screenA175400Block03712_03744.append screenA175400Block03744_03776

def screenA175400Rows03776_03840 : List CellEndpoint := screenA175400Rows03776_03808++screenA175400Rows03808_03840
theorem screenA175400Block03776_03840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03776 screenA175400Boundary03840 screenA175400Rows03776_03840 :=
  screenA175400Block03776_03808.append screenA175400Block03808_03840

def screenA175400Rows03712_03840 : List CellEndpoint := screenA175400Rows03712_03776++screenA175400Rows03776_03840
theorem screenA175400Block03712_03840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03712 screenA175400Boundary03840 screenA175400Rows03712_03840 :=
  screenA175400Block03712_03776.append screenA175400Block03776_03840

def screenA175400Rows03584_03840 : List CellEndpoint := screenA175400Rows03584_03712++screenA175400Rows03712_03840
theorem screenA175400Block03584_03840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03584 screenA175400Boundary03840 screenA175400Rows03584_03840 :=
  screenA175400Block03584_03712.append screenA175400Block03712_03840

def screenA175400Rows03840_03904 : List CellEndpoint := screenA175400Rows03840_03872++screenA175400Rows03872_03904
theorem screenA175400Block03840_03904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03840 screenA175400Boundary03904 screenA175400Rows03840_03904 :=
  screenA175400Block03840_03872.append screenA175400Block03872_03904

def screenA175400Rows03904_03968 : List CellEndpoint := screenA175400Rows03904_03936++screenA175400Rows03936_03968
theorem screenA175400Block03904_03968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03904 screenA175400Boundary03968 screenA175400Rows03904_03968 :=
  screenA175400Block03904_03936.append screenA175400Block03936_03968

def screenA175400Rows03840_03968 : List CellEndpoint := screenA175400Rows03840_03904++screenA175400Rows03904_03968
theorem screenA175400Block03840_03968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03840 screenA175400Boundary03968 screenA175400Rows03840_03968 :=
  screenA175400Block03840_03904.append screenA175400Block03904_03968

def screenA175400Rows03968_04032 : List CellEndpoint := screenA175400Rows03968_04000++screenA175400Rows04000_04032
theorem screenA175400Block03968_04032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03968 screenA175400Boundary04032 screenA175400Rows03968_04032 :=
  screenA175400Block03968_04000.append screenA175400Block04000_04032

def screenA175400Rows04032_04096 : List CellEndpoint := screenA175400Rows04032_04064++screenA175400Rows04064_04096
theorem screenA175400Block04032_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04032 screenA175400Boundary04096 screenA175400Rows04032_04096 :=
  screenA175400Block04032_04064.append screenA175400Block04064_04096

def screenA175400Rows03968_04096 : List CellEndpoint := screenA175400Rows03968_04032++screenA175400Rows04032_04096
theorem screenA175400Block03968_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03968 screenA175400Boundary04096 screenA175400Rows03968_04096 :=
  screenA175400Block03968_04032.append screenA175400Block04032_04096

def screenA175400Rows03840_04096 : List CellEndpoint := screenA175400Rows03840_03968++screenA175400Rows03968_04096
theorem screenA175400Block03840_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03840 screenA175400Boundary04096 screenA175400Rows03840_04096 :=
  screenA175400Block03840_03968.append screenA175400Block03968_04096

def screenA175400Rows03584_04096 : List CellEndpoint := screenA175400Rows03584_03840++screenA175400Rows03840_04096
theorem screenA175400Block03584_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03584 screenA175400Boundary04096 screenA175400Rows03584_04096 :=
  screenA175400Block03584_03840.append screenA175400Block03840_04096

end V8.RealModel.ScreenGrid
