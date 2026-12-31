import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows03072_03104 : List CellEndpoint := [
  ⟨3932573,4189192⟩,
  ⟨3932416,4189045⟩,
  ⟨3932260,4188897⟩,
  ⟨3932104,4188749⟩,
  ⟨3931947,4188602⟩,
  ⟨3931791,4188454⟩,
  ⟨3931635,4188306⟩,
  ⟨3931479,4188159⟩,
  ⟨3931323,4188012⟩,
  ⟨3931167,4187864⟩,
  ⟨3931011,4187717⟩,
  ⟨3930855,4187570⟩,
  ⟨3930699,4187422⟩,
  ⟨3930543,4187275⟩,
  ⟨3930387,4187128⟩,
  ⟨3930232,4186981⟩,
  ⟨3930076,4186834⟩,
  ⟨3929920,4186687⟩,
  ⟨3929765,4186540⟩,
  ⟨3929609,4186393⟩,
  ⟨3929454,4186246⟩,
  ⟨3929298,4186099⟩,
  ⟨3929143,4185952⟩,
  ⟨3928987,4185805⟩,
  ⟨3928832,4185659⟩,
  ⟨3928677,4185512⟩,
  ⟨3928521,4185365⟩,
  ⟨3928366,4185219⟩,
  ⟨3928211,4185072⟩,
  ⟨3928056,4184926⟩,
  ⟨3927901,4184779⟩,
  ⟨3927746,4184633⟩
]

theorem screenA121100Block03072_03104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary03104 screenA121100Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3072 screenA121100Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03104_03136 : List CellEndpoint := [
  ⟨3927591,4184486⟩,
  ⟨3927436,4184340⟩,
  ⟨3927281,4184194⟩,
  ⟨3927126,4184047⟩,
  ⟨3926971,4183901⟩,
  ⟨3926817,4183755⟩,
  ⟨3926662,4183609⟩,
  ⟨3926507,4183463⟩,
  ⟨3926352,4183317⟩,
  ⟨3926198,4183170⟩,
  ⟨3926043,4183025⟩,
  ⟨3925889,4182879⟩,
  ⟨3925734,4182733⟩,
  ⟨3925580,4182587⟩,
  ⟨3925426,4182441⟩,
  ⟨3925271,4182295⟩,
  ⟨3925117,4182150⟩,
  ⟨3924963,4182004⟩,
  ⟨3924809,4181858⟩,
  ⟨3924654,4181713⟩,
  ⟨3924500,4181567⟩,
  ⟨3924346,4181422⟩,
  ⟨3924192,4181276⟩,
  ⟨3924038,4181131⟩,
  ⟨3923884,4180985⟩,
  ⟨3923730,4180840⟩,
  ⟨3923577,4180695⟩,
  ⟨3923423,4180549⟩,
  ⟨3923269,4180404⟩,
  ⟨3923115,4180259⟩,
  ⟨3922962,4180114⟩,
  ⟨3922808,4179969⟩
]

theorem screenA121100Block03104_03136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03104 screenA121100Boundary03136 screenA121100Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3104 screenA121100Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03136_03168 : List CellEndpoint := [
  ⟨3922654,4179824⟩,
  ⟨3922501,4179679⟩,
  ⟨3922347,4179534⟩,
  ⟨3922194,4179389⟩,
  ⟨3922041,4179244⟩,
  ⟨3921887,4179099⟩,
  ⟨3921734,4178954⟩,
  ⟨3921581,4178809⟩,
  ⟨3921427,4178665⟩,
  ⟨3921274,4178520⟩,
  ⟨3921121,4178375⟩,
  ⟨3920968,4178231⟩,
  ⟨3920815,4178086⟩,
  ⟨3920662,4177942⟩,
  ⟨3920509,4177797⟩,
  ⟨3920356,4177653⟩,
  ⟨3920203,4177508⟩,
  ⟨3920050,4177364⟩,
  ⟨3919897,4177220⟩,
  ⟨3919745,4177076⟩,
  ⟨3919592,4176931⟩,
  ⟨3919439,4176787⟩,
  ⟨3919287,4176643⟩,
  ⟨3919134,4176499⟩,
  ⟨3918981,4176355⟩,
  ⟨3918829,4176211⟩,
  ⟨3918676,4176067⟩,
  ⟨3918524,4175923⟩,
  ⟨3918372,4175779⟩,
  ⟨3918219,4175635⟩,
  ⟨3918067,4175491⟩,
  ⟨3917915,4175348⟩
]

theorem screenA121100Block03136_03168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03136 screenA121100Boundary03168 screenA121100Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3136 screenA121100Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03168_03200 : List CellEndpoint := [
  ⟨3917763,4175204⟩,
  ⟨3917610,4175060⟩,
  ⟨3917458,4174916⟩,
  ⟨3917306,4174773⟩,
  ⟨3917154,4174629⟩,
  ⟨3917002,4174486⟩,
  ⟨3916850,4174342⟩,
  ⟨3916698,4174199⟩,
  ⟨3916546,4174055⟩,
  ⟨3916395,4173912⟩,
  ⟨3916243,4173769⟩,
  ⟨3916091,4173625⟩,
  ⟨3915939,4173482⟩,
  ⟨3915788,4173339⟩,
  ⟨3915636,4173196⟩,
  ⟨3915485,4173053⟩,
  ⟨3915333,4172910⟩,
  ⟨3915182,4172767⟩,
  ⟨3915030,4172624⟩,
  ⟨3914879,4172481⟩,
  ⟨3914727,4172338⟩,
  ⟨3914576,4172195⟩,
  ⟨3914425,4172052⟩,
  ⟨3914274,4171909⟩,
  ⟨3914122,4171766⟩,
  ⟨3913971,4171624⟩,
  ⟨3913820,4171481⟩,
  ⟨3913669,4171338⟩,
  ⟨3913518,4171196⟩,
  ⟨3913367,4171053⟩,
  ⟨3913216,4170911⟩,
  ⟨3913065,4170768⟩
]

theorem screenA121100Block03168_03200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03168 screenA121100Boundary03200 screenA121100Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3168 screenA121100Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03200_03232 : List CellEndpoint := [
  ⟨3912914,4170626⟩,
  ⟨3912764,4170483⟩,
  ⟨3912613,4170341⟩,
  ⟨3912462,4170199⟩,
  ⟨3912311,4170056⟩,
  ⟨3912161,4169914⟩,
  ⟨3912010,4169772⟩,
  ⟨3911860,4169630⟩,
  ⟨3911709,4169488⟩,
  ⟨3911559,4169346⟩,
  ⟨3911408,4169204⟩,
  ⟨3911258,4169062⟩,
  ⟨3911107,4168920⟩,
  ⟨3910957,4168778⟩,
  ⟨3910807,4168636⟩,
  ⟨3910657,4168494⟩,
  ⟨3910507,4168352⟩,
  ⟨3910356,4168210⟩,
  ⟨3910206,4168069⟩,
  ⟨3910056,4167927⟩,
  ⟨3909906,4167785⟩,
  ⟨3909756,4167644⟩,
  ⟨3909606,4167502⟩,
  ⟨3909456,4167361⟩,
  ⟨3909307,4167219⟩,
  ⟨3909157,4167078⟩,
  ⟨3909007,4166936⟩,
  ⟨3908857,4166795⟩,
  ⟨3908708,4166654⟩,
  ⟨3908558,4166512⟩,
  ⟨3908408,4166371⟩,
  ⟨3908259,4166230⟩
]

theorem screenA121100Block03200_03232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03200 screenA121100Boundary03232 screenA121100Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3200 screenA121100Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03232_03264 : List CellEndpoint := [
  ⟨3908109,4166089⟩,
  ⟨3907960,4165948⟩,
  ⟨3907810,4165807⟩,
  ⟨3907661,4165666⟩,
  ⟨3907512,4165525⟩,
  ⟨3907362,4165384⟩,
  ⟨3907213,4165243⟩,
  ⟨3907064,4165102⟩,
  ⟨3906915,4164961⟩,
  ⟨3906765,4164820⟩,
  ⟨3906616,4164679⟩,
  ⟨3906467,4164539⟩,
  ⟨3906318,4164398⟩,
  ⟨3906169,4164257⟩,
  ⟨3906020,4164117⟩,
  ⟨3905871,4163976⟩,
  ⟨3905722,4163836⟩,
  ⟨3905574,4163695⟩,
  ⟨3905425,4163555⟩,
  ⟨3905276,4163414⟩,
  ⟨3905127,4163274⟩,
  ⟨3904979,4163133⟩,
  ⟨3904830,4162993⟩,
  ⟨3904681,4162853⟩,
  ⟨3904533,4162713⟩,
  ⟨3904384,4162572⟩,
  ⟨3904236,4162432⟩,
  ⟨3904088,4162292⟩,
  ⟨3903939,4162152⟩,
  ⟨3903791,4162012⟩,
  ⟨3903643,4161872⟩,
  ⟨3903494,4161732⟩
]

theorem screenA121100Block03232_03264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03232 screenA121100Boundary03264 screenA121100Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3232 screenA121100Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03264_03296 : List CellEndpoint := [
  ⟨3903346,4161592⟩,
  ⟨3903198,4161452⟩,
  ⟨3903050,4161312⟩,
  ⟨3902902,4161173⟩,
  ⟨3902754,4161033⟩,
  ⟨3902606,4160893⟩,
  ⟨3902458,4160753⟩,
  ⟨3902310,4160614⟩,
  ⟨3902162,4160474⟩,
  ⟨3902014,4160335⟩,
  ⟨3901866,4160195⟩,
  ⟨3901718,4160056⟩,
  ⟨3901571,4159916⟩,
  ⟨3901423,4159777⟩,
  ⟨3901275,4159637⟩,
  ⟨3901128,4159498⟩,
  ⟨3900980,4159359⟩,
  ⟨3900832,4159219⟩,
  ⟨3900685,4159080⟩,
  ⟨3900537,4158941⟩,
  ⟨3900390,4158802⟩,
  ⟨3900243,4158663⟩,
  ⟨3900095,4158524⟩,
  ⟨3899948,4158385⟩,
  ⟨3899801,4158246⟩,
  ⟨3899654,4158107⟩,
  ⟨3899506,4157968⟩,
  ⟨3899359,4157829⟩,
  ⟨3899212,4157690⟩,
  ⟨3899065,4157551⟩,
  ⟨3898918,4157412⟩,
  ⟨3898771,4157274⟩
]

theorem screenA121100Block03264_03296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03264 screenA121100Boundary03296 screenA121100Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3264 screenA121100Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03296_03328 : List CellEndpoint := [
  ⟨3898624,4157135⟩,
  ⟨3898477,4156996⟩,
  ⟨3898330,4156858⟩,
  ⟨3898184,4156719⟩,
  ⟨3898037,4156581⟩,
  ⟨3897890,4156442⟩,
  ⟨3897743,4156304⟩,
  ⟨3897597,4156165⟩,
  ⟨3897450,4156027⟩,
  ⟨3897303,4155888⟩,
  ⟨3897157,4155750⟩,
  ⟨3897010,4155612⟩,
  ⟨3896864,4155474⟩,
  ⟨3896718,4155335⟩,
  ⟨3896571,4155197⟩,
  ⟨3896425,4155059⟩,
  ⟨3896278,4154921⟩,
  ⟨3896132,4154783⟩,
  ⟨3895986,4154645⟩,
  ⟨3895840,4154507⟩,
  ⟨3895694,4154369⟩,
  ⟨3895547,4154231⟩,
  ⟨3895401,4154093⟩,
  ⟨3895255,4153955⟩,
  ⟨3895109,4153818⟩,
  ⟨3894963,4153680⟩,
  ⟨3894817,4153542⟩,
  ⟨3894672,4153404⟩,
  ⟨3894526,4153267⟩,
  ⟨3894380,4153129⟩,
  ⟨3894234,4152992⟩,
  ⟨3894088,4152854⟩
]

theorem screenA121100Block03296_03328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03296 screenA121100Boundary03328 screenA121100Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3296 screenA121100Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03328_03360 : List CellEndpoint := [
  ⟨3893943,4152717⟩,
  ⟨3893797,4152579⟩,
  ⟨3893652,4152442⟩,
  ⟨3893506,4152304⟩,
  ⟨3893360,4152167⟩,
  ⟨3893215,4152030⟩,
  ⟨3893069,4151892⟩,
  ⟨3892924,4151755⟩,
  ⟨3892779,4151618⟩,
  ⟨3892633,4151481⟩,
  ⟨3892488,4151344⟩,
  ⟨3892343,4151207⟩,
  ⟨3892198,4151070⟩,
  ⟨3892052,4150933⟩,
  ⟨3891907,4150796⟩,
  ⟨3891762,4150659⟩,
  ⟨3891617,4150522⟩,
  ⟨3891472,4150385⟩,
  ⟨3891327,4150248⟩,
  ⟨3891182,4150111⟩,
  ⟨3891037,4149975⟩,
  ⟨3890892,4149838⟩,
  ⟨3890747,4149701⟩,
  ⟨3890603,4149564⟩,
  ⟨3890458,4149428⟩,
  ⟨3890313,4149291⟩,
  ⟨3890169,4149155⟩,
  ⟨3890024,4149018⟩,
  ⟨3889879,4148882⟩,
  ⟨3889735,4148745⟩,
  ⟨3889590,4148609⟩,
  ⟨3889446,4148473⟩
]

theorem screenA121100Block03328_03360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03328 screenA121100Boundary03360 screenA121100Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3328 screenA121100Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03360_03392 : List CellEndpoint := [
  ⟨3889301,4148336⟩,
  ⟨3889157,4148200⟩,
  ⟨3889012,4148064⟩,
  ⟨3888868,4147928⟩,
  ⟨3888724,4147791⟩,
  ⟨3888580,4147655⟩,
  ⟨3888435,4147519⟩,
  ⟨3888291,4147383⟩,
  ⟨3888147,4147247⟩,
  ⟨3888003,4147111⟩,
  ⟨3887859,4146975⟩,
  ⟨3887715,4146839⟩,
  ⟨3887571,4146703⟩,
  ⟨3887427,4146568⟩,
  ⟨3887283,4146432⟩,
  ⟨3887139,4146296⟩,
  ⟨3886995,4146160⟩,
  ⟨3886851,4146025⟩,
  ⟨3886708,4145889⟩,
  ⟨3886564,4145753⟩,
  ⟨3886420,4145618⟩,
  ⟨3886276,4145482⟩,
  ⟨3886133,4145347⟩,
  ⟨3885989,4145211⟩,
  ⟨3885846,4145076⟩,
  ⟨3885702,4144940⟩,
  ⟨3885559,4144805⟩,
  ⟨3885415,4144670⟩,
  ⟨3885272,4144534⟩,
  ⟨3885129,4144399⟩,
  ⟨3884985,4144264⟩,
  ⟨3884842,4144129⟩
]

theorem screenA121100Block03360_03392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03360 screenA121100Boundary03392 screenA121100Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3360 screenA121100Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03392_03424 : List CellEndpoint := [
  ⟨3884699,4143993⟩,
  ⟨3884555,4143858⟩,
  ⟨3884412,4143723⟩,
  ⟨3884269,4143588⟩,
  ⟨3884126,4143453⟩,
  ⟨3883983,4143318⟩,
  ⟨3883840,4143183⟩,
  ⟨3883697,4143048⟩,
  ⟨3883554,4142913⟩,
  ⟨3883411,4142779⟩,
  ⟨3883268,4142644⟩,
  ⟨3883125,4142509⟩,
  ⟨3882983,4142374⟩,
  ⟨3882840,4142240⟩,
  ⟨3882697,4142105⟩,
  ⟨3882554,4141970⟩,
  ⟨3882412,4141836⟩,
  ⟨3882269,4141701⟩,
  ⟨3882127,4141567⟩,
  ⟨3881984,4141432⟩,
  ⟨3881842,4141298⟩,
  ⟨3881699,4141163⟩,
  ⟨3881557,4141029⟩,
  ⟨3881414,4140895⟩,
  ⟨3881272,4140760⟩,
  ⟨3881130,4140626⟩,
  ⟨3880987,4140492⟩,
  ⟨3880845,4140358⟩,
  ⟨3880703,4140223⟩,
  ⟨3880561,4140089⟩,
  ⟨3880419,4139955⟩,
  ⟨3880277,4139821⟩
]

theorem screenA121100Block03392_03424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03392 screenA121100Boundary03424 screenA121100Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3392 screenA121100Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03424_03456 : List CellEndpoint := [
  ⟨3880134,4139687⟩,
  ⟨3879992,4139553⟩,
  ⟨3879850,4139419⟩,
  ⟨3879709,4139285⟩,
  ⟨3879567,4139151⟩,
  ⟨3879425,4139018⟩,
  ⟨3879283,4138884⟩,
  ⟨3879141,4138750⟩,
  ⟨3878999,4138616⟩,
  ⟨3878858,4138483⟩,
  ⟨3878716,4138349⟩,
  ⟨3878574,4138215⟩,
  ⟨3878433,4138082⟩,
  ⟨3878291,4137948⟩,
  ⟨3878150,4137815⟩,
  ⟨3878008,4137681⟩,
  ⟨3877867,4137548⟩,
  ⟨3877725,4137414⟩,
  ⟨3877584,4137281⟩,
  ⟨3877442,4137147⟩,
  ⟨3877301,4137014⟩,
  ⟨3877160,4136881⟩,
  ⟨3877018,4136748⟩,
  ⟨3876877,4136614⟩,
  ⟨3876736,4136481⟩,
  ⟨3876595,4136348⟩,
  ⟨3876454,4136215⟩,
  ⟨3876313,4136082⟩,
  ⟨3876172,4135949⟩,
  ⟨3876031,4135816⟩,
  ⟨3875890,4135683⟩,
  ⟨3875749,4135550⟩
]

theorem screenA121100Block03424_03456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03424 screenA121100Boundary03456 screenA121100Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3424 screenA121100Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03456_03488 : List CellEndpoint := [
  ⟨3875608,4135417⟩,
  ⟨3875467,4135284⟩,
  ⟨3875326,4135151⟩,
  ⟨3875186,4135018⟩,
  ⟨3875045,4134886⟩,
  ⟨3874904,4134753⟩,
  ⟨3874763,4134620⟩,
  ⟨3874623,4134488⟩,
  ⟨3874482,4134355⟩,
  ⟨3874342,4134222⟩,
  ⟨3874201,4134090⟩,
  ⟨3874061,4133957⟩,
  ⟨3873920,4133825⟩,
  ⟨3873780,4133692⟩,
  ⟨3873639,4133560⟩,
  ⟨3873499,4133428⟩,
  ⟨3873359,4133295⟩,
  ⟨3873218,4133163⟩,
  ⟨3873078,4133031⟩,
  ⟨3872938,4132898⟩,
  ⟨3872798,4132766⟩,
  ⟨3872658,4132634⟩,
  ⟨3872517,4132502⟩,
  ⟨3872377,4132370⟩,
  ⟨3872237,4132238⟩,
  ⟨3872097,4132106⟩,
  ⟨3871957,4131974⟩,
  ⟨3871817,4131842⟩,
  ⟨3871678,4131710⟩,
  ⟨3871538,4131578⟩,
  ⟨3871398,4131446⟩,
  ⟨3871258,4131314⟩
]

theorem screenA121100Block03456_03488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03456 screenA121100Boundary03488 screenA121100Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3456 screenA121100Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03488_03520 : List CellEndpoint := [
  ⟨3871118,4131182⟩,
  ⟨3870979,4131050⟩,
  ⟨3870839,4130919⟩,
  ⟨3870699,4130787⟩,
  ⟨3870560,4130655⟩,
  ⟨3870420,4130524⟩,
  ⟨3870281,4130392⟩,
  ⟨3870141,4130260⟩,
  ⟨3870002,4130129⟩,
  ⟨3869862,4129997⟩,
  ⟨3869723,4129866⟩,
  ⟨3869584,4129735⟩,
  ⟨3869444,4129603⟩,
  ⟨3869305,4129472⟩,
  ⟨3869166,4129340⟩,
  ⟨3869027,4129209⟩,
  ⟨3868887,4129078⟩,
  ⟨3868748,4128947⟩,
  ⟨3868609,4128815⟩,
  ⟨3868470,4128684⟩,
  ⟨3868331,4128553⟩,
  ⟨3868192,4128422⟩,
  ⟨3868053,4128291⟩,
  ⟨3867914,4128160⟩,
  ⟨3867775,4128029⟩,
  ⟨3867636,4127898⟩,
  ⟨3867497,4127767⟩,
  ⟨3867359,4127636⟩,
  ⟨3867220,4127505⟩,
  ⟨3867081,4127374⟩,
  ⟨3866943,4127244⟩,
  ⟨3866804,4127113⟩
]

theorem screenA121100Block03488_03520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03488 screenA121100Boundary03520 screenA121100Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3488 screenA121100Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03520_03552 : List CellEndpoint := [
  ⟨3866665,4126982⟩,
  ⟨3866527,4126852⟩,
  ⟨3866388,4126721⟩,
  ⟨3866250,4126590⟩,
  ⟨3866111,4126460⟩,
  ⟨3865973,4126329⟩,
  ⟨3865834,4126199⟩,
  ⟨3865696,4126068⟩,
  ⟨3865558,4125938⟩,
  ⟨3865419,4125807⟩,
  ⟨3865281,4125677⟩,
  ⟨3865143,4125546⟩,
  ⟨3865005,4125416⟩,
  ⟨3864866,4125286⟩,
  ⟨3864728,4125155⟩,
  ⟨3864590,4125025⟩,
  ⟨3864452,4124895⟩,
  ⟨3864314,4124765⟩,
  ⟨3864176,4124635⟩,
  ⟨3864038,4124505⟩,
  ⟨3863900,4124375⟩,
  ⟨3863762,4124245⟩,
  ⟨3863624,4124115⟩,
  ⟨3863487,4123985⟩,
  ⟨3863349,4123855⟩,
  ⟨3863211,4123725⟩,
  ⟨3863073,4123595⟩,
  ⟨3862936,4123465⟩,
  ⟨3862798,4123335⟩,
  ⟨3862660,4123205⟩,
  ⟨3862523,4123076⟩,
  ⟨3862385,4122946⟩
]

theorem screenA121100Block03520_03552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03520 screenA121100Boundary03552 screenA121100Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3520 screenA121100Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03552_03584 : List CellEndpoint := [
  ⟨3862248,4122816⟩,
  ⟨3862110,4122687⟩,
  ⟨3861973,4122557⟩,
  ⟨3861835,4122428⟩,
  ⟨3861698,4122298⟩,
  ⟨3861561,4122169⟩,
  ⟨3861423,4122039⟩,
  ⟨3861286,4121910⟩,
  ⟨3861149,4121780⟩,
  ⟨3861012,4121651⟩,
  ⟨3860875,4121521⟩,
  ⟨3860737,4121392⟩,
  ⟨3860600,4121263⟩,
  ⟨3860463,4121134⟩,
  ⟨3860326,4121004⟩,
  ⟨3860189,4120875⟩,
  ⟨3860052,4120746⟩,
  ⟨3859915,4120617⟩,
  ⟨3859778,4120488⟩,
  ⟨3859642,4120359⟩,
  ⟨3859505,4120230⟩,
  ⟨3859368,4120101⟩,
  ⟨3859231,4119972⟩,
  ⟨3859094,4119843⟩,
  ⟨3858958,4119714⟩,
  ⟨3858821,4119585⟩,
  ⟨3858684,4119456⟩,
  ⟨3858548,4119328⟩,
  ⟨3858411,4119199⟩,
  ⟨3858275,4119070⟩,
  ⟨3858138,4118941⟩,
  ⟨3858002,4118813⟩
]

theorem screenA121100Block03552_03584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03552 screenA121100Boundary03584 screenA121100Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3552 screenA121100Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03072_03136 : List CellEndpoint := screenA121100Rows03072_03104++screenA121100Rows03104_03136
theorem screenA121100Block03072_03136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary03136 screenA121100Rows03072_03136 :=
  screenA121100Block03072_03104.append screenA121100Block03104_03136

def screenA121100Rows03136_03200 : List CellEndpoint := screenA121100Rows03136_03168++screenA121100Rows03168_03200
theorem screenA121100Block03136_03200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03136 screenA121100Boundary03200 screenA121100Rows03136_03200 :=
  screenA121100Block03136_03168.append screenA121100Block03168_03200

def screenA121100Rows03072_03200 : List CellEndpoint := screenA121100Rows03072_03136++screenA121100Rows03136_03200
theorem screenA121100Block03072_03200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary03200 screenA121100Rows03072_03200 :=
  screenA121100Block03072_03136.append screenA121100Block03136_03200

def screenA121100Rows03200_03264 : List CellEndpoint := screenA121100Rows03200_03232++screenA121100Rows03232_03264
theorem screenA121100Block03200_03264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03200 screenA121100Boundary03264 screenA121100Rows03200_03264 :=
  screenA121100Block03200_03232.append screenA121100Block03232_03264

def screenA121100Rows03264_03328 : List CellEndpoint := screenA121100Rows03264_03296++screenA121100Rows03296_03328
theorem screenA121100Block03264_03328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03264 screenA121100Boundary03328 screenA121100Rows03264_03328 :=
  screenA121100Block03264_03296.append screenA121100Block03296_03328

def screenA121100Rows03200_03328 : List CellEndpoint := screenA121100Rows03200_03264++screenA121100Rows03264_03328
theorem screenA121100Block03200_03328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03200 screenA121100Boundary03328 screenA121100Rows03200_03328 :=
  screenA121100Block03200_03264.append screenA121100Block03264_03328

def screenA121100Rows03072_03328 : List CellEndpoint := screenA121100Rows03072_03200++screenA121100Rows03200_03328
theorem screenA121100Block03072_03328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary03328 screenA121100Rows03072_03328 :=
  screenA121100Block03072_03200.append screenA121100Block03200_03328

def screenA121100Rows03328_03392 : List CellEndpoint := screenA121100Rows03328_03360++screenA121100Rows03360_03392
theorem screenA121100Block03328_03392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03328 screenA121100Boundary03392 screenA121100Rows03328_03392 :=
  screenA121100Block03328_03360.append screenA121100Block03360_03392

def screenA121100Rows03392_03456 : List CellEndpoint := screenA121100Rows03392_03424++screenA121100Rows03424_03456
theorem screenA121100Block03392_03456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03392 screenA121100Boundary03456 screenA121100Rows03392_03456 :=
  screenA121100Block03392_03424.append screenA121100Block03424_03456

def screenA121100Rows03328_03456 : List CellEndpoint := screenA121100Rows03328_03392++screenA121100Rows03392_03456
theorem screenA121100Block03328_03456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03328 screenA121100Boundary03456 screenA121100Rows03328_03456 :=
  screenA121100Block03328_03392.append screenA121100Block03392_03456

def screenA121100Rows03456_03520 : List CellEndpoint := screenA121100Rows03456_03488++screenA121100Rows03488_03520
theorem screenA121100Block03456_03520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03456 screenA121100Boundary03520 screenA121100Rows03456_03520 :=
  screenA121100Block03456_03488.append screenA121100Block03488_03520

def screenA121100Rows03520_03584 : List CellEndpoint := screenA121100Rows03520_03552++screenA121100Rows03552_03584
theorem screenA121100Block03520_03584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03520 screenA121100Boundary03584 screenA121100Rows03520_03584 :=
  screenA121100Block03520_03552.append screenA121100Block03552_03584

def screenA121100Rows03456_03584 : List CellEndpoint := screenA121100Rows03456_03520++screenA121100Rows03520_03584
theorem screenA121100Block03456_03584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03456 screenA121100Boundary03584 screenA121100Rows03456_03584 :=
  screenA121100Block03456_03520.append screenA121100Block03520_03584

def screenA121100Rows03328_03584 : List CellEndpoint := screenA121100Rows03328_03456++screenA121100Rows03456_03584
theorem screenA121100Block03328_03584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03328 screenA121100Boundary03584 screenA121100Rows03328_03584 :=
  screenA121100Block03328_03456.append screenA121100Block03456_03584

def screenA121100Rows03072_03584 : List CellEndpoint := screenA121100Rows03072_03328++screenA121100Rows03328_03584
theorem screenA121100Block03072_03584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary03584 screenA121100Rows03072_03584 :=
  screenA121100Block03072_03328.append screenA121100Block03328_03584

end V8.RealModel.ScreenGrid
