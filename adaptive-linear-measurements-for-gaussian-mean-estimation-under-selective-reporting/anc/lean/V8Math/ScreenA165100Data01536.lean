import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows01536_01568 : List CellEndpoint := [
  ⟨4326003,4562507⟩,
  ⟨4325716,4562234⟩,
  ⟨4325430,4561961⟩,
  ⟨4325143,4561688⟩,
  ⟨4324857,4561415⟩,
  ⟨4324571,4561143⟩,
  ⟨4324285,4560870⟩,
  ⟨4324000,4560598⟩,
  ⟨4323714,4560326⟩,
  ⟨4323429,4560054⟩,
  ⟨4323144,4559782⟩,
  ⟨4322859,4559511⟩,
  ⟨4322574,4559239⟩,
  ⟨4322289,4558968⟩,
  ⟨4322004,4558697⟩,
  ⟨4321720,4558426⟩,
  ⟨4321436,4558155⟩,
  ⟨4321152,4557885⟩,
  ⟨4320868,4557614⟩,
  ⟨4320584,4557344⟩,
  ⟨4320301,4557074⟩,
  ⟨4320017,4556804⟩,
  ⟨4319734,4556534⟩,
  ⟨4319451,4556264⟩,
  ⟨4319168,4555995⟩,
  ⟨4318886,4555725⟩,
  ⟨4318603,4555456⟩,
  ⟨4318321,4555187⟩,
  ⟨4318039,4554918⟩,
  ⟨4317756,4554649⟩,
  ⟨4317475,4554381⟩,
  ⟨4317193,4554112⟩
]

theorem screenA165100Block01536_01568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01536 screenA165100Boundary01568 screenA165100Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1536 screenA165100Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01568_01600 : List CellEndpoint := [
  ⟨4316911,4553844⟩,
  ⟨4316630,4553576⟩,
  ⟨4316349,4553308⟩,
  ⟨4316068,4553040⟩,
  ⟨4315787,4552773⟩,
  ⟨4315506,4552505⟩,
  ⟨4315225,4552238⟩,
  ⟨4314945,4551971⟩,
  ⟨4314665,4551704⟩,
  ⟨4314385,4551437⟩,
  ⟨4314105,4551170⟩,
  ⟨4313825,4550904⟩,
  ⟨4313545,4550637⟩,
  ⟨4313266,4550371⟩,
  ⟨4312986,4550105⟩,
  ⟨4312707,4549839⟩,
  ⟨4312428,4549573⟩,
  ⟨4312149,4549307⟩,
  ⟨4311871,4549042⟩,
  ⟨4311592,4548777⟩,
  ⟨4311314,4548511⟩,
  ⟨4311036,4548246⟩,
  ⟨4310758,4547982⟩,
  ⟨4310480,4547717⟩,
  ⟨4310202,4547452⟩,
  ⟨4309925,4547188⟩,
  ⟨4309647,4546924⟩,
  ⟨4309370,4546660⟩,
  ⟨4309093,4546396⟩,
  ⟨4308816,4546132⟩,
  ⟨4308539,4545868⟩,
  ⟨4308263,4545605⟩
]

theorem screenA165100Block01568_01600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01568 screenA165100Boundary01600 screenA165100Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1568 screenA165100Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01600_01632 : List CellEndpoint := [
  ⟨4307986,4545341⟩,
  ⟨4307710,4545078⟩,
  ⟨4307434,4544815⟩,
  ⟨4307158,4544552⟩,
  ⟨4306882,4544289⟩,
  ⟨4306606,4544027⟩,
  ⟨4306331,4543764⟩,
  ⟨4306055,4543502⟩,
  ⟨4305780,4543240⟩,
  ⟨4305505,4542978⟩,
  ⟨4305230,4542716⟩,
  ⟨4304955,4542454⟩,
  ⟨4304681,4542193⟩,
  ⟨4304406,4541931⟩,
  ⟨4304132,4541670⟩,
  ⟨4303858,4541409⟩,
  ⟨4303584,4541148⟩,
  ⟨4303310,4540887⟩,
  ⟨4303037,4540627⟩,
  ⟨4302763,4540366⟩,
  ⟨4302490,4540106⟩,
  ⟨4302217,4539845⟩,
  ⟨4301943,4539585⟩,
  ⟨4301671,4539325⟩,
  ⟨4301398,4539066⟩,
  ⟨4301125,4538806⟩,
  ⟨4300853,4538547⟩,
  ⟨4300580,4538287⟩,
  ⟨4300308,4538028⟩,
  ⟨4300036,4537769⟩,
  ⟨4299764,4537510⟩,
  ⟨4299493,4537251⟩
]

theorem screenA165100Block01600_01632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01600 screenA165100Boundary01632 screenA165100Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1600 screenA165100Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01632_01664 : List CellEndpoint := [
  ⟨4299221,4536993⟩,
  ⟨4298950,4536734⟩,
  ⟨4298679,4536476⟩,
  ⟨4298408,4536218⟩,
  ⟨4298137,4535960⟩,
  ⟨4297866,4535702⟩,
  ⟨4297595,4535444⟩,
  ⟨4297325,4535186⟩,
  ⟨4297054,4534929⟩,
  ⟨4296784,4534672⟩,
  ⟨4296514,4534414⟩,
  ⟨4296244,4534157⟩,
  ⟨4295974,4533900⟩,
  ⟨4295705,4533644⟩,
  ⟨4295435,4533387⟩,
  ⟨4295166,4533131⟩,
  ⟨4294897,4532874⟩,
  ⟨4294628,4532618⟩,
  ⟨4294359,4532362⟩,
  ⟨4294090,4532106⟩,
  ⟨4293822,4531850⟩,
  ⟨4293553,4531595⟩,
  ⟨4293285,4531339⟩,
  ⟨4293017,4531084⟩,
  ⟨4292749,4530829⟩,
  ⟨4292481,4530574⟩,
  ⟨4292214,4530319⟩,
  ⟨4291946,4530064⟩,
  ⟨4291679,4529809⟩,
  ⟨4291411,4529555⟩,
  ⟨4291144,4529301⟩,
  ⟨4290877,4529046⟩
]

theorem screenA165100Block01632_01664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01632 screenA165100Boundary01664 screenA165100Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1632 screenA165100Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01664_01696 : List CellEndpoint := [
  ⟨4290611,4528792⟩,
  ⟨4290344,4528538⟩,
  ⟨4290077,4528285⟩,
  ⟨4289811,4528031⟩,
  ⟨4289545,4527777⟩,
  ⟨4289279,4527524⟩,
  ⟨4289013,4527271⟩,
  ⟨4288747,4527018⟩,
  ⟨4288481,4526765⟩,
  ⟨4288216,4526512⟩,
  ⟨4287950,4526259⟩,
  ⟨4287685,4526007⟩,
  ⟨4287420,4525754⟩,
  ⟨4287155,4525502⟩,
  ⟨4286890,4525250⟩,
  ⟨4286626,4524998⟩,
  ⟨4286361,4524746⟩,
  ⟨4286097,4524494⟩,
  ⟨4285833,4524243⟩,
  ⟨4285569,4523991⟩,
  ⟨4285305,4523740⟩,
  ⟨4285041,4523489⟩,
  ⟨4284777,4523238⟩,
  ⟨4284514,4522987⟩,
  ⟨4284250,4522736⟩,
  ⟨4283987,4522486⟩,
  ⟨4283724,4522235⟩,
  ⟨4283461,4521985⟩,
  ⟨4283198,4521734⟩,
  ⟨4282936,4521484⟩,
  ⟨4282673,4521234⟩,
  ⟨4282411,4520985⟩
]

theorem screenA165100Block01664_01696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01664 screenA165100Boundary01696 screenA165100Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1664 screenA165100Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01696_01728 : List CellEndpoint := [
  ⟨4282148,4520735⟩,
  ⟨4281886,4520485⟩,
  ⟨4281624,4520236⟩,
  ⟨4281363,4519987⟩,
  ⟨4281101,4519738⟩,
  ⟨4280839,4519489⟩,
  ⟨4280578,4519240⟩,
  ⟨4280317,4518991⟩,
  ⟨4280056,4518742⟩,
  ⟨4279795,4518494⟩,
  ⟨4279534,4518245⟩,
  ⟨4279273,4517997⟩,
  ⟨4279012,4517749⟩,
  ⟨4278752,4517501⟩,
  ⟨4278492,4517253⟩,
  ⟨4278231,4517006⟩,
  ⟨4277971,4516758⟩,
  ⟨4277712,4516511⟩,
  ⟨4277452,4516264⟩,
  ⟨4277192,4516016⟩,
  ⟨4276933,4515769⟩,
  ⟨4276673,4515522⟩,
  ⟨4276414,4515276⟩,
  ⟨4276155,4515029⟩,
  ⟨4275896,4514783⟩,
  ⟨4275637,4514536⟩,
  ⟨4275379,4514290⟩,
  ⟨4275120,4514044⟩,
  ⟨4274862,4513798⟩,
  ⟨4274604,4513552⟩,
  ⟨4274345,4513306⟩,
  ⟨4274087,4513061⟩
]

theorem screenA165100Block01696_01728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01696 screenA165100Boundary01728 screenA165100Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1696 screenA165100Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01728_01760 : List CellEndpoint := [
  ⟨4273830,4512815⟩,
  ⟨4273572,4512570⟩,
  ⟨4273314,4512325⟩,
  ⟨4273057,4512080⟩,
  ⟨4272800,4511835⟩,
  ⟨4272542,4511590⟩,
  ⟨4272285,4511345⟩,
  ⟨4272028,4511101⟩,
  ⟨4271772,4510856⟩,
  ⟨4271515,4510612⟩,
  ⟨4271259,4510368⟩,
  ⟨4271002,4510124⟩,
  ⟨4270746,4509880⟩,
  ⟨4270490,4509636⟩,
  ⟨4270234,4509393⟩,
  ⟨4269978,4509149⟩,
  ⟨4269722,4508906⟩,
  ⟨4269467,4508662⟩,
  ⟨4269211,4508419⟩,
  ⟨4268956,4508176⟩,
  ⟨4268701,4507933⟩,
  ⟨4268446,4507691⟩,
  ⟨4268191,4507448⟩,
  ⟨4267936,4507205⟩,
  ⟨4267681,4506963⟩,
  ⟨4267427,4506721⟩,
  ⟨4267172,4506479⟩,
  ⟨4266918,4506237⟩,
  ⟨4266664,4505995⟩,
  ⟨4266410,4505753⟩,
  ⟨4266156,4505511⟩,
  ⟨4265902,4505270⟩
]

theorem screenA165100Block01728_01760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01728 screenA165100Boundary01760 screenA165100Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1728 screenA165100Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01760_01792 : List CellEndpoint := [
  ⟨4265649,4505029⟩,
  ⟨4265395,4504787⟩,
  ⟨4265142,4504546⟩,
  ⟨4264889,4504305⟩,
  ⟨4264636,4504064⟩,
  ⟨4264383,4503824⟩,
  ⟨4264130,4503583⟩,
  ⟨4263877,4503342⟩,
  ⟨4263625,4503102⟩,
  ⟨4263372,4502862⟩,
  ⟨4263120,4502622⟩,
  ⟨4262868,4502382⟩,
  ⟨4262616,4502142⟩,
  ⟨4262364,4501902⟩,
  ⟨4262112,4501662⟩,
  ⟨4261860,4501423⟩,
  ⟨4261609,4501183⟩,
  ⟨4261357,4500944⟩,
  ⟨4261106,4500705⟩,
  ⟨4260855,4500466⟩,
  ⟨4260604,4500227⟩,
  ⟨4260353,4499988⟩,
  ⟨4260102,4499750⟩,
  ⟨4259852,4499511⟩,
  ⟨4259601,4499273⟩,
  ⟨4259351,4499035⟩,
  ⟨4259100,4498796⟩,
  ⟨4258850,4498558⟩,
  ⟨4258600,4498320⟩,
  ⟨4258350,4498083⟩,
  ⟨4258101,4497845⟩,
  ⟨4257851,4497607⟩
]

theorem screenA165100Block01760_01792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01760 screenA165100Boundary01792 screenA165100Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1760 screenA165100Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01792_01824 : List CellEndpoint := [
  ⟨4257602,4497370⟩,
  ⟨4257352,4497133⟩,
  ⟨4257103,4496895⟩,
  ⟨4256854,4496658⟩,
  ⟨4256605,4496421⟩,
  ⟨4256356,4496185⟩,
  ⟨4256107,4495948⟩,
  ⟨4255859,4495711⟩,
  ⟨4255610,4495475⟩,
  ⟨4255362,4495239⟩,
  ⟨4255113,4495002⟩,
  ⟨4254865,4494766⟩,
  ⟨4254617,4494530⟩,
  ⟨4254369,4494294⟩,
  ⟨4254122,4494059⟩,
  ⟨4253874,4493823⟩,
  ⟨4253626,4493587⟩,
  ⟨4253379,4493352⟩,
  ⟨4253132,4493117⟩,
  ⟨4252885,4492882⟩,
  ⟨4252638,4492647⟩,
  ⟨4252391,4492412⟩,
  ⟨4252144,4492177⟩,
  ⟨4251897,4491942⟩,
  ⟨4251651,4491708⟩,
  ⟨4251404,4491473⟩,
  ⟨4251158,4491239⟩,
  ⟨4250912,4491005⟩,
  ⟨4250666,4490771⟩,
  ⟨4250420,4490537⟩,
  ⟨4250174,4490303⟩,
  ⟨4249929,4490069⟩
]

theorem screenA165100Block01792_01824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01792 screenA165100Boundary01824 screenA165100Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1792 screenA165100Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01824_01856 : List CellEndpoint := [
  ⟨4249683,4489835⟩,
  ⟨4249438,4489602⟩,
  ⟨4249192,4489368⟩,
  ⟨4248947,4489135⟩,
  ⟨4248702,4488902⟩,
  ⟨4248457,4488669⟩,
  ⟨4248212,4488436⟩,
  ⟨4247968,4488203⟩,
  ⟨4247723,4487971⟩,
  ⟨4247479,4487738⟩,
  ⟨4247234,4487505⟩,
  ⟨4246990,4487273⟩,
  ⟨4246746,4487041⟩,
  ⟨4246502,4486809⟩,
  ⟨4246258,4486577⟩,
  ⟨4246014,4486345⟩,
  ⟨4245771,4486113⟩,
  ⟨4245527,4485881⟩,
  ⟨4245284,4485650⟩,
  ⟨4245041,4485418⟩,
  ⟨4244797,4485187⟩,
  ⟨4244554,4484956⟩,
  ⟨4244312,4484725⟩,
  ⟨4244069,4484494⟩,
  ⟨4243826,4484263⟩,
  ⟨4243584,4484032⟩,
  ⟨4243341,4483802⟩,
  ⟨4243099,4483571⟩,
  ⟨4242857,4483341⟩,
  ⟨4242615,4483111⟩,
  ⟨4242373,4482880⟩,
  ⟨4242131,4482650⟩
]

theorem screenA165100Block01824_01856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01824 screenA165100Boundary01856 screenA165100Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1824 screenA165100Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01856_01888 : List CellEndpoint := [
  ⟨4241889,4482420⟩,
  ⟨4241647,4482191⟩,
  ⟨4241406,4481961⟩,
  ⟨4241165,4481731⟩,
  ⟨4240923,4481502⟩,
  ⟨4240682,4481272⟩,
  ⟨4240441,4481043⟩,
  ⟨4240200,4480814⟩,
  ⟨4239960,4480585⟩,
  ⟨4239719,4480356⟩,
  ⟨4239478,4480127⟩,
  ⟨4239238,4479898⟩,
  ⟨4238998,4479670⟩,
  ⟨4238757,4479441⟩,
  ⟨4238517,4479213⟩,
  ⟨4238277,4478985⟩,
  ⟨4238037,4478757⟩,
  ⟨4237798,4478528⟩,
  ⟨4237558,4478301⟩,
  ⟨4237319,4478073⟩,
  ⟨4237079,4477845⟩,
  ⟨4236840,4477617⟩,
  ⟨4236601,4477390⟩,
  ⟨4236362,4477163⟩,
  ⟨4236123,4476935⟩,
  ⟨4235884,4476708⟩,
  ⟨4235645,4476481⟩,
  ⟨4235407,4476254⟩,
  ⟨4235168,4476027⟩,
  ⟨4234930,4475801⟩,
  ⟨4234692,4475574⟩,
  ⟨4234454,4475348⟩
]

theorem screenA165100Block01856_01888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01856 screenA165100Boundary01888 screenA165100Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1856 screenA165100Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01888_01920 : List CellEndpoint := [
  ⟨4234215,4475121⟩,
  ⟨4233978,4474895⟩,
  ⟨4233740,4474669⟩,
  ⟨4233502,4474443⟩,
  ⟨4233265,4474217⟩,
  ⟨4233027,4473991⟩,
  ⟨4232790,4473765⟩,
  ⟨4232553,4473539⟩,
  ⟨4232315,4473314⟩,
  ⟨4232078,4473089⟩,
  ⟨4231842,4472863⟩,
  ⟨4231605,4472638⟩,
  ⟨4231368,4472413⟩,
  ⟨4231132,4472188⟩,
  ⟨4230895,4471963⟩,
  ⟨4230659,4471738⟩,
  ⟨4230423,4471514⟩,
  ⟨4230187,4471289⟩,
  ⟨4229951,4471065⟩,
  ⟨4229715,4470840⟩,
  ⟨4229479,4470616⟩,
  ⟨4229243,4470392⟩,
  ⟨4229008,4470168⟩,
  ⟨4228772,4469944⟩,
  ⟨4228537,4469720⟩,
  ⟨4228302,4469497⟩,
  ⟨4228067,4469273⟩,
  ⟨4227832,4469050⟩,
  ⟨4227597,4468826⟩,
  ⟨4227362,4468603⟩,
  ⟨4227127,4468380⟩,
  ⟨4226893,4468157⟩
]

theorem screenA165100Block01888_01920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01888 screenA165100Boundary01920 screenA165100Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1888 screenA165100Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01920_01952 : List CellEndpoint := [
  ⟨4226658,4467934⟩,
  ⟨4226424,4467711⟩,
  ⟨4226190,4467488⟩,
  ⟨4225956,4467266⟩,
  ⟨4225722,4467043⟩,
  ⟨4225488,4466821⟩,
  ⟨4225254,4466599⟩,
  ⟨4225021,4466376⟩,
  ⟨4224787,4466154⟩,
  ⟨4224554,4465932⟩,
  ⟨4224320,4465710⟩,
  ⟨4224087,4465489⟩,
  ⟨4223854,4465267⟩,
  ⟨4223621,4465045⟩,
  ⟨4223388,4464824⟩,
  ⟨4223155,4464602⟩,
  ⟨4222923,4464381⟩,
  ⟨4222690,4464160⟩,
  ⟨4222457,4463939⟩,
  ⟨4222225,4463718⟩,
  ⟨4221993,4463497⟩,
  ⟨4221761,4463276⟩,
  ⟨4221529,4463056⟩,
  ⟨4221297,4462835⟩,
  ⟨4221065,4462615⟩,
  ⟨4220833,4462395⟩,
  ⟨4220602,4462174⟩,
  ⟨4220370,4461954⟩,
  ⟨4220139,4461734⟩,
  ⟨4219907,4461514⟩,
  ⟨4219676,4461294⟩,
  ⟨4219445,4461075⟩
]

theorem screenA165100Block01920_01952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01920 screenA165100Boundary01952 screenA165100Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1920 screenA165100Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01952_01984 : List CellEndpoint := [
  ⟨4219214,4460855⟩,
  ⟨4218983,4460636⟩,
  ⟨4218753,4460416⟩,
  ⟨4218522,4460197⟩,
  ⟨4218292,4459978⟩,
  ⟨4218061,4459759⟩,
  ⟨4217831,4459540⟩,
  ⟨4217601,4459321⟩,
  ⟨4217370,4459102⟩,
  ⟨4217140,4458883⟩,
  ⟨4216911,4458665⟩,
  ⟨4216681,4458446⟩,
  ⟨4216451,4458228⟩,
  ⟨4216221,4458010⟩,
  ⟨4215992,4457791⟩,
  ⟨4215763,4457573⟩,
  ⟨4215533,4457355⟩,
  ⟨4215304,4457137⟩,
  ⟨4215075,4456920⟩,
  ⟨4214846,4456702⟩,
  ⟨4214617,4456484⟩,
  ⟨4214389,4456267⟩,
  ⟨4214160,4456050⟩,
  ⟨4213931,4455832⟩,
  ⟨4213703,4455615⟩,
  ⟨4213475,4455398⟩,
  ⟨4213247,4455181⟩,
  ⟨4213018,4454964⟩,
  ⟨4212790,4454748⟩,
  ⟨4212562,4454531⟩,
  ⟨4212335,4454314⟩,
  ⟨4212107,4454098⟩
]

theorem screenA165100Block01952_01984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01952 screenA165100Boundary01984 screenA165100Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1952 screenA165100Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01984_02016 : List CellEndpoint := [
  ⟨4211879,4453881⟩,
  ⟨4211652,4453665⟩,
  ⟨4211425,4453449⟩,
  ⟨4211197,4453233⟩,
  ⟨4210970,4453017⟩,
  ⟨4210743,4452801⟩,
  ⟨4210516,4452585⟩,
  ⟨4210289,4452370⟩,
  ⟨4210062,4452154⟩,
  ⟨4209836,4451939⟩,
  ⟨4209609,4451723⟩,
  ⟨4209383,4451508⟩,
  ⟨4209156,4451293⟩,
  ⟨4208930,4451078⟩,
  ⟨4208704,4450863⟩,
  ⟨4208478,4450648⟩,
  ⟨4208252,4450433⟩,
  ⟨4208026,4450218⟩,
  ⟨4207800,4450004⟩,
  ⟨4207575,4449789⟩,
  ⟨4207349,4449575⟩,
  ⟨4207124,4449360⟩,
  ⟨4206898,4449146⟩,
  ⟨4206673,4448932⟩,
  ⟨4206448,4448718⟩,
  ⟨4206223,4448504⟩,
  ⟨4205998,4448290⟩,
  ⟨4205773,4448077⟩,
  ⟨4205548,4447863⟩,
  ⟨4205324,4447649⟩,
  ⟨4205099,4447436⟩,
  ⟨4204875,4447223⟩
]

theorem screenA165100Block01984_02016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01984 screenA165100Boundary02016 screenA165100Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1984 screenA165100Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02016_02048 : List CellEndpoint := [
  ⟨4204650,4447009⟩,
  ⟨4204426,4446796⟩,
  ⟨4204202,4446583⟩,
  ⟨4203978,4446370⟩,
  ⟨4203754,4446157⟩,
  ⟨4203530,4445945⟩,
  ⟨4203307,4445732⟩,
  ⟨4203083,4445519⟩,
  ⟨4202859,4445307⟩,
  ⟨4202636,4445095⟩,
  ⟨4202413,4444882⟩,
  ⟨4202189,4444670⟩,
  ⟨4201966,4444458⟩,
  ⟨4201743,4444246⟩,
  ⟨4201520,4444034⟩,
  ⟨4201297,4443822⟩,
  ⟨4201075,4443611⟩,
  ⟨4200852,4443399⟩,
  ⟨4200629,4443188⟩,
  ⟨4200407,4442976⟩,
  ⟨4200185,4442765⟩,
  ⟨4199962,4442554⟩,
  ⟨4199740,4442342⟩,
  ⟨4199518,4442131⟩,
  ⟨4199296,4441920⟩,
  ⟨4199074,4441710⟩,
  ⟨4198853,4441499⟩,
  ⟨4198631,4441288⟩,
  ⟨4198409,4441078⟩,
  ⟨4198188,4440867⟩,
  ⟨4197967,4440657⟩,
  ⟨4197745,4440446⟩
]

theorem screenA165100Block02016_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02016 screenA165100Boundary02048 screenA165100Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2016 screenA165100Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01536_01600 : List CellEndpoint := screenA165100Rows01536_01568++screenA165100Rows01568_01600
theorem screenA165100Block01536_01600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01536 screenA165100Boundary01600 screenA165100Rows01536_01600 :=
  screenA165100Block01536_01568.append screenA165100Block01568_01600

def screenA165100Rows01600_01664 : List CellEndpoint := screenA165100Rows01600_01632++screenA165100Rows01632_01664
theorem screenA165100Block01600_01664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01600 screenA165100Boundary01664 screenA165100Rows01600_01664 :=
  screenA165100Block01600_01632.append screenA165100Block01632_01664

def screenA165100Rows01536_01664 : List CellEndpoint := screenA165100Rows01536_01600++screenA165100Rows01600_01664
theorem screenA165100Block01536_01664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01536 screenA165100Boundary01664 screenA165100Rows01536_01664 :=
  screenA165100Block01536_01600.append screenA165100Block01600_01664

def screenA165100Rows01664_01728 : List CellEndpoint := screenA165100Rows01664_01696++screenA165100Rows01696_01728
theorem screenA165100Block01664_01728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01664 screenA165100Boundary01728 screenA165100Rows01664_01728 :=
  screenA165100Block01664_01696.append screenA165100Block01696_01728

def screenA165100Rows01728_01792 : List CellEndpoint := screenA165100Rows01728_01760++screenA165100Rows01760_01792
theorem screenA165100Block01728_01792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01728 screenA165100Boundary01792 screenA165100Rows01728_01792 :=
  screenA165100Block01728_01760.append screenA165100Block01760_01792

def screenA165100Rows01664_01792 : List CellEndpoint := screenA165100Rows01664_01728++screenA165100Rows01728_01792
theorem screenA165100Block01664_01792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01664 screenA165100Boundary01792 screenA165100Rows01664_01792 :=
  screenA165100Block01664_01728.append screenA165100Block01728_01792

def screenA165100Rows01536_01792 : List CellEndpoint := screenA165100Rows01536_01664++screenA165100Rows01664_01792
theorem screenA165100Block01536_01792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01536 screenA165100Boundary01792 screenA165100Rows01536_01792 :=
  screenA165100Block01536_01664.append screenA165100Block01664_01792

def screenA165100Rows01792_01856 : List CellEndpoint := screenA165100Rows01792_01824++screenA165100Rows01824_01856
theorem screenA165100Block01792_01856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01792 screenA165100Boundary01856 screenA165100Rows01792_01856 :=
  screenA165100Block01792_01824.append screenA165100Block01824_01856

def screenA165100Rows01856_01920 : List CellEndpoint := screenA165100Rows01856_01888++screenA165100Rows01888_01920
theorem screenA165100Block01856_01920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01856 screenA165100Boundary01920 screenA165100Rows01856_01920 :=
  screenA165100Block01856_01888.append screenA165100Block01888_01920

def screenA165100Rows01792_01920 : List CellEndpoint := screenA165100Rows01792_01856++screenA165100Rows01856_01920
theorem screenA165100Block01792_01920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01792 screenA165100Boundary01920 screenA165100Rows01792_01920 :=
  screenA165100Block01792_01856.append screenA165100Block01856_01920

def screenA165100Rows01920_01984 : List CellEndpoint := screenA165100Rows01920_01952++screenA165100Rows01952_01984
theorem screenA165100Block01920_01984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01920 screenA165100Boundary01984 screenA165100Rows01920_01984 :=
  screenA165100Block01920_01952.append screenA165100Block01952_01984

def screenA165100Rows01984_02048 : List CellEndpoint := screenA165100Rows01984_02016++screenA165100Rows02016_02048
theorem screenA165100Block01984_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01984 screenA165100Boundary02048 screenA165100Rows01984_02048 :=
  screenA165100Block01984_02016.append screenA165100Block02016_02048

def screenA165100Rows01920_02048 : List CellEndpoint := screenA165100Rows01920_01984++screenA165100Rows01984_02048
theorem screenA165100Block01920_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01920 screenA165100Boundary02048 screenA165100Rows01920_02048 :=
  screenA165100Block01920_01984.append screenA165100Block01984_02048

def screenA165100Rows01792_02048 : List CellEndpoint := screenA165100Rows01792_01920++screenA165100Rows01920_02048
theorem screenA165100Block01792_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01792 screenA165100Boundary02048 screenA165100Rows01792_02048 :=
  screenA165100Block01792_01920.append screenA165100Block01920_02048

def screenA165100Rows01536_02048 : List CellEndpoint := screenA165100Rows01536_01792++screenA165100Rows01792_02048
theorem screenA165100Block01536_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01536 screenA165100Boundary02048 screenA165100Rows01536_02048 :=
  screenA165100Block01536_01792.append screenA165100Block01792_02048

end V8.RealModel.ScreenGrid
