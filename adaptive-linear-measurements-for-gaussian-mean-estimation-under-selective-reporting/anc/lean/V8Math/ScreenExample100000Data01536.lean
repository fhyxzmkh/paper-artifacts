import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows01536_01568 : List CellEndpoint := [
  ⟨4207215,4449512⟩,
  ⟨4206921,4449233⟩,
  ⟨4206627,4448953⟩,
  ⟨4206333,4448674⟩,
  ⟨4206040,4448395⟩,
  ⟨4205746,4448116⟩,
  ⟨4205453,4447837⟩,
  ⟨4205160,4447559⟩,
  ⟨4204867,4447280⟩,
  ⟨4204574,4447002⟩,
  ⟨4204282,4446724⟩,
  ⟨4203990,4446446⟩,
  ⟨4203697,4446168⟩,
  ⟨4203405,4445891⟩,
  ⟨4203113,4445613⟩,
  ⟨4202822,4445336⟩,
  ⟨4202530,4445059⟩,
  ⟨4202239,4444782⟩,
  ⟨4201948,4444505⟩,
  ⟨4201657,4444229⟩,
  ⟨4201366,4443952⟩,
  ⟨4201075,4443676⟩,
  ⟨4200785,4443400⟩,
  ⟨4200494,4443124⟩,
  ⟨4200204,4442848⟩,
  ⟨4199914,4442572⟩,
  ⟨4199624,4442297⟩,
  ⟨4199335,4442021⟩,
  ⟨4199045,4441746⟩,
  ⟨4198756,4441471⟩,
  ⟨4198467,4441196⟩,
  ⟨4198178,4440921⟩
]

theorem screenExample100000Block01536_01568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01536 screenExample100000Boundary01568 screenExample100000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1536 screenExample100000Rows01536_01568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01568_01600 : List CellEndpoint := [
  ⟨4197889,4440647⟩,
  ⟨4197600,4440373⟩,
  ⟨4197312,4440098⟩,
  ⟨4197023,4439824⟩,
  ⟨4196735,4439550⟩,
  ⟨4196447,4439277⟩,
  ⟨4196159,4439003⟩,
  ⟨4195872,4438730⟩,
  ⟨4195584,4438456⟩,
  ⟨4195297,4438183⟩,
  ⟨4195010,4437910⟩,
  ⟨4194723,4437637⟩,
  ⟨4194436,4437365⟩,
  ⟨4194149,4437092⟩,
  ⟨4193863,4436820⟩,
  ⟨4193576,4436548⟩,
  ⟨4193290,4436276⟩,
  ⟨4193004,4436004⟩,
  ⟨4192718,4435732⟩,
  ⟨4192433,4435461⟩,
  ⟨4192147,4435189⟩,
  ⟨4191862,4434918⟩,
  ⟨4191576,4434647⟩,
  ⟨4191291,4434376⟩,
  ⟨4191006,4434105⟩,
  ⟨4190722,4433835⟩,
  ⟨4190437,4433564⟩,
  ⟨4190153,4433294⟩,
  ⟨4189868,4433024⟩,
  ⟨4189584,4432754⟩,
  ⟨4189300,4432484⟩,
  ⟨4189017,4432214⟩
]

theorem screenExample100000Block01568_01600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01568 screenExample100000Boundary01600 screenExample100000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1568 screenExample100000Rows01568_01600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01600_01632 : List CellEndpoint := [
  ⟨4188733,4431945⟩,
  ⟨4188450,4431675⟩,
  ⟨4188166,4431406⟩,
  ⟨4187883,4431137⟩,
  ⟨4187600,4430868⟩,
  ⟨4187317,4430599⟩,
  ⟨4187035,4430331⟩,
  ⟨4186752,4430062⟩,
  ⟨4186470,4429794⟩,
  ⟨4186188,4429526⟩,
  ⟨4185906,4429258⟩,
  ⟨4185624,4428990⟩,
  ⟨4185342,4428722⟩,
  ⟨4185060,4428455⟩,
  ⟨4184779,4428187⟩,
  ⟨4184498,4427920⟩,
  ⟨4184217,4427653⟩,
  ⟨4183936,4427386⟩,
  ⟨4183655,4427119⟩,
  ⟨4183374,4426852⟩,
  ⟨4183094,4426586⟩,
  ⟨4182814,4426320⟩,
  ⟨4182533,4426053⟩,
  ⟨4182253,4425787⟩,
  ⟨4181974,4425521⟩,
  ⟨4181694,4425256⟩,
  ⟨4181414,4424990⟩,
  ⟨4181135,4424725⟩,
  ⟨4180856,4424459⟩,
  ⟨4180577,4424194⟩,
  ⟨4180298,4423929⟩,
  ⟨4180019,4423664⟩
]

theorem screenExample100000Block01600_01632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01600 screenExample100000Boundary01632 screenExample100000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1600 screenExample100000Rows01600_01632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01632_01664 : List CellEndpoint := [
  ⟨4179740,4423400⟩,
  ⟨4179462,4423135⟩,
  ⟨4179184,4422871⟩,
  ⟨4178906,4422606⟩,
  ⟨4178628,4422342⟩,
  ⟨4178350,4422078⟩,
  ⟨4178072,4421814⟩,
  ⟨4177795,4421551⟩,
  ⟨4177517,4421287⟩,
  ⟨4177240,4421024⟩,
  ⟨4176963,4420761⟩,
  ⟨4176686,4420497⟩,
  ⟨4176409,4420234⟩,
  ⟨4176133,4419972⟩,
  ⟨4175856,4419709⟩,
  ⟨4175580,4419446⟩,
  ⟨4175304,4419184⟩,
  ⟨4175028,4418922⟩,
  ⟨4174752,4418660⟩,
  ⟨4174476,4418398⟩,
  ⟨4174200,4418136⟩,
  ⟨4173925,4417874⟩,
  ⟨4173650,4417613⟩,
  ⟨4173375,4417352⟩,
  ⟨4173100,4417090⟩,
  ⟨4172825,4416829⟩,
  ⟨4172550,4416568⟩,
  ⟨4172276,4416307⟩,
  ⟨4172001,4416047⟩,
  ⟨4171727,4415786⟩,
  ⟨4171453,4415526⟩,
  ⟨4171179,4415266⟩
]

theorem screenExample100000Block01632_01664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01632 screenExample100000Boundary01664 screenExample100000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1632 screenExample100000Rows01632_01664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01664_01696 : List CellEndpoint := [
  ⟨4170905,4415006⟩,
  ⟨4170632,4414746⟩,
  ⟨4170358,4414486⟩,
  ⟨4170085,4414226⟩,
  ⟨4169812,4413967⟩,
  ⟨4169539,4413707⟩,
  ⟨4169266,4413448⟩,
  ⟨4168993,4413189⟩,
  ⟨4168721,4412930⟩,
  ⟨4168448,4412671⟩,
  ⟨4168176,4412413⟩,
  ⟨4167904,4412154⟩,
  ⟨4167632,4411896⟩,
  ⟨4167360,4411638⟩,
  ⟨4167088,4411379⟩,
  ⟨4166817,4411121⟩,
  ⟨4166545,4410864⟩,
  ⟨4166274,4410606⟩,
  ⟨4166003,4410348⟩,
  ⟨4165732,4410091⟩,
  ⟨4165461,4409834⟩,
  ⟨4165190,4409577⟩,
  ⟨4164920,4409320⟩,
  ⟨4164649,4409063⟩,
  ⟨4164379,4408806⟩,
  ⟨4164109,4408550⟩,
  ⟨4163839,4408293⟩,
  ⟨4163569,4408037⟩,
  ⟨4163299,4407781⟩,
  ⟨4163030,4407525⟩,
  ⟨4162760,4407269⟩,
  ⟨4162491,4407013⟩
]

theorem screenExample100000Block01664_01696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01664 screenExample100000Boundary01696 screenExample100000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1664 screenExample100000Rows01664_01696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01696_01728 : List CellEndpoint := [
  ⟨4162222,4406757⟩,
  ⟨4161953,4406502⟩,
  ⟨4161684,4406247⟩,
  ⟨4161415,4405991⟩,
  ⟨4161147,4405736⟩,
  ⟨4160879,4405481⟩,
  ⟨4160610,4405227⟩,
  ⟨4160342,4404972⟩,
  ⟨4160074,4404717⟩,
  ⟨4159806,4404463⟩,
  ⟨4159539,4404209⟩,
  ⟨4159271,4403955⟩,
  ⟨4159004,4403701⟩,
  ⟨4158736,4403447⟩,
  ⟨4158469,4403193⟩,
  ⟨4158202,4402940⟩,
  ⟨4157935,4402686⟩,
  ⟨4157669,4402433⟩,
  ⟨4157402,4402180⟩,
  ⟨4157136,4401927⟩,
  ⟨4156869,4401674⟩,
  ⟨4156603,4401421⟩,
  ⟨4156337,4401168⟩,
  ⟨4156071,4400916⟩,
  ⟨4155806,4400664⟩,
  ⟨4155540,4400411⟩,
  ⟨4155275,4400159⟩,
  ⟨4155009,4399907⟩,
  ⟨4154744,4399656⟩,
  ⟨4154479,4399404⟩,
  ⟨4154214,4399152⟩,
  ⟨4153949,4398901⟩
]

theorem screenExample100000Block01696_01728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01696 screenExample100000Boundary01728 screenExample100000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1696 screenExample100000Rows01696_01728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01728_01760 : List CellEndpoint := [
  ⟨4153685,4398650⟩,
  ⟨4153420,4398398⟩,
  ⟨4153156,4398147⟩,
  ⟨4152892,4397896⟩,
  ⟨4152628,4397646⟩,
  ⟨4152364,4397395⟩,
  ⟨4152100,4397145⟩,
  ⟨4151836,4396894⟩,
  ⟨4151573,4396644⟩,
  ⟨4151309,4396394⟩,
  ⟨4151046,4396144⟩,
  ⟨4150783,4395894⟩,
  ⟨4150520,4395644⟩,
  ⟨4150257,4395395⟩,
  ⟨4149994,4395145⟩,
  ⟨4149732,4394896⟩,
  ⟨4149469,4394647⟩,
  ⟨4149207,4394398⟩,
  ⟨4148945,4394149⟩,
  ⟨4148683,4393900⟩,
  ⟨4148421,4393651⟩,
  ⟨4148159,4393403⟩,
  ⟨4147897,4393154⟩,
  ⟨4147636,4392906⟩,
  ⟨4147375,4392658⟩,
  ⟨4147113,4392410⟩,
  ⟨4146852,4392162⟩,
  ⟨4146591,4391914⟩,
  ⟨4146331,4391666⟩,
  ⟨4146070,4391419⟩,
  ⟨4145809,4391172⟩,
  ⟨4145549,4390924⟩
]

theorem screenExample100000Block01728_01760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01728 screenExample100000Boundary01760 screenExample100000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1728 screenExample100000Rows01728_01760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01760_01792 : List CellEndpoint := [
  ⟨4145289,4390677⟩,
  ⟨4145028,4390430⟩,
  ⟨4144768,4390183⟩,
  ⟨4144508,4389936⟩,
  ⟨4144249,4389690⟩,
  ⟨4143989,4389443⟩,
  ⟨4143730,4389197⟩,
  ⟨4143470,4388951⟩,
  ⟨4143211,4388705⟩,
  ⟨4142952,4388459⟩,
  ⟨4142693,4388213⟩,
  ⟨4142434,4387967⟩,
  ⟨4142175,4387721⟩,
  ⟨4141917,4387476⟩,
  ⟨4141658,4387231⟩,
  ⟨4141400,4386985⟩,
  ⟨4141142,4386740⟩,
  ⟨4140884,4386495⟩,
  ⟨4140626,4386250⟩,
  ⟨4140368,4386006⟩,
  ⟨4140110,4385761⟩,
  ⟨4139853,4385517⟩,
  ⟨4139595,4385272⟩,
  ⟨4139338,4385028⟩,
  ⟨4139081,4384784⟩,
  ⟨4138824,4384540⟩,
  ⟨4138567,4384296⟩,
  ⟨4138310,4384052⟩,
  ⟨4138054,4383809⟩,
  ⟨4137797,4383565⟩,
  ⟨4137541,4383322⟩,
  ⟨4137285,4383079⟩
]

theorem screenExample100000Block01760_01792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01760 screenExample100000Boundary01792 screenExample100000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1760 screenExample100000Rows01760_01792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01536_01600 : List CellEndpoint := screenExample100000Rows01536_01568++screenExample100000Rows01568_01600
theorem screenExample100000Block01536_01600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01536 screenExample100000Boundary01600 screenExample100000Rows01536_01600 :=
  screenExample100000Block01536_01568.append screenExample100000Block01568_01600

def screenExample100000Rows01600_01664 : List CellEndpoint := screenExample100000Rows01600_01632++screenExample100000Rows01632_01664
theorem screenExample100000Block01600_01664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01600 screenExample100000Boundary01664 screenExample100000Rows01600_01664 :=
  screenExample100000Block01600_01632.append screenExample100000Block01632_01664

def screenExample100000Rows01536_01664 : List CellEndpoint := screenExample100000Rows01536_01600++screenExample100000Rows01600_01664
theorem screenExample100000Block01536_01664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01536 screenExample100000Boundary01664 screenExample100000Rows01536_01664 :=
  screenExample100000Block01536_01600.append screenExample100000Block01600_01664

def screenExample100000Rows01664_01728 : List CellEndpoint := screenExample100000Rows01664_01696++screenExample100000Rows01696_01728
theorem screenExample100000Block01664_01728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01664 screenExample100000Boundary01728 screenExample100000Rows01664_01728 :=
  screenExample100000Block01664_01696.append screenExample100000Block01696_01728

def screenExample100000Rows01728_01792 : List CellEndpoint := screenExample100000Rows01728_01760++screenExample100000Rows01760_01792
theorem screenExample100000Block01728_01792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01728 screenExample100000Boundary01792 screenExample100000Rows01728_01792 :=
  screenExample100000Block01728_01760.append screenExample100000Block01760_01792

def screenExample100000Rows01664_01792 : List CellEndpoint := screenExample100000Rows01664_01728++screenExample100000Rows01728_01792
theorem screenExample100000Block01664_01792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01664 screenExample100000Boundary01792 screenExample100000Rows01664_01792 :=
  screenExample100000Block01664_01728.append screenExample100000Block01728_01792

def screenExample100000Rows01536_01792 : List CellEndpoint := screenExample100000Rows01536_01664++screenExample100000Rows01664_01792
theorem screenExample100000Block01536_01792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01536 screenExample100000Boundary01792 screenExample100000Rows01536_01792 :=
  screenExample100000Block01536_01664.append screenExample100000Block01664_01792

end V8.RealModel.ScreenGrid
