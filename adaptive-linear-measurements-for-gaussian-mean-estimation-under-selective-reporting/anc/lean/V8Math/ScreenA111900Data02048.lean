import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows02048_02080 : List CellEndpoint := [
  ⟨4101969,4349555⟩,
  ⟨4101743,4349341⟩,
  ⟨4101517,4349126⟩,
  ⟨4101292,4348913⟩,
  ⟨4101066,4348699⟩,
  ⟨4100841,4348485⟩,
  ⟨4100616,4348271⟩,
  ⟨4100390,4348058⟩,
  ⟨4100165,4347844⟩,
  ⟨4099940,4347631⟩,
  ⟨4099716,4347418⟩,
  ⟨4099491,4347205⟩,
  ⟨4099266,4346991⟩,
  ⟨4099042,4346778⟩,
  ⟨4098817,4346566⟩,
  ⟨4098593,4346353⟩,
  ⟨4098368,4346140⟩,
  ⟨4098144,4345927⟩,
  ⟨4097920,4345715⟩,
  ⟨4097696,4345503⟩,
  ⟨4097472,4345290⟩,
  ⟨4097249,4345078⟩,
  ⟨4097025,4344866⟩,
  ⟨4096801,4344654⟩,
  ⟨4096578,4344442⟩,
  ⟨4096354,4344230⟩,
  ⟨4096131,4344018⟩,
  ⟨4095908,4343807⟩,
  ⟨4095685,4343595⟩,
  ⟨4095462,4343383⟩,
  ⟨4095239,4343172⟩,
  ⟨4095016,4342961⟩
]

theorem screenA111900Block02048_02080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02048 screenA111900Boundary02080 screenA111900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2048 screenA111900Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02080_02112 : List CellEndpoint := [
  ⟨4094793,4342749⟩,
  ⟨4094571,4342538⟩,
  ⟨4094348,4342327⟩,
  ⟨4094126,4342116⟩,
  ⟨4093903,4341906⟩,
  ⟨4093681,4341695⟩,
  ⟨4093459,4341484⟩,
  ⟨4093237,4341274⟩,
  ⟨4093015,4341063⟩,
  ⟨4092793,4340853⟩,
  ⟨4092571,4340642⟩,
  ⟨4092350,4340432⟩,
  ⟨4092128,4340222⟩,
  ⟨4091907,4340012⟩,
  ⟨4091685,4339802⟩,
  ⟨4091464,4339592⟩,
  ⟨4091243,4339382⟩,
  ⟨4091022,4339173⟩,
  ⟨4090801,4338963⟩,
  ⟨4090580,4338754⟩,
  ⟨4090359,4338544⟩,
  ⟨4090138,4338335⟩,
  ⟨4089918,4338126⟩,
  ⟨4089697,4337917⟩,
  ⟨4089477,4337708⟩,
  ⟨4089256,4337499⟩,
  ⟨4089036,4337290⟩,
  ⟨4088816,4337081⟩,
  ⟨4088596,4336872⟩,
  ⟨4088376,4336664⟩,
  ⟨4088156,4336455⟩,
  ⟨4087936,4336247⟩
]

theorem screenA111900Block02080_02112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02080 screenA111900Boundary02112 screenA111900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2080 screenA111900Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02112_02144 : List CellEndpoint := [
  ⟨4087716,4336039⟩,
  ⟨4087497,4335830⟩,
  ⟨4087277,4335622⟩,
  ⟨4087058,4335414⟩,
  ⟨4086839,4335206⟩,
  ⟨4086619,4334998⟩,
  ⟨4086400,4334791⟩,
  ⟨4086181,4334583⟩,
  ⟨4085962,4334375⟩,
  ⟨4085743,4334168⟩,
  ⟨4085525,4333961⟩,
  ⟨4085306,4333753⟩,
  ⟨4085087,4333546⟩,
  ⟨4084869,4333339⟩,
  ⟨4084650,4333132⟩,
  ⟨4084432,4332925⟩,
  ⟨4084214,4332718⟩,
  ⟨4083996,4332511⟩,
  ⟨4083778,4332304⟩,
  ⟨4083560,4332098⟩,
  ⟨4083342,4331891⟩,
  ⟨4083124,4331685⟩,
  ⟨4082907,4331478⟩,
  ⟨4082689,4331272⟩,
  ⟨4082472,4331066⟩,
  ⟨4082254,4330860⟩,
  ⟨4082037,4330654⟩,
  ⟨4081820,4330448⟩,
  ⟨4081603,4330242⟩,
  ⟨4081386,4330036⟩,
  ⟨4081169,4329831⟩,
  ⟨4080952,4329625⟩
]

theorem screenA111900Block02112_02144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02112 screenA111900Boundary02144 screenA111900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2112 screenA111900Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02144_02176 : List CellEndpoint := [
  ⟨4080735,4329420⟩,
  ⟨4080518,4329214⟩,
  ⟨4080302,4329009⟩,
  ⟨4080085,4328804⟩,
  ⟨4079869,4328598⟩,
  ⟨4079653,4328393⟩,
  ⟨4079436,4328188⟩,
  ⟨4079220,4327984⟩,
  ⟨4079004,4327779⟩,
  ⟨4078788,4327574⟩,
  ⟨4078573,4327369⟩,
  ⟨4078357,4327165⟩,
  ⟨4078141,4326960⟩,
  ⟨4077925,4326756⟩,
  ⟨4077710,4326552⟩,
  ⟨4077495,4326348⟩,
  ⟨4077279,4326143⟩,
  ⟨4077064,4325939⟩,
  ⟨4076849,4325736⟩,
  ⟨4076634,4325532⟩,
  ⟨4076419,4325328⟩,
  ⟨4076204,4325124⟩,
  ⟨4075989,4324921⟩,
  ⟨4075775,4324717⟩,
  ⟨4075560,4324514⟩,
  ⟨4075346,4324310⟩,
  ⟨4075131,4324107⟩,
  ⟨4074917,4323904⟩,
  ⟨4074703,4323701⟩,
  ⟨4074488,4323498⟩,
  ⟨4074274,4323295⟩,
  ⟨4074060,4323092⟩
]

theorem screenA111900Block02144_02176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02144 screenA111900Boundary02176 screenA111900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2144 screenA111900Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02176_02208 : List CellEndpoint := [
  ⟨4073846,4322889⟩,
  ⟨4073633,4322687⟩,
  ⟨4073419,4322484⟩,
  ⟨4073205,4322282⟩,
  ⟨4072992,4322079⟩,
  ⟨4072778,4321877⟩,
  ⟨4072565,4321675⟩,
  ⟨4072352,4321473⟩,
  ⟨4072138,4321270⟩,
  ⟨4071925,4321068⟩,
  ⟨4071712,4320867⟩,
  ⟨4071499,4320665⟩,
  ⟨4071287,4320463⟩,
  ⟨4071074,4320261⟩,
  ⟨4070861,4320060⟩,
  ⟨4070649,4319858⟩,
  ⟨4070436,4319657⟩,
  ⟨4070224,4319456⟩,
  ⟨4070011,4319254⟩,
  ⟨4069799,4319053⟩,
  ⟨4069587,4318852⟩,
  ⟨4069375,4318651⟩,
  ⟨4069163,4318450⟩,
  ⟨4068951,4318249⟩,
  ⟨4068739,4318049⟩,
  ⟨4068528,4317848⟩,
  ⟨4068316,4317647⟩,
  ⟨4068104,4317447⟩,
  ⟨4067893,4317247⟩,
  ⟨4067682,4317046⟩,
  ⟨4067470,4316846⟩,
  ⟨4067259,4316646⟩
]

theorem screenA111900Block02176_02208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02176 screenA111900Boundary02208 screenA111900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2176 screenA111900Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02208_02240 : List CellEndpoint := [
  ⟨4067048,4316446⟩,
  ⟨4066837,4316246⟩,
  ⟨4066626,4316046⟩,
  ⟨4066415,4315846⟩,
  ⟨4066204,4315646⟩,
  ⟨4065994,4315447⟩,
  ⟨4065783,4315247⟩,
  ⟨4065573,4315047⟩,
  ⟨4065362,4314848⟩,
  ⟨4065152,4314649⟩,
  ⟨4064942,4314449⟩,
  ⟨4064731,4314250⟩,
  ⟨4064521,4314051⟩,
  ⟨4064311,4313852⟩,
  ⟨4064101,4313653⟩,
  ⟨4063892,4313454⟩,
  ⟨4063682,4313256⟩,
  ⟨4063472,4313057⟩,
  ⟨4063263,4312858⟩,
  ⟨4063053,4312660⟩,
  ⟨4062844,4312461⟩,
  ⟨4062634,4312263⟩,
  ⟨4062425,4312065⟩,
  ⟨4062216,4311866⟩,
  ⟨4062007,4311668⟩,
  ⟨4061798,4311470⟩,
  ⟨4061589,4311272⟩,
  ⟨4061380,4311074⟩,
  ⟨4061171,4310877⟩,
  ⟨4060963,4310679⟩,
  ⟨4060754,4310481⟩,
  ⟨4060546,4310284⟩
]

theorem screenA111900Block02208_02240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02208 screenA111900Boundary02240 screenA111900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2208 screenA111900Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02240_02272 : List CellEndpoint := [
  ⟨4060337,4310086⟩,
  ⟨4060129,4309889⟩,
  ⟨4059921,4309691⟩,
  ⟨4059713,4309494⟩,
  ⟨4059505,4309297⟩,
  ⟨4059297,4309100⟩,
  ⟨4059089,4308903⟩,
  ⟨4058881,4308706⟩,
  ⟨4058673,4308509⟩,
  ⟨4058465,4308312⟩,
  ⟨4058258,4308116⟩,
  ⟨4058050,4307919⟩,
  ⟨4057843,4307723⟩,
  ⟨4057636,4307526⟩,
  ⟨4057428,4307330⟩,
  ⟨4057221,4307133⟩,
  ⟨4057014,4306937⟩,
  ⟨4056807,4306741⟩,
  ⟨4056600,4306545⟩,
  ⟨4056393,4306349⟩,
  ⟨4056187,4306153⟩,
  ⟨4055980,4305957⟩,
  ⟨4055773,4305762⟩,
  ⟨4055567,4305566⟩,
  ⟨4055360,4305370⟩,
  ⟨4055154,4305175⟩,
  ⟨4054948,4304979⟩,
  ⟨4054742,4304784⟩,
  ⟨4054535,4304589⟩,
  ⟨4054329,4304394⟩,
  ⟨4054124,4304198⟩,
  ⟨4053918,4304003⟩
]

theorem screenA111900Block02240_02272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02240 screenA111900Boundary02272 screenA111900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2240 screenA111900Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02272_02304 : List CellEndpoint := [
  ⟨4053712,4303808⟩,
  ⟨4053506,4303614⟩,
  ⟨4053301,4303419⟩,
  ⟨4053095,4303224⟩,
  ⟨4052890,4303029⟩,
  ⟨4052684,4302835⟩,
  ⟨4052479,4302640⟩,
  ⟨4052274,4302446⟩,
  ⟨4052069,4302252⟩,
  ⟨4051864,4302057⟩,
  ⟨4051659,4301863⟩,
  ⟨4051454,4301669⟩,
  ⟨4051249,4301475⟩,
  ⟨4051044,4301281⟩,
  ⟨4050840,4301087⟩,
  ⟨4050635,4300893⟩,
  ⟨4050430,4300700⟩,
  ⟨4050226,4300506⟩,
  ⟨4050022,4300312⟩,
  ⟨4049817,4300119⟩,
  ⟨4049613,4299925⟩,
  ⟨4049409,4299732⟩,
  ⟨4049205,4299539⟩,
  ⟨4049001,4299346⟩,
  ⟨4048797,4299152⟩,
  ⟨4048594,4298959⟩,
  ⟨4048390,4298766⟩,
  ⟨4048186,4298574⟩,
  ⟨4047983,4298381⟩,
  ⟨4047779,4298188⟩,
  ⟨4047576,4297995⟩,
  ⟨4047373,4297803⟩
]

theorem screenA111900Block02272_02304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02272 screenA111900Boundary02304 screenA111900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2272 screenA111900Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02304_02336 : List CellEndpoint := [
  ⟨4047170,4297610⟩,
  ⟨4046966,4297418⟩,
  ⟨4046763,4297226⟩,
  ⟨4046560,4297033⟩,
  ⟨4046357,4296841⟩,
  ⟨4046155,4296649⟩,
  ⟨4045952,4296457⟩,
  ⟨4045749,4296265⟩,
  ⟨4045547,4296073⟩,
  ⟨4045344,4295881⟩,
  ⟨4045142,4295689⟩,
  ⟨4044939,4295498⟩,
  ⟨4044737,4295306⟩,
  ⟨4044535,4295115⟩,
  ⟨4044333,4294923⟩,
  ⟨4044131,4294732⟩,
  ⟨4043929,4294540⟩,
  ⟨4043727,4294349⟩,
  ⟨4043525,4294158⟩,
  ⟨4043323,4293967⟩,
  ⟨4043122,4293776⟩,
  ⟨4042920,4293585⟩,
  ⟨4042719,4293394⟩,
  ⟨4042517,4293203⟩,
  ⟨4042316,4293013⟩,
  ⟨4042115,4292822⟩,
  ⟨4041913,4292631⟩,
  ⟨4041712,4292441⟩,
  ⟨4041511,4292251⟩,
  ⟨4041310,4292060⟩,
  ⟨4041109,4291870⟩,
  ⟨4040909,4291680⟩
]

theorem screenA111900Block02304_02336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02304 screenA111900Boundary02336 screenA111900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2304 screenA111900Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02336_02368 : List CellEndpoint := [
  ⟨4040708,4291490⟩,
  ⟨4040507,4291300⟩,
  ⟨4040307,4291110⟩,
  ⟨4040106,4290920⟩,
  ⟨4039906,4290730⟩,
  ⟨4039705,4290540⟩,
  ⟨4039505,4290350⟩,
  ⟨4039305,4290161⟩,
  ⟨4039105,4289971⟩,
  ⟨4038905,4289782⟩,
  ⟨4038705,4289593⟩,
  ⟨4038505,4289403⟩,
  ⟨4038305,4289214⟩,
  ⟨4038106,4289025⟩,
  ⟨4037906,4288836⟩,
  ⟨4037706,4288647⟩,
  ⟨4037507,4288458⟩,
  ⟨4037307,4288269⟩,
  ⟨4037108,4288080⟩,
  ⟨4036909,4287891⟩,
  ⟨4036710,4287703⟩,
  ⟨4036510,4287514⟩,
  ⟨4036311,4287326⟩,
  ⟨4036112,4287137⟩,
  ⟨4035914,4286949⟩,
  ⟨4035715,4286761⟩,
  ⟨4035516,4286572⟩,
  ⟨4035317,4286384⟩,
  ⟨4035119,4286196⟩,
  ⟨4034920,4286008⟩,
  ⟨4034722,4285820⟩,
  ⟨4034523,4285632⟩
]

theorem screenA111900Block02336_02368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02336 screenA111900Boundary02368 screenA111900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2336 screenA111900Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02368_02400 : List CellEndpoint := [
  ⟨4034325,4285444⟩,
  ⟨4034127,4285257⟩,
  ⟨4033929,4285069⟩,
  ⟨4033731,4284882⟩,
  ⟨4033533,4284694⟩,
  ⟨4033335,4284507⟩,
  ⟨4033137,4284319⟩,
  ⟨4032939,4284132⟩,
  ⟨4032741,4283945⟩,
  ⟨4032544,4283758⟩,
  ⟨4032346,4283571⟩,
  ⟨4032149,4283384⟩,
  ⟨4031951,4283197⟩,
  ⟨4031754,4283010⟩,
  ⟨4031557,4282823⟩,
  ⟨4031360,4282636⟩,
  ⟨4031163,4282450⟩,
  ⟨4030966,4282263⟩,
  ⟨4030769,4282076⟩,
  ⟨4030572,4281890⟩,
  ⟨4030375,4281704⟩,
  ⟨4030178,4281517⟩,
  ⟨4029981,4281331⟩,
  ⟨4029785,4281145⟩,
  ⟨4029588,4280959⟩,
  ⟨4029392,4280773⟩,
  ⟨4029196,4280587⟩,
  ⟨4028999,4280401⟩,
  ⟨4028803,4280215⟩,
  ⟨4028607,4280030⟩,
  ⟨4028411,4279844⟩,
  ⟨4028215,4279658⟩
]

theorem screenA111900Block02368_02400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02368 screenA111900Boundary02400 screenA111900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2368 screenA111900Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02400_02432 : List CellEndpoint := [
  ⟨4028019,4279473⟩,
  ⟨4027823,4279287⟩,
  ⟨4027627,4279102⟩,
  ⟨4027432,4278917⟩,
  ⟨4027236,4278731⟩,
  ⟨4027040,4278546⟩,
  ⟨4026845,4278361⟩,
  ⟨4026649,4278176⟩,
  ⟨4026454,4277991⟩,
  ⟨4026259,4277806⟩,
  ⟨4026064,4277621⟩,
  ⟨4025869,4277437⟩,
  ⟨4025673,4277252⟩,
  ⟨4025479,4277067⟩,
  ⟨4025284,4276883⟩,
  ⟨4025089,4276698⟩,
  ⟨4024894,4276514⟩,
  ⟨4024699,4276330⟩,
  ⟨4024505,4276145⟩,
  ⟨4024310,4275961⟩,
  ⟨4024116,4275777⟩,
  ⟨4023921,4275593⟩,
  ⟨4023727,4275409⟩,
  ⟨4023533,4275225⟩,
  ⟨4023338,4275041⟩,
  ⟨4023144,4274857⟩,
  ⟨4022950,4274674⟩,
  ⟨4022756,4274490⟩,
  ⟨4022562,4274306⟩,
  ⟨4022369,4274123⟩,
  ⟨4022175,4273939⟩,
  ⟨4021981,4273756⟩
]

theorem screenA111900Block02400_02432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02400 screenA111900Boundary02432 screenA111900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2400 screenA111900Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02432_02464 : List CellEndpoint := [
  ⟨4021788,4273573⟩,
  ⟨4021594,4273389⟩,
  ⟨4021400,4273206⟩,
  ⟨4021207,4273023⟩,
  ⟨4021014,4272840⟩,
  ⟨4020820,4272657⟩,
  ⟨4020627,4272474⟩,
  ⟨4020434,4272291⟩,
  ⟨4020241,4272109⟩,
  ⟨4020048,4271926⟩,
  ⟨4019855,4271743⟩,
  ⟨4019662,4271561⟩,
  ⟨4019470,4271378⟩,
  ⟨4019277,4271196⟩,
  ⟨4019084,4271014⟩,
  ⟨4018892,4270831⟩,
  ⟨4018699,4270649⟩,
  ⟨4018507,4270467⟩,
  ⟨4018314,4270285⟩,
  ⟨4018122,4270103⟩,
  ⟨4017930,4269921⟩,
  ⟨4017738,4269739⟩,
  ⟨4017546,4269557⟩,
  ⟨4017354,4269375⟩,
  ⟨4017162,4269194⟩,
  ⟨4016970,4269012⟩,
  ⟨4016778,4268830⟩,
  ⟨4016586,4268649⟩,
  ⟨4016395,4268468⟩,
  ⟨4016203,4268286⟩,
  ⟨4016012,4268105⟩,
  ⟨4015820,4267924⟩
]

theorem screenA111900Block02432_02464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02432 screenA111900Boundary02464 screenA111900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2432 screenA111900Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02464_02496 : List CellEndpoint := [
  ⟨4015629,4267743⟩,
  ⟨4015438,4267561⟩,
  ⟨4015246,4267380⟩,
  ⟨4015055,4267199⟩,
  ⟨4014864,4267019⟩,
  ⟨4014673,4266838⟩,
  ⟨4014482,4266657⟩,
  ⟨4014291,4266476⟩,
  ⟨4014100,4266296⟩,
  ⟨4013910,4266115⟩,
  ⟨4013719,4265935⟩,
  ⟨4013528,4265754⟩,
  ⟨4013338,4265574⟩,
  ⟨4013147,4265394⟩,
  ⟨4012957,4265213⟩,
  ⟨4012767,4265033⟩,
  ⟨4012576,4264853⟩,
  ⟨4012386,4264673⟩,
  ⟨4012196,4264493⟩,
  ⟨4012006,4264313⟩,
  ⟨4011816,4264133⟩,
  ⟨4011626,4263954⟩,
  ⟨4011436,4263774⟩,
  ⟨4011246,4263594⟩,
  ⟨4011057,4263415⟩,
  ⟨4010867,4263235⟩,
  ⟨4010678,4263056⟩,
  ⟨4010488,4262876⟩,
  ⟨4010299,4262697⟩,
  ⟨4010109,4262518⟩,
  ⟨4009920,4262339⟩,
  ⟨4009731,4262159⟩
]

theorem screenA111900Block02464_02496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02464 screenA111900Boundary02496 screenA111900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2464 screenA111900Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02496_02528 : List CellEndpoint := [
  ⟨4009541,4261980⟩,
  ⟨4009352,4261801⟩,
  ⟨4009163,4261623⟩,
  ⟨4008974,4261444⟩,
  ⟨4008785,4261265⟩,
  ⟨4008597,4261086⟩,
  ⟨4008408,4260907⟩,
  ⟨4008219,4260729⟩,
  ⟨4008030,4260550⟩,
  ⟨4007842,4260372⟩,
  ⟨4007653,4260193⟩,
  ⟨4007465,4260015⟩,
  ⟨4007277,4259837⟩,
  ⟨4007088,4259659⟩,
  ⟨4006900,4259480⟩,
  ⟨4006712,4259302⟩,
  ⟨4006524,4259124⟩,
  ⟨4006336,4258946⟩,
  ⟨4006148,4258769⟩,
  ⟨4005960,4258591⟩,
  ⟨4005772,4258413⟩,
  ⟨4005584,4258235⟩,
  ⟨4005397,4258058⟩,
  ⟨4005209,4257880⟩,
  ⟨4005021,4257703⟩,
  ⟨4004834,4257525⟩,
  ⟨4004646,4257348⟩,
  ⟨4004459,4257170⟩,
  ⟨4004272,4256993⟩,
  ⟨4004085,4256816⟩,
  ⟨4003897,4256639⟩,
  ⟨4003710,4256462⟩
]

theorem screenA111900Block02496_02528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02496 screenA111900Boundary02528 screenA111900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2496 screenA111900Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02528_02560 : List CellEndpoint := [
  ⟨4003523,4256285⟩,
  ⟨4003336,4256108⟩,
  ⟨4003149,4255931⟩,
  ⟨4002963,4255754⟩,
  ⟨4002776,4255577⟩,
  ⟨4002589,4255401⟩,
  ⟨4002402,4255224⟩,
  ⟨4002216,4255047⟩,
  ⟨4002029,4254871⟩,
  ⟨4001843,4254695⟩,
  ⟨4001656,4254518⟩,
  ⟨4001470,4254342⟩,
  ⟨4001284,4254166⟩,
  ⟨4001098,4253989⟩,
  ⟨4000912,4253813⟩,
  ⟨4000726,4253637⟩,
  ⟨4000540,4253461⟩,
  ⟨4000354,4253285⟩,
  ⟨4000168,4253109⟩,
  ⟨3999982,4252934⟩,
  ⟨3999796,4252758⟩,
  ⟨3999611,4252582⟩,
  ⟨3999425,4252407⟩,
  ⟨3999240,4252231⟩,
  ⟨3999054,4252056⟩,
  ⟨3998869,4251880⟩,
  ⟨3998683,4251705⟩,
  ⟨3998498,4251529⟩,
  ⟨3998313,4251354⟩,
  ⟨3998128,4251179⟩,
  ⟨3997943,4251004⟩,
  ⟨3997758,4250829⟩
]

theorem screenA111900Block02528_02560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02528 screenA111900Boundary02560 screenA111900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2528 screenA111900Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02048_02112 : List CellEndpoint := screenA111900Rows02048_02080++screenA111900Rows02080_02112
theorem screenA111900Block02048_02112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02048 screenA111900Boundary02112 screenA111900Rows02048_02112 :=
  screenA111900Block02048_02080.append screenA111900Block02080_02112

def screenA111900Rows02112_02176 : List CellEndpoint := screenA111900Rows02112_02144++screenA111900Rows02144_02176
theorem screenA111900Block02112_02176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02112 screenA111900Boundary02176 screenA111900Rows02112_02176 :=
  screenA111900Block02112_02144.append screenA111900Block02144_02176

def screenA111900Rows02048_02176 : List CellEndpoint := screenA111900Rows02048_02112++screenA111900Rows02112_02176
theorem screenA111900Block02048_02176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02048 screenA111900Boundary02176 screenA111900Rows02048_02176 :=
  screenA111900Block02048_02112.append screenA111900Block02112_02176

def screenA111900Rows02176_02240 : List CellEndpoint := screenA111900Rows02176_02208++screenA111900Rows02208_02240
theorem screenA111900Block02176_02240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02176 screenA111900Boundary02240 screenA111900Rows02176_02240 :=
  screenA111900Block02176_02208.append screenA111900Block02208_02240

def screenA111900Rows02240_02304 : List CellEndpoint := screenA111900Rows02240_02272++screenA111900Rows02272_02304
theorem screenA111900Block02240_02304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02240 screenA111900Boundary02304 screenA111900Rows02240_02304 :=
  screenA111900Block02240_02272.append screenA111900Block02272_02304

def screenA111900Rows02176_02304 : List CellEndpoint := screenA111900Rows02176_02240++screenA111900Rows02240_02304
theorem screenA111900Block02176_02304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02176 screenA111900Boundary02304 screenA111900Rows02176_02304 :=
  screenA111900Block02176_02240.append screenA111900Block02240_02304

def screenA111900Rows02048_02304 : List CellEndpoint := screenA111900Rows02048_02176++screenA111900Rows02176_02304
theorem screenA111900Block02048_02304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02048 screenA111900Boundary02304 screenA111900Rows02048_02304 :=
  screenA111900Block02048_02176.append screenA111900Block02176_02304

def screenA111900Rows02304_02368 : List CellEndpoint := screenA111900Rows02304_02336++screenA111900Rows02336_02368
theorem screenA111900Block02304_02368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02304 screenA111900Boundary02368 screenA111900Rows02304_02368 :=
  screenA111900Block02304_02336.append screenA111900Block02336_02368

def screenA111900Rows02368_02432 : List CellEndpoint := screenA111900Rows02368_02400++screenA111900Rows02400_02432
theorem screenA111900Block02368_02432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02368 screenA111900Boundary02432 screenA111900Rows02368_02432 :=
  screenA111900Block02368_02400.append screenA111900Block02400_02432

def screenA111900Rows02304_02432 : List CellEndpoint := screenA111900Rows02304_02368++screenA111900Rows02368_02432
theorem screenA111900Block02304_02432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02304 screenA111900Boundary02432 screenA111900Rows02304_02432 :=
  screenA111900Block02304_02368.append screenA111900Block02368_02432

def screenA111900Rows02432_02496 : List CellEndpoint := screenA111900Rows02432_02464++screenA111900Rows02464_02496
theorem screenA111900Block02432_02496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02432 screenA111900Boundary02496 screenA111900Rows02432_02496 :=
  screenA111900Block02432_02464.append screenA111900Block02464_02496

def screenA111900Rows02496_02560 : List CellEndpoint := screenA111900Rows02496_02528++screenA111900Rows02528_02560
theorem screenA111900Block02496_02560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02496 screenA111900Boundary02560 screenA111900Rows02496_02560 :=
  screenA111900Block02496_02528.append screenA111900Block02528_02560

def screenA111900Rows02432_02560 : List CellEndpoint := screenA111900Rows02432_02496++screenA111900Rows02496_02560
theorem screenA111900Block02432_02560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02432 screenA111900Boundary02560 screenA111900Rows02432_02560 :=
  screenA111900Block02432_02496.append screenA111900Block02496_02560

def screenA111900Rows02304_02560 : List CellEndpoint := screenA111900Rows02304_02432++screenA111900Rows02432_02560
theorem screenA111900Block02304_02560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02304 screenA111900Boundary02560 screenA111900Rows02304_02560 :=
  screenA111900Block02304_02432.append screenA111900Block02432_02560

def screenA111900Rows02048_02560 : List CellEndpoint := screenA111900Rows02048_02304++screenA111900Rows02304_02560
theorem screenA111900Block02048_02560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02048 screenA111900Boundary02560 screenA111900Rows02048_02560 :=
  screenA111900Block02048_02304.append screenA111900Block02304_02560

end V8.RealModel.ScreenGrid
