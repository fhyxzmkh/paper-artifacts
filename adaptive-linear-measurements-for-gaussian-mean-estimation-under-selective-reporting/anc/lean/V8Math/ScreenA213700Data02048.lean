import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows02048_02080 : List CellEndpoint := [
  ⟨4258214,4497923⟩,
  ⟨4257996,4497715⟩,
  ⟨4257778,4497508⟩,
  ⟨4257560,4497300⟩,
  ⟨4257342,4497093⟩,
  ⟨4257124,4496886⟩,
  ⟨4256907,4496679⟩,
  ⟨4256689,4496472⟩,
  ⟨4256471,4496265⟩,
  ⟨4256254,4496058⟩,
  ⟨4256037,4495851⟩,
  ⟨4255819,4495644⟩,
  ⟨4255602,4495438⟩,
  ⟨4255385,4495231⟩,
  ⟨4255168,4495025⟩,
  ⟨4254951,4494818⟩,
  ⟨4254735,4494612⟩,
  ⟨4254518,4494406⟩,
  ⟨4254301,4494200⟩,
  ⟨4254085,4493994⟩,
  ⟨4253868,4493788⟩,
  ⟨4253652,4493582⟩,
  ⟨4253436,4493376⟩,
  ⟨4253220,4493171⟩,
  ⟨4253004,4492965⟩,
  ⟨4252788,4492760⟩,
  ⟨4252572,4492555⟩,
  ⟨4252356,4492349⟩,
  ⟨4252141,4492144⟩,
  ⟨4251925,4491939⟩,
  ⟨4251710,4491734⟩,
  ⟨4251494,4491529⟩
]

theorem screenA213700Block02048_02080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary02080 screenA213700Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2048 screenA213700Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02080_02112 : List CellEndpoint := [
  ⟨4251279,4491324⟩,
  ⟨4251064,4491120⟩,
  ⟨4250849,4490915⟩,
  ⟨4250634,4490711⟩,
  ⟨4250419,4490506⟩,
  ⟨4250204,4490302⟩,
  ⟨4249990,4490097⟩,
  ⟨4249775,4489893⟩,
  ⟨4249560,4489689⟩,
  ⟨4249346,4489485⟩,
  ⟨4249132,4489281⟩,
  ⟨4248917,4489077⟩,
  ⟨4248703,4488874⟩,
  ⟨4248489,4488670⟩,
  ⟨4248275,4488467⟩,
  ⟨4248061,4488263⟩,
  ⟨4247848,4488060⟩,
  ⟨4247634,4487856⟩,
  ⟨4247420,4487653⟩,
  ⟨4247207,4487450⟩,
  ⟨4246993,4487247⟩,
  ⟨4246780,4487044⟩,
  ⟨4246567,4486841⟩,
  ⟨4246354,4486639⟩,
  ⟨4246141,4486436⟩,
  ⟨4245928,4486233⟩,
  ⟨4245715,4486031⟩,
  ⟨4245502,4485828⟩,
  ⟨4245290,4485626⟩,
  ⟨4245077,4485424⟩,
  ⟨4244864,4485222⟩,
  ⟨4244652,4485020⟩
]

theorem screenA213700Block02080_02112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02080 screenA213700Boundary02112 screenA213700Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2080 screenA213700Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02112_02144 : List CellEndpoint := [
  ⟨4244440,4484818⟩,
  ⟨4244227,4484616⟩,
  ⟨4244015,4484414⟩,
  ⟨4243803,4484212⟩,
  ⟨4243591,4484011⟩,
  ⟨4243380,4483809⟩,
  ⟨4243168,4483608⟩,
  ⟨4242956,4483406⟩,
  ⟨4242744,4483205⟩,
  ⟨4242533,4483004⟩,
  ⟨4242322,4482803⟩,
  ⟨4242110,4482602⟩,
  ⟨4241899,4482401⟩,
  ⟨4241688,4482200⟩,
  ⟨4241477,4481999⟩,
  ⟨4241266,4481799⟩,
  ⟨4241055,4481598⟩,
  ⟨4240844,4481398⟩,
  ⟨4240634,4481197⟩,
  ⟨4240423,4480997⟩,
  ⟨4240212,4480797⟩,
  ⟨4240002,4480596⟩,
  ⟨4239792,4480396⟩,
  ⟨4239581,4480196⟩,
  ⟨4239371,4479996⟩,
  ⟨4239161,4479797⟩,
  ⟨4238951,4479597⟩,
  ⟨4238741,4479397⟩,
  ⟨4238532,4479198⟩,
  ⟨4238322,4478998⟩,
  ⟨4238112,4478799⟩,
  ⟨4237903,4478600⟩
]

theorem screenA213700Block02112_02144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02112 screenA213700Boundary02144 screenA213700Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2112 screenA213700Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02144_02176 : List CellEndpoint := [
  ⟨4237693,4478400⟩,
  ⟨4237484,4478201⟩,
  ⟨4237275,4478002⟩,
  ⟨4237065,4477803⟩,
  ⟨4236856,4477604⟩,
  ⟨4236647,4477406⟩,
  ⟨4236438,4477207⟩,
  ⟨4236230,4477008⟩,
  ⟨4236021,4476810⟩,
  ⟨4235812,4476611⟩,
  ⟨4235604,4476413⟩,
  ⟨4235395,4476215⟩,
  ⟨4235187,4476016⟩,
  ⟨4234978,4475818⟩,
  ⟨4234770,4475620⟩,
  ⟨4234562,4475422⟩,
  ⟨4234354,4475224⟩,
  ⟨4234146,4475027⟩,
  ⟨4233938,4474829⟩,
  ⟨4233730,4474631⟩,
  ⟨4233523,4474434⟩,
  ⟨4233315,4474236⟩,
  ⟨4233108,4474039⟩,
  ⟨4232900,4473842⟩,
  ⟨4232693,4473644⟩,
  ⟨4232486,4473447⟩,
  ⟨4232278,4473250⟩,
  ⟨4232071,4473053⟩,
  ⟨4231864,4472856⟩,
  ⟨4231657,4472660⟩,
  ⟨4231451,4472463⟩,
  ⟨4231244,4472266⟩
]

theorem screenA213700Block02144_02176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02144 screenA213700Boundary02176 screenA213700Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2144 screenA213700Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02176_02208 : List CellEndpoint := [
  ⟨4231037,4472070⟩,
  ⟨4230831,4471873⟩,
  ⟨4230624,4471677⟩,
  ⟨4230418,4471481⟩,
  ⟨4230211,4471284⟩,
  ⟨4230005,4471088⟩,
  ⟨4229799,4470892⟩,
  ⟨4229593,4470696⟩,
  ⟨4229387,4470500⟩,
  ⟨4229181,4470305⟩,
  ⟨4228975,4470109⟩,
  ⟨4228770,4469913⟩,
  ⟨4228564,4469718⟩,
  ⟨4228358,4469522⟩,
  ⟨4228153,4469327⟩,
  ⟨4227947,4469132⟩,
  ⟨4227742,4468936⟩,
  ⟨4227537,4468741⟩,
  ⟨4227332,4468546⟩,
  ⟨4227127,4468351⟩,
  ⟨4226922,4468156⟩,
  ⟨4226717,4467961⟩,
  ⟨4226512,4467767⟩,
  ⟨4226307,4467572⟩,
  ⟨4226103,4467377⟩,
  ⟨4225898,4467183⟩,
  ⟨4225694,4466988⟩,
  ⟨4225489,4466794⟩,
  ⟨4225285,4466600⟩,
  ⟨4225081,4466406⟩,
  ⟨4224877,4466212⟩,
  ⟨4224673,4466018⟩
]

theorem screenA213700Block02176_02208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02176 screenA213700Boundary02208 screenA213700Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2176 screenA213700Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02208_02240 : List CellEndpoint := [
  ⟨4224469,4465824⟩,
  ⟨4224265,4465630⟩,
  ⟨4224061,4465436⟩,
  ⟨4223857,4465242⟩,
  ⟨4223654,4465049⟩,
  ⟨4223450,4464855⟩,
  ⟨4223247,4464662⟩,
  ⟨4223043,4464468⟩,
  ⟨4222840,4464275⟩,
  ⟨4222637,4464082⟩,
  ⟨4222434,4463889⟩,
  ⟨4222231,4463696⟩,
  ⟨4222028,4463503⟩,
  ⟨4221825,4463310⟩,
  ⟨4221622,4463117⟩,
  ⟨4221419,4462924⟩,
  ⟨4221217,4462731⟩,
  ⟨4221014,4462539⟩,
  ⟨4220812,4462346⟩,
  ⟨4220609,4462154⟩,
  ⟨4220407,4461962⟩,
  ⟨4220205,4461769⟩,
  ⟨4220003,4461577⟩,
  ⟨4219801,4461385⟩,
  ⟨4219599,4461193⟩,
  ⟨4219397,4461001⟩,
  ⟨4219195,4460809⟩,
  ⟨4218993,4460617⟩,
  ⟨4218792,4460426⟩,
  ⟨4218590,4460234⟩,
  ⟨4218389,4460042⟩,
  ⟨4218187,4459851⟩
]

theorem screenA213700Block02208_02240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02208 screenA213700Boundary02240 screenA213700Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2208 screenA213700Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02240_02272 : List CellEndpoint := [
  ⟨4217986,4459659⟩,
  ⟨4217785,4459468⟩,
  ⟨4217583,4459277⟩,
  ⟨4217382,4459086⟩,
  ⟨4217181,4458895⟩,
  ⟨4216980,4458704⟩,
  ⟨4216780,4458513⟩,
  ⟨4216579,4458322⟩,
  ⟨4216378,4458131⟩,
  ⟨4216178,4457940⟩,
  ⟨4215977,4457750⟩,
  ⟨4215777,4457559⟩,
  ⟨4215576,4457369⟩,
  ⟨4215376,4457178⟩,
  ⟨4215176,4456988⟩,
  ⟨4214976,4456798⟩,
  ⟨4214776,4456607⟩,
  ⟨4214576,4456417⟩,
  ⟨4214376,4456227⟩,
  ⟨4214176,4456037⟩,
  ⟨4213976,4455848⟩,
  ⟨4213777,4455658⟩,
  ⟨4213577,4455468⟩,
  ⟨4213378,4455278⟩,
  ⟨4213178,4455089⟩,
  ⟨4212979,4454899⟩,
  ⟨4212780,4454710⟩,
  ⟨4212580,4454521⟩,
  ⟨4212381,4454331⟩,
  ⟨4212182,4454142⟩,
  ⟨4211983,4453953⟩,
  ⟨4211785,4453764⟩
]

theorem screenA213700Block02240_02272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02240 screenA213700Boundary02272 screenA213700Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2240 screenA213700Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02272_02304 : List CellEndpoint := [
  ⟨4211586,4453575⟩,
  ⟨4211387,4453386⟩,
  ⟨4211189,4453197⟩,
  ⟨4210990,4453009⟩,
  ⟨4210792,4452820⟩,
  ⟨4210593,4452631⟩,
  ⟨4210395,4452443⟩,
  ⟨4210197,4452255⟩,
  ⟨4209999,4452066⟩,
  ⟨4209801,4451878⟩,
  ⟨4209603,4451690⟩,
  ⟨4209405,4451502⟩,
  ⟨4209207,4451314⟩,
  ⟨4209009,4451126⟩,
  ⟨4208811,4450938⟩,
  ⟨4208614,4450750⟩,
  ⟨4208416,4450562⟩,
  ⟨4208219,4450374⟩,
  ⟨4208022,4450187⟩,
  ⟨4207824,4449999⟩,
  ⟨4207627,4449812⟩,
  ⟨4207430,4449625⟩,
  ⟨4207233,4449437⟩,
  ⟨4207036,4449250⟩,
  ⟨4206839,4449063⟩,
  ⟨4206642,4448876⟩,
  ⟨4206446,4448689⟩,
  ⟨4206249,4448502⟩,
  ⟨4206052,4448315⟩,
  ⟨4205856,4448128⟩,
  ⟨4205659,4447942⟩,
  ⟨4205463,4447755⟩
]

theorem screenA213700Block02272_02304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02272 screenA213700Boundary02304 screenA213700Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2272 screenA213700Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02304_02336 : List CellEndpoint := [
  ⟨4205267,4447568⟩,
  ⟨4205071,4447382⟩,
  ⟨4204874,4447195⟩,
  ⟨4204678,4447009⟩,
  ⟨4204482,4446823⟩,
  ⟨4204287,4446637⟩,
  ⟨4204091,4446451⟩,
  ⟨4203895,4446264⟩,
  ⟨4203699,4446079⟩,
  ⟨4203504,4445893⟩,
  ⟨4203308,4445707⟩,
  ⟨4203113,4445521⟩,
  ⟨4202917,4445335⟩,
  ⟨4202722,4445150⟩,
  ⟨4202527,4444964⟩,
  ⟨4202332,4444779⟩,
  ⟨4202137,4444593⟩,
  ⟨4201942,4444408⟩,
  ⟨4201747,4444223⟩,
  ⟨4201552,4444038⟩,
  ⟨4201357,4443853⟩,
  ⟨4201163,4443668⟩,
  ⟨4200968,4443483⟩,
  ⟨4200774,4443298⟩,
  ⟨4200579,4443113⟩,
  ⟨4200385,4442928⟩,
  ⟨4200190,4442744⟩,
  ⟨4199996,4442559⟩,
  ⟨4199802,4442374⟩,
  ⟨4199608,4442190⟩,
  ⟨4199414,4442006⟩,
  ⟨4199220,4441821⟩
]

theorem screenA213700Block02304_02336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02304 screenA213700Boundary02336 screenA213700Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2304 screenA213700Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02336_02368 : List CellEndpoint := [
  ⟨4199026,4441637⟩,
  ⟨4198832,4441453⟩,
  ⟨4198639,4441269⟩,
  ⟨4198445,4441085⟩,
  ⟨4198252,4440901⟩,
  ⟨4198058,4440717⟩,
  ⟨4197865,4440533⟩,
  ⟨4197671,4440350⟩,
  ⟨4197478,4440166⟩,
  ⟨4197285,4439982⟩,
  ⟨4197092,4439799⟩,
  ⟨4196899,4439615⟩,
  ⟨4196706,4439432⟩,
  ⟨4196513,4439249⟩,
  ⟨4196320,4439065⟩,
  ⟨4196127,4438882⟩,
  ⟨4195935,4438699⟩,
  ⟨4195742,4438516⟩,
  ⟨4195550,4438333⟩,
  ⟨4195357,4438150⟩,
  ⟨4195165,4437968⟩,
  ⟨4194973,4437785⟩,
  ⟨4194780,4437602⟩,
  ⟨4194588,4437420⟩,
  ⟨4194396,4437237⟩,
  ⟨4194204,4437055⟩,
  ⟨4194012,4436872⟩,
  ⟨4193820,4436690⟩,
  ⟨4193629,4436508⟩,
  ⟨4193437,4436326⟩,
  ⟨4193245,4436143⟩,
  ⟨4193054,4435961⟩
]

theorem screenA213700Block02336_02368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02336 screenA213700Boundary02368 screenA213700Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2336 screenA213700Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02368_02400 : List CellEndpoint := [
  ⟨4192862,4435779⟩,
  ⟨4192671,4435598⟩,
  ⟨4192480,4435416⟩,
  ⟨4192288,4435234⟩,
  ⟨4192097,4435052⟩,
  ⟨4191906,4434871⟩,
  ⟨4191715,4434689⟩,
  ⟨4191524,4434508⟩,
  ⟨4191333,4434326⟩,
  ⟨4191142,4434145⟩,
  ⟨4190951,4433964⟩,
  ⟨4190761,4433783⟩,
  ⟨4190570,4433601⟩,
  ⟨4190380,4433420⟩,
  ⟨4190189,4433239⟩,
  ⟨4189999,4433058⟩,
  ⟨4189808,4432878⟩,
  ⟨4189618,4432697⟩,
  ⟨4189428,4432516⟩,
  ⟨4189238,4432336⟩,
  ⟨4189048,4432155⟩,
  ⟨4188858,4431974⟩,
  ⟨4188668,4431794⟩,
  ⟨4188478,4431614⟩,
  ⟨4188288,4431433⟩,
  ⟨4188099,4431253⟩,
  ⟨4187909,4431073⟩,
  ⟨4187720,4430893⟩,
  ⟨4187530,4430713⟩,
  ⟨4187341,4430533⟩,
  ⟨4187151,4430353⟩,
  ⟨4186962,4430173⟩
]

theorem screenA213700Block02368_02400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02368 screenA213700Boundary02400 screenA213700Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2368 screenA213700Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02400_02432 : List CellEndpoint := [
  ⟨4186773,4429993⟩,
  ⟨4186584,4429814⟩,
  ⟨4186395,4429634⟩,
  ⟨4186206,4429455⟩,
  ⟨4186017,4429275⟩,
  ⟨4185828,4429096⟩,
  ⟨4185639,4428916⟩,
  ⟨4185451,4428737⟩,
  ⟨4185262,4428558⟩,
  ⟨4185074,4428379⟩,
  ⟨4184885,4428200⟩,
  ⟨4184697,4428021⟩,
  ⟨4184508,4427842⟩,
  ⟨4184320,4427663⟩,
  ⟨4184132,4427484⟩,
  ⟨4183944,4427305⟩,
  ⟨4183756,4427127⟩,
  ⟨4183568,4426948⟩,
  ⟨4183380,4426770⟩,
  ⟨4183192,4426591⟩,
  ⟨4183004,4426413⟩,
  ⟨4182817,4426234⟩,
  ⟨4182629,4426056⟩,
  ⟨4182441,4425878⟩,
  ⟨4182254,4425700⟩,
  ⟨4182066,4425522⟩,
  ⟨4181879,4425344⟩,
  ⟨4181692,4425166⟩,
  ⟨4181505,4424988⟩,
  ⟨4181317,4424810⟩,
  ⟨4181130,4424633⟩,
  ⟨4180943,4424455⟩
]

theorem screenA213700Block02400_02432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02400 screenA213700Boundary02432 screenA213700Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2400 screenA213700Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02432_02464 : List CellEndpoint := [
  ⟨4180756,4424277⟩,
  ⟨4180570,4424100⟩,
  ⟨4180383,4423922⟩,
  ⟨4180196,4423745⟩,
  ⟨4180009,4423568⟩,
  ⟨4179823,4423390⟩,
  ⟨4179636,4423213⟩,
  ⟨4179450,4423036⟩,
  ⟨4179263,4422859⟩,
  ⟨4179077,4422682⟩,
  ⟨4178891,4422505⟩,
  ⟨4178705,4422328⟩,
  ⟨4178519,4422151⟩,
  ⟨4178333,4421975⟩,
  ⟨4178147,4421798⟩,
  ⟨4177961,4421621⟩,
  ⟨4177775,4421445⟩,
  ⟨4177589,4421268⟩,
  ⟨4177403,4421092⟩,
  ⟨4177218,4420916⟩,
  ⟨4177032,4420739⟩,
  ⟨4176847,4420563⟩,
  ⟨4176661,4420387⟩,
  ⟨4176476,4420211⟩,
  ⟨4176291,4420035⟩,
  ⟨4176105,4419859⟩,
  ⟨4175920,4419683⟩,
  ⟨4175735,4419507⟩,
  ⟨4175550,4419332⟩,
  ⟨4175365,4419156⟩,
  ⟨4175180,4418980⟩,
  ⟨4174995,4418805⟩
]

theorem screenA213700Block02432_02464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02432 screenA213700Boundary02464 screenA213700Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2432 screenA213700Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02464_02496 : List CellEndpoint := [
  ⟨4174811,4418629⟩,
  ⟨4174626,4418454⟩,
  ⟨4174441,4418278⟩,
  ⟨4174257,4418103⟩,
  ⟨4174072,4417928⟩,
  ⟨4173888,4417753⟩,
  ⟨4173704,4417578⟩,
  ⟨4173519,4417403⟩,
  ⟨4173335,4417228⟩,
  ⟨4173151,4417053⟩,
  ⟨4172967,4416878⟩,
  ⟨4172783,4416703⟩,
  ⟨4172599,4416528⟩,
  ⟨4172415,4416354⟩,
  ⟨4172231,4416179⟩,
  ⟨4172048,4416005⟩,
  ⟨4171864,4415830⟩,
  ⟨4171680,4415656⟩,
  ⟨4171497,4415481⟩,
  ⟨4171313,4415307⟩,
  ⟨4171130,4415133⟩,
  ⟨4170947,4414959⟩,
  ⟨4170763,4414785⟩,
  ⟨4170580,4414611⟩,
  ⟨4170397,4414437⟩,
  ⟨4170214,4414263⟩,
  ⟨4170031,4414089⟩,
  ⟨4169848,4413915⟩,
  ⟨4169665,4413742⟩,
  ⟨4169482,4413568⟩,
  ⟨4169299,4413395⟩,
  ⟨4169117,4413221⟩
]

theorem screenA213700Block02464_02496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02464 screenA213700Boundary02496 screenA213700Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2464 screenA213700Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02496_02528 : List CellEndpoint := [
  ⟨4168934,4413048⟩,
  ⟨4168752,4412874⟩,
  ⟨4168569,4412701⟩,
  ⟨4168387,4412528⟩,
  ⟨4168204,4412354⟩,
  ⟨4168022,4412181⟩,
  ⟨4167840,4412008⟩,
  ⟨4167658,4411835⟩,
  ⟨4167476,4411662⟩,
  ⟨4167294,4411489⟩,
  ⟨4167112,4411317⟩,
  ⟨4166930,4411144⟩,
  ⟨4166748,4410971⟩,
  ⟨4166566,4410799⟩,
  ⟨4166384,4410626⟩,
  ⟨4166203,4410454⟩,
  ⟨4166021,4410281⟩,
  ⟨4165840,4410109⟩,
  ⟨4165658,4409936⟩,
  ⟨4165477,4409764⟩,
  ⟨4165296,4409592⟩,
  ⟨4165114,4409420⟩,
  ⟨4164933,4409248⟩,
  ⟨4164752,4409076⟩,
  ⟨4164571,4408904⟩,
  ⟨4164390,4408732⟩,
  ⟨4164209,4408560⟩,
  ⟨4164028,4408388⟩,
  ⟨4163848,4408217⟩,
  ⟨4163667,4408045⟩,
  ⟨4163486,4407874⟩,
  ⟨4163306,4407702⟩
]

theorem screenA213700Block02496_02528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02496 screenA213700Boundary02528 screenA213700Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2496 screenA213700Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02528_02560 : List CellEndpoint := [
  ⟨4163125,4407531⟩,
  ⟨4162945,4407359⟩,
  ⟨4162764,4407188⟩,
  ⟨4162584,4407017⟩,
  ⟨4162404,4406845⟩,
  ⟨4162223,4406674⟩,
  ⟨4162043,4406503⟩,
  ⟨4161863,4406332⟩,
  ⟨4161683,4406161⟩,
  ⟨4161503,4405990⟩,
  ⟨4161323,4405820⟩,
  ⟨4161143,4405649⟩,
  ⟨4160964,4405478⟩,
  ⟨4160784,4405307⟩,
  ⟨4160604,4405137⟩,
  ⟨4160425,4404966⟩,
  ⟨4160245,4404796⟩,
  ⟨4160066,4404626⟩,
  ⟨4159886,4404455⟩,
  ⟨4159707,4404285⟩,
  ⟨4159528,4404115⟩,
  ⟨4159349,4403945⟩,
  ⟨4159170,4403774⟩,
  ⟨4158990,4403604⟩,
  ⟨4158811,4403434⟩,
  ⟨4158633,4403265⟩,
  ⟨4158454,4403095⟩,
  ⟨4158275,4402925⟩,
  ⟨4158096,4402755⟩,
  ⟨4157917,4402586⟩,
  ⟨4157739,4402416⟩,
  ⟨4157560,4402246⟩
]

theorem screenA213700Block02528_02560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02528 screenA213700Boundary02560 screenA213700Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2528 screenA213700Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02048_02112 : List CellEndpoint := screenA213700Rows02048_02080++screenA213700Rows02080_02112
theorem screenA213700Block02048_02112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary02112 screenA213700Rows02048_02112 :=
  screenA213700Block02048_02080.append screenA213700Block02080_02112

def screenA213700Rows02112_02176 : List CellEndpoint := screenA213700Rows02112_02144++screenA213700Rows02144_02176
theorem screenA213700Block02112_02176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02112 screenA213700Boundary02176 screenA213700Rows02112_02176 :=
  screenA213700Block02112_02144.append screenA213700Block02144_02176

def screenA213700Rows02048_02176 : List CellEndpoint := screenA213700Rows02048_02112++screenA213700Rows02112_02176
theorem screenA213700Block02048_02176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary02176 screenA213700Rows02048_02176 :=
  screenA213700Block02048_02112.append screenA213700Block02112_02176

def screenA213700Rows02176_02240 : List CellEndpoint := screenA213700Rows02176_02208++screenA213700Rows02208_02240
theorem screenA213700Block02176_02240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02176 screenA213700Boundary02240 screenA213700Rows02176_02240 :=
  screenA213700Block02176_02208.append screenA213700Block02208_02240

def screenA213700Rows02240_02304 : List CellEndpoint := screenA213700Rows02240_02272++screenA213700Rows02272_02304
theorem screenA213700Block02240_02304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02240 screenA213700Boundary02304 screenA213700Rows02240_02304 :=
  screenA213700Block02240_02272.append screenA213700Block02272_02304

def screenA213700Rows02176_02304 : List CellEndpoint := screenA213700Rows02176_02240++screenA213700Rows02240_02304
theorem screenA213700Block02176_02304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02176 screenA213700Boundary02304 screenA213700Rows02176_02304 :=
  screenA213700Block02176_02240.append screenA213700Block02240_02304

def screenA213700Rows02048_02304 : List CellEndpoint := screenA213700Rows02048_02176++screenA213700Rows02176_02304
theorem screenA213700Block02048_02304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary02304 screenA213700Rows02048_02304 :=
  screenA213700Block02048_02176.append screenA213700Block02176_02304

def screenA213700Rows02304_02368 : List CellEndpoint := screenA213700Rows02304_02336++screenA213700Rows02336_02368
theorem screenA213700Block02304_02368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02304 screenA213700Boundary02368 screenA213700Rows02304_02368 :=
  screenA213700Block02304_02336.append screenA213700Block02336_02368

def screenA213700Rows02368_02432 : List CellEndpoint := screenA213700Rows02368_02400++screenA213700Rows02400_02432
theorem screenA213700Block02368_02432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02368 screenA213700Boundary02432 screenA213700Rows02368_02432 :=
  screenA213700Block02368_02400.append screenA213700Block02400_02432

def screenA213700Rows02304_02432 : List CellEndpoint := screenA213700Rows02304_02368++screenA213700Rows02368_02432
theorem screenA213700Block02304_02432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02304 screenA213700Boundary02432 screenA213700Rows02304_02432 :=
  screenA213700Block02304_02368.append screenA213700Block02368_02432

def screenA213700Rows02432_02496 : List CellEndpoint := screenA213700Rows02432_02464++screenA213700Rows02464_02496
theorem screenA213700Block02432_02496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02432 screenA213700Boundary02496 screenA213700Rows02432_02496 :=
  screenA213700Block02432_02464.append screenA213700Block02464_02496

def screenA213700Rows02496_02560 : List CellEndpoint := screenA213700Rows02496_02528++screenA213700Rows02528_02560
theorem screenA213700Block02496_02560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02496 screenA213700Boundary02560 screenA213700Rows02496_02560 :=
  screenA213700Block02496_02528.append screenA213700Block02528_02560

def screenA213700Rows02432_02560 : List CellEndpoint := screenA213700Rows02432_02496++screenA213700Rows02496_02560
theorem screenA213700Block02432_02560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02432 screenA213700Boundary02560 screenA213700Rows02432_02560 :=
  screenA213700Block02432_02496.append screenA213700Block02496_02560

def screenA213700Rows02304_02560 : List CellEndpoint := screenA213700Rows02304_02432++screenA213700Rows02432_02560
theorem screenA213700Block02304_02560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02304 screenA213700Boundary02560 screenA213700Rows02304_02560 :=
  screenA213700Block02304_02432.append screenA213700Block02432_02560

def screenA213700Rows02048_02560 : List CellEndpoint := screenA213700Rows02048_02304++screenA213700Rows02304_02560
theorem screenA213700Block02048_02560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary02560 screenA213700Rows02048_02560 :=
  screenA213700Block02048_02304.append screenA213700Block02304_02560

end V8.RealModel.ScreenGrid
