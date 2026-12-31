import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows02304_02336 : List CellEndpoint := [
  ⟨4020213,4272092⟩,
  ⟨4020008,4271899⟩,
  ⟨4019804,4271706⟩,
  ⟨4019600,4271512⟩,
  ⟨4019396,4271319⟩,
  ⟨4019191,4271126⟩,
  ⟨4018988,4270933⟩,
  ⟨4018784,4270740⟩,
  ⟨4018580,4270547⟩,
  ⟨4018376,4270354⟩,
  ⟨4018172,4270161⟩,
  ⟨4017969,4269968⟩,
  ⟨4017765,4269776⟩,
  ⟨4017562,4269583⟩,
  ⟨4017359,4269391⟩,
  ⟨4017155,4269198⟩,
  ⟨4016952,4269006⟩,
  ⟨4016749,4268814⟩,
  ⟨4016546,4268621⟩,
  ⟨4016343,4268429⟩,
  ⟨4016140,4268237⟩,
  ⟨4015937,4268045⟩,
  ⟨4015735,4267853⟩,
  ⟨4015532,4267661⟩,
  ⟨4015329,4267470⟩,
  ⟨4015127,4267278⟩,
  ⟨4014925,4267086⟩,
  ⟨4014722,4266895⟩,
  ⟨4014520,4266703⟩,
  ⟨4014318,4266512⟩,
  ⟨4014116,4266321⟩,
  ⟨4013914,4266130⟩
]

theorem screenExample100000Block02304_02336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02304 screenExample100000Boundary02336 screenExample100000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2304 screenExample100000Rows02304_02336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02336_02368 : List CellEndpoint := [
  ⟨4013712,4265938⟩,
  ⟨4013510,4265747⟩,
  ⟨4013308,4265556⟩,
  ⟨4013106,4265365⟩,
  ⟨4012905,4265175⟩,
  ⟨4012703,4264984⟩,
  ⟨4012502,4264793⟩,
  ⟨4012300,4264602⟩,
  ⟨4012099,4264412⟩,
  ⟨4011898,4264221⟩,
  ⟨4011697,4264031⟩,
  ⟨4011495,4263841⟩,
  ⟨4011294,4263650⟩,
  ⟨4011094,4263460⟩,
  ⟨4010893,4263270⟩,
  ⟨4010692,4263080⟩,
  ⟨4010491,4262890⟩,
  ⟨4010291,4262700⟩,
  ⟨4010090,4262510⟩,
  ⟨4009889,4262320⟩,
  ⟨4009689,4262131⟩,
  ⟨4009489,4261941⟩,
  ⟨4009288,4261752⟩,
  ⟨4009088,4261562⟩,
  ⟨4008888,4261373⟩,
  ⟨4008688,4261183⟩,
  ⟨4008488,4260994⟩,
  ⟨4008288,4260805⟩,
  ⟨4008089,4260616⟩,
  ⟨4007889,4260427⟩,
  ⟨4007689,4260238⟩,
  ⟨4007490,4260049⟩
]

theorem screenExample100000Block02336_02368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02336 screenExample100000Boundary02368 screenExample100000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2336 screenExample100000Rows02336_02368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02368_02400 : List CellEndpoint := [
  ⟨4007290,4259860⟩,
  ⟨4007091,4259671⟩,
  ⟨4006891,4259483⟩,
  ⟨4006692,4259294⟩,
  ⟨4006493,4259106⟩,
  ⟨4006294,4258917⟩,
  ⟨4006095,4258729⟩,
  ⟨4005896,4258540⟩,
  ⟨4005697,4258352⟩,
  ⟨4005498,4258164⟩,
  ⟨4005299,4257976⟩,
  ⟨4005101,4257788⟩,
  ⟨4004902,4257600⟩,
  ⟨4004703,4257412⟩,
  ⟨4004505,4257224⟩,
  ⟨4004307,4257036⟩,
  ⟨4004108,4256849⟩,
  ⟨4003910,4256661⟩,
  ⟨4003712,4256474⟩,
  ⟨4003514,4256286⟩,
  ⟨4003316,4256099⟩,
  ⟨4003118,4255912⟩,
  ⟨4002920,4255724⟩,
  ⟨4002722,4255537⟩,
  ⟨4002524,4255350⟩,
  ⟨4002327,4255163⟩,
  ⟨4002129,4254976⟩,
  ⟨4001932,4254789⟩,
  ⟨4001734,4254602⟩,
  ⟨4001537,4254416⟩,
  ⟨4001340,4254229⟩,
  ⟨4001143,4254042⟩
]

theorem screenExample100000Block02368_02400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02368 screenExample100000Boundary02400 screenExample100000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2368 screenExample100000Rows02368_02400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02400_02432 : List CellEndpoint := [
  ⟨4000945,4253856⟩,
  ⟨4000748,4253669⟩,
  ⟨4000551,4253483⟩,
  ⟨4000355,4253297⟩,
  ⟨4000158,4253110⟩,
  ⟨3999961,4252924⟩,
  ⟨3999764,4252738⟩,
  ⟨3999568,4252552⟩,
  ⟨3999371,4252366⟩,
  ⟨3999175,4252180⟩,
  ⟨3998978,4251994⟩,
  ⟨3998782,4251808⟩,
  ⟨3998586,4251623⟩,
  ⟨3998389,4251437⟩,
  ⟨3998193,4251252⟩,
  ⟨3997997,4251066⟩,
  ⟨3997801,4250881⟩,
  ⟨3997606,4250695⟩,
  ⟨3997410,4250510⟩,
  ⟨3997214,4250325⟩,
  ⟨3997018,4250140⟩,
  ⟨3996823,4249955⟩,
  ⟨3996627,4249770⟩,
  ⟨3996432,4249585⟩,
  ⟨3996236,4249400⟩,
  ⟨3996041,4249215⟩,
  ⟨3995846,4249030⟩,
  ⟨3995651,4248846⟩,
  ⟨3995456,4248661⟩,
  ⟨3995261,4248476⟩,
  ⟨3995066,4248292⟩,
  ⟨3994871,4248108⟩
]

theorem screenExample100000Block02400_02432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02400 screenExample100000Boundary02432 screenExample100000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2400 screenExample100000Rows02400_02432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02432_02464 : List CellEndpoint := [
  ⟨3994676,4247923⟩,
  ⟨3994481,4247739⟩,
  ⟨3994286,4247555⟩,
  ⟨3994092,4247371⟩,
  ⟨3993897,4247187⟩,
  ⟨3993703,4247003⟩,
  ⟨3993509,4246819⟩,
  ⟨3993314,4246635⟩,
  ⟨3993120,4246451⟩,
  ⟨3992926,4246267⟩,
  ⟨3992732,4246084⟩,
  ⟨3992538,4245900⟩,
  ⟨3992344,4245717⟩,
  ⟨3992150,4245533⟩,
  ⟨3991956,4245350⟩,
  ⟨3991762,4245167⟩,
  ⟨3991569,4244983⟩,
  ⟨3991375,4244800⟩,
  ⟨3991182,4244617⟩,
  ⟨3990988,4244434⟩,
  ⟨3990795,4244251⟩,
  ⟨3990601,4244068⟩,
  ⟨3990408,4243885⟩,
  ⟨3990215,4243703⟩,
  ⟨3990022,4243520⟩,
  ⟨3989829,4243337⟩,
  ⟨3989636,4243155⟩,
  ⟨3989443,4242972⟩,
  ⟨3989250,4242790⟩,
  ⟨3989057,4242608⟩,
  ⟨3988865,4242425⟩,
  ⟨3988672,4242243⟩
]

theorem screenExample100000Block02432_02464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02432 screenExample100000Boundary02464 screenExample100000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2432 screenExample100000Rows02432_02464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02464_02496 : List CellEndpoint := [
  ⟨3988480,4242061⟩,
  ⟨3988287,4241879⟩,
  ⟨3988095,4241697⟩,
  ⟨3987902,4241515⟩,
  ⟨3987710,4241333⟩,
  ⟨3987518,4241151⟩,
  ⟨3987326,4240969⟩,
  ⟨3987134,4240788⟩,
  ⟨3986942,4240606⟩,
  ⟨3986750,4240424⟩,
  ⟨3986558,4240243⟩,
  ⟨3986366,4240062⟩,
  ⟨3986174,4239880⟩,
  ⟨3985983,4239699⟩,
  ⟨3985791,4239518⟩,
  ⟨3985600,4239337⟩,
  ⟨3985408,4239155⟩,
  ⟨3985217,4238974⟩,
  ⟨3985026,4238793⟩,
  ⟨3984834,4238613⟩,
  ⟨3984643,4238432⟩,
  ⟨3984452,4238251⟩,
  ⟨3984261,4238070⟩,
  ⟨3984070,4237890⟩,
  ⟨3983879,4237709⟩,
  ⟨3983688,4237529⟩,
  ⟨3983498,4237348⟩,
  ⟨3983307,4237168⟩,
  ⟨3983116,4236987⟩,
  ⟨3982926,4236807⟩,
  ⟨3982735,4236627⟩,
  ⟨3982545,4236447⟩
]

theorem screenExample100000Block02464_02496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02464 screenExample100000Boundary02496 screenExample100000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2464 screenExample100000Rows02464_02496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02496_02528 : List CellEndpoint := [
  ⟨3982355,4236267⟩,
  ⟨3982164,4236087⟩,
  ⟨3981974,4235907⟩,
  ⟨3981784,4235727⟩,
  ⟨3981594,4235547⟩,
  ⟨3981404,4235368⟩,
  ⟨3981214,4235188⟩,
  ⟨3981024,4235008⟩,
  ⟨3980834,4234829⟩,
  ⟨3980645,4234649⟩,
  ⟨3980455,4234470⟩,
  ⟨3980265,4234291⟩,
  ⟨3980076,4234111⟩,
  ⟨3979886,4233932⟩,
  ⟨3979697,4233753⟩,
  ⟨3979508,4233574⟩,
  ⟨3979318,4233395⟩,
  ⟨3979129,4233216⟩,
  ⟨3978940,4233037⟩,
  ⟨3978751,4232858⟩,
  ⟨3978562,4232680⟩,
  ⟨3978373,4232501⟩,
  ⟨3978184,4232322⟩,
  ⟨3977995,4232144⟩,
  ⟨3977807,4231965⟩,
  ⟨3977618,4231787⟩,
  ⟨3977429,4231609⟩,
  ⟨3977241,4231430⟩,
  ⟨3977052,4231252⟩,
  ⟨3976864,4231074⟩,
  ⟨3976676,4230896⟩,
  ⟨3976487,4230718⟩
]

theorem screenExample100000Block02496_02528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02496 screenExample100000Boundary02528 screenExample100000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2496 screenExample100000Rows02496_02528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02528_02560 : List CellEndpoint := [
  ⟨3976299,4230540⟩,
  ⟨3976111,4230362⟩,
  ⟨3975923,4230184⟩,
  ⟨3975735,4230006⟩,
  ⟨3975547,4229828⟩,
  ⟨3975359,4229651⟩,
  ⟨3975172,4229473⟩,
  ⟨3974984,4229296⟩,
  ⟨3974796,4229118⟩,
  ⟨3974609,4228941⟩,
  ⟨3974421,4228763⟩,
  ⟨3974234,4228586⟩,
  ⟨3974046,4228409⟩,
  ⟨3973859,4228232⟩,
  ⟨3973672,4228055⟩,
  ⟨3973484,4227878⟩,
  ⟨3973297,4227701⟩,
  ⟨3973110,4227524⟩,
  ⟨3972923,4227347⟩,
  ⟨3972736,4227170⟩,
  ⟨3972549,4226993⟩,
  ⟨3972362,4226817⟩,
  ⟨3972176,4226640⟩,
  ⟨3971989,4226464⟩,
  ⟨3971802,4226287⟩,
  ⟨3971616,4226111⟩,
  ⟨3971429,4225934⟩,
  ⟨3971243,4225758⟩,
  ⟨3971057,4225582⟩,
  ⟨3970870,4225406⟩,
  ⟨3970684,4225230⟩,
  ⟨3970498,4225054⟩
]

theorem screenExample100000Block02528_02560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02528 screenExample100000Boundary02560 screenExample100000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2528 screenExample100000Rows02528_02560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02304_02368 : List CellEndpoint := screenExample100000Rows02304_02336++screenExample100000Rows02336_02368
theorem screenExample100000Block02304_02368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02304 screenExample100000Boundary02368 screenExample100000Rows02304_02368 :=
  screenExample100000Block02304_02336.append screenExample100000Block02336_02368

def screenExample100000Rows02368_02432 : List CellEndpoint := screenExample100000Rows02368_02400++screenExample100000Rows02400_02432
theorem screenExample100000Block02368_02432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02368 screenExample100000Boundary02432 screenExample100000Rows02368_02432 :=
  screenExample100000Block02368_02400.append screenExample100000Block02400_02432

def screenExample100000Rows02304_02432 : List CellEndpoint := screenExample100000Rows02304_02368++screenExample100000Rows02368_02432
theorem screenExample100000Block02304_02432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02304 screenExample100000Boundary02432 screenExample100000Rows02304_02432 :=
  screenExample100000Block02304_02368.append screenExample100000Block02368_02432

def screenExample100000Rows02432_02496 : List CellEndpoint := screenExample100000Rows02432_02464++screenExample100000Rows02464_02496
theorem screenExample100000Block02432_02496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02432 screenExample100000Boundary02496 screenExample100000Rows02432_02496 :=
  screenExample100000Block02432_02464.append screenExample100000Block02464_02496

def screenExample100000Rows02496_02560 : List CellEndpoint := screenExample100000Rows02496_02528++screenExample100000Rows02528_02560
theorem screenExample100000Block02496_02560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02496 screenExample100000Boundary02560 screenExample100000Rows02496_02560 :=
  screenExample100000Block02496_02528.append screenExample100000Block02528_02560

def screenExample100000Rows02432_02560 : List CellEndpoint := screenExample100000Rows02432_02496++screenExample100000Rows02496_02560
theorem screenExample100000Block02432_02560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02432 screenExample100000Boundary02560 screenExample100000Rows02432_02560 :=
  screenExample100000Block02432_02496.append screenExample100000Block02496_02560

def screenExample100000Rows02304_02560 : List CellEndpoint := screenExample100000Rows02304_02432++screenExample100000Rows02432_02560
theorem screenExample100000Block02304_02560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02304 screenExample100000Boundary02560 screenExample100000Rows02304_02560 :=
  screenExample100000Block02304_02432.append screenExample100000Block02432_02560

end V8.RealModel.ScreenGrid
