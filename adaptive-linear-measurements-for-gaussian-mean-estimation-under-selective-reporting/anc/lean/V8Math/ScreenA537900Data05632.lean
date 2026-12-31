import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows05632_05664 : List CellEndpoint := [
  ⟨4019152,4270994⟩,
  ⟨4019069,4270915⟩,
  ⟨4018985,4270836⟩,
  ⟨4018901,4270757⟩,
  ⟨4018818,4270677⟩,
  ⟨4018734,4270598⟩,
  ⟨4018650,4270519⟩,
  ⟨4018567,4270440⟩,
  ⟨4018483,4270361⟩,
  ⟨4018399,4270282⟩,
  ⟨4018316,4270203⟩,
  ⟨4018232,4270124⟩,
  ⟨4018149,4270045⟩,
  ⟨4018065,4269966⟩,
  ⟨4017982,4269887⟩,
  ⟨4017898,4269808⟩,
  ⟨4017815,4269729⟩,
  ⟨4017731,4269650⟩,
  ⟨4017648,4269571⟩,
  ⟨4017564,4269492⟩,
  ⟨4017481,4269413⟩,
  ⟨4017397,4269334⟩,
  ⟨4017314,4269255⟩,
  ⟨4017231,4269176⟩,
  ⟨4017147,4269097⟩,
  ⟨4017064,4269018⟩,
  ⟨4016981,4268940⟩,
  ⟨4016897,4268861⟩,
  ⟨4016814,4268782⟩,
  ⟨4016731,4268703⟩,
  ⟨4016647,4268624⟩,
  ⟨4016564,4268545⟩
]

theorem screenA537900Block05632_05664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05632 screenA537900Boundary05664 screenA537900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5632 screenA537900Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05664_05696 : List CellEndpoint := [
  ⟨4016481,4268467⟩,
  ⟨4016397,4268388⟩,
  ⟨4016314,4268309⟩,
  ⟨4016231,4268230⟩,
  ⟨4016148,4268152⟩,
  ⟨4016064,4268073⟩,
  ⟨4015981,4267994⟩,
  ⟨4015898,4267916⟩,
  ⟨4015815,4267837⟩,
  ⟨4015732,4267758⟩,
  ⟨4015649,4267679⟩,
  ⟨4015565,4267601⟩,
  ⟨4015482,4267522⟩,
  ⟨4015399,4267444⟩,
  ⟨4015316,4267365⟩,
  ⟨4015233,4267286⟩,
  ⟨4015150,4267208⟩,
  ⟨4015067,4267129⟩,
  ⟨4014984,4267051⟩,
  ⟨4014901,4266972⟩,
  ⟨4014818,4266894⟩,
  ⟨4014735,4266815⟩,
  ⟨4014652,4266737⟩,
  ⟨4014569,4266658⟩,
  ⟨4014486,4266580⟩,
  ⟨4014403,4266501⟩,
  ⟨4014320,4266423⟩,
  ⟨4014237,4266344⟩,
  ⟨4014154,4266266⟩,
  ⟨4014071,4266187⟩,
  ⟨4013988,4266109⟩,
  ⟨4013905,4266030⟩
]

theorem screenA537900Block05664_05696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05664 screenA537900Boundary05696 screenA537900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5664 screenA537900Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05696_05728 : List CellEndpoint := [
  ⟨4013822,4265952⟩,
  ⟨4013740,4265874⟩,
  ⟨4013657,4265795⟩,
  ⟨4013574,4265717⟩,
  ⟨4013491,4265639⟩,
  ⟨4013408,4265560⟩,
  ⟨4013326,4265482⟩,
  ⟨4013243,4265404⟩,
  ⟨4013160,4265325⟩,
  ⟨4013077,4265247⟩,
  ⟨4012995,4265169⟩,
  ⟨4012912,4265091⟩,
  ⟨4012829,4265012⟩,
  ⟨4012746,4264934⟩,
  ⟨4012664,4264856⟩,
  ⟨4012581,4264778⟩,
  ⟨4012498,4264700⟩,
  ⟨4012416,4264621⟩,
  ⟨4012333,4264543⟩,
  ⟨4012250,4264465⟩,
  ⟨4012168,4264387⟩,
  ⟨4012085,4264309⟩,
  ⟨4012003,4264231⟩,
  ⟨4011920,4264153⟩,
  ⟨4011838,4264075⟩,
  ⟨4011755,4263996⟩,
  ⟨4011672,4263918⟩,
  ⟨4011590,4263840⟩,
  ⟨4011507,4263762⟩,
  ⟨4011425,4263684⟩,
  ⟨4011342,4263606⟩,
  ⟨4011260,4263528⟩
]

theorem screenA537900Block05696_05728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05696 screenA537900Boundary05728 screenA537900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5696 screenA537900Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05728_05760 : List CellEndpoint := [
  ⟨4011178,4263450⟩,
  ⟨4011095,4263372⟩,
  ⟨4011013,4263294⟩,
  ⟨4010930,4263216⟩,
  ⟨4010848,4263138⟩,
  ⟨4010765,4263061⟩,
  ⟨4010683,4262983⟩,
  ⟨4010601,4262905⟩,
  ⟨4010518,4262827⟩,
  ⟨4010436,4262749⟩,
  ⟨4010354,4262671⟩,
  ⟨4010271,4262593⟩,
  ⟨4010189,4262515⟩,
  ⟨4010107,4262438⟩,
  ⟨4010025,4262360⟩,
  ⟨4009942,4262282⟩,
  ⟨4009860,4262204⟩,
  ⟨4009778,4262126⟩,
  ⟨4009696,4262049⟩,
  ⟨4009613,4261971⟩,
  ⟨4009531,4261893⟩,
  ⟨4009449,4261815⟩,
  ⟨4009367,4261738⟩,
  ⟨4009285,4261660⟩,
  ⟨4009202,4261582⟩,
  ⟨4009120,4261505⟩,
  ⟨4009038,4261427⟩,
  ⟨4008956,4261349⟩,
  ⟨4008874,4261272⟩,
  ⟨4008792,4261194⟩,
  ⟨4008710,4261116⟩,
  ⟨4008628,4261039⟩
]

theorem screenA537900Block05728_05760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05728 screenA537900Boundary05760 screenA537900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5728 screenA537900Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05760_05792 : List CellEndpoint := [
  ⟨4008546,4260961⟩,
  ⟨4008464,4260884⟩,
  ⟨4008382,4260806⟩,
  ⟨4008300,4260728⟩,
  ⟨4008218,4260651⟩,
  ⟨4008136,4260573⟩,
  ⟨4008054,4260496⟩,
  ⟨4007972,4260418⟩,
  ⟨4007890,4260341⟩,
  ⟨4007808,4260263⟩,
  ⟨4007726,4260186⟩,
  ⟨4007644,4260108⟩,
  ⟨4007562,4260031⟩,
  ⟨4007480,4259953⟩,
  ⟨4007398,4259876⟩,
  ⟨4007317,4259799⟩,
  ⟨4007235,4259721⟩,
  ⟨4007153,4259644⟩,
  ⟨4007071,4259566⟩,
  ⟨4006989,4259489⟩,
  ⟨4006907,4259412⟩,
  ⟨4006826,4259334⟩,
  ⟨4006744,4259257⟩,
  ⟨4006662,4259180⟩,
  ⟨4006580,4259102⟩,
  ⟨4006499,4259025⟩,
  ⟨4006417,4258948⟩,
  ⟨4006335,4258871⟩,
  ⟨4006253,4258793⟩,
  ⟨4006172,4258716⟩,
  ⟨4006090,4258639⟩,
  ⟨4006008,4258562⟩
]

theorem screenA537900Block05760_05792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05760 screenA537900Boundary05792 screenA537900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5760 screenA537900Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05792_05824 : List CellEndpoint := [
  ⟨4005927,4258484⟩,
  ⟨4005845,4258407⟩,
  ⟨4005764,4258330⟩,
  ⟨4005682,4258253⟩,
  ⟨4005600,4258176⟩,
  ⟨4005519,4258098⟩,
  ⟨4005437,4258021⟩,
  ⟨4005356,4257944⟩,
  ⟨4005274,4257867⟩,
  ⟨4005193,4257790⟩,
  ⟨4005111,4257713⟩,
  ⟨4005030,4257636⟩,
  ⟨4004948,4257559⟩,
  ⟨4004867,4257482⟩,
  ⟨4004785,4257405⟩,
  ⟨4004704,4257328⟩,
  ⟨4004622,4257251⟩,
  ⟨4004541,4257174⟩,
  ⟨4004459,4257097⟩,
  ⟨4004378,4257020⟩,
  ⟨4004297,4256943⟩,
  ⟨4004215,4256866⟩,
  ⟨4004134,4256789⟩,
  ⟨4004052,4256712⟩,
  ⟨4003971,4256635⟩,
  ⟨4003890,4256558⟩,
  ⟨4003808,4256481⟩,
  ⟨4003727,4256404⟩,
  ⟨4003646,4256327⟩,
  ⟨4003565,4256250⟩,
  ⟨4003483,4256174⟩,
  ⟨4003402,4256097⟩
]

theorem screenA537900Block05792_05824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05792 screenA537900Boundary05824 screenA537900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5792 screenA537900Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05824_05856 : List CellEndpoint := [
  ⟨4003321,4256020⟩,
  ⟨4003240,4255943⟩,
  ⟨4003158,4255866⟩,
  ⟨4003077,4255790⟩,
  ⟨4002996,4255713⟩,
  ⟨4002915,4255636⟩,
  ⟨4002834,4255559⟩,
  ⟨4002752,4255483⟩,
  ⟨4002671,4255406⟩,
  ⟨4002590,4255329⟩,
  ⟨4002509,4255252⟩,
  ⟨4002428,4255176⟩,
  ⟨4002347,4255099⟩,
  ⟨4002266,4255022⟩,
  ⟨4002185,4254946⟩,
  ⟨4002104,4254869⟩,
  ⟨4002023,4254792⟩,
  ⟨4001942,4254716⟩,
  ⟨4001860,4254639⟩,
  ⟨4001779,4254563⟩,
  ⟨4001698,4254486⟩,
  ⟨4001618,4254409⟩,
  ⟨4001537,4254333⟩,
  ⟨4001456,4254256⟩,
  ⟨4001375,4254180⟩,
  ⟨4001294,4254103⟩,
  ⟨4001213,4254027⟩,
  ⟨4001132,4253950⟩,
  ⟨4001051,4253874⟩,
  ⟨4000970,4253797⟩,
  ⟨4000889,4253721⟩,
  ⟨4000808,4253644⟩
]

theorem screenA537900Block05824_05856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05824 screenA537900Boundary05856 screenA537900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5824 screenA537900Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05856_05888 : List CellEndpoint := [
  ⟨4000727,4253568⟩,
  ⟨4000647,4253491⟩,
  ⟨4000566,4253415⟩,
  ⟨4000485,4253339⟩,
  ⟨4000404,4253262⟩,
  ⟨4000323,4253186⟩,
  ⟨4000243,4253109⟩,
  ⟨4000162,4253033⟩,
  ⟨4000081,4252957⟩,
  ⟨4000000,4252880⟩,
  ⟨3999920,4252804⟩,
  ⟨3999839,4252728⟩,
  ⟨3999758,4252651⟩,
  ⟨3999678,4252575⟩,
  ⟨3999597,4252499⟩,
  ⟨3999516,4252422⟩,
  ⟨3999436,4252346⟩,
  ⟨3999355,4252270⟩,
  ⟨3999274,4252194⟩,
  ⟨3999194,4252118⟩,
  ⟨3999113,4252041⟩,
  ⟨3999032,4251965⟩,
  ⟨3998952,4251889⟩,
  ⟨3998871,4251813⟩,
  ⟨3998791,4251737⟩,
  ⟨3998710,4251660⟩,
  ⟨3998630,4251584⟩,
  ⟨3998549,4251508⟩,
  ⟨3998469,4251432⟩,
  ⟨3998388,4251356⟩,
  ⟨3998308,4251280⟩,
  ⟨3998227,4251204⟩
]

theorem screenA537900Block05856_05888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05856 screenA537900Boundary05888 screenA537900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5856 screenA537900Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05888_05920 : List CellEndpoint := [
  ⟨3998147,4251128⟩,
  ⟨3998066,4251052⟩,
  ⟨3997986,4250976⟩,
  ⟨3997905,4250900⟩,
  ⟨3997825,4250824⟩,
  ⟨3997745,4250748⟩,
  ⟨3997664,4250672⟩,
  ⟨3997584,4250596⟩,
  ⟨3997503,4250520⟩,
  ⟨3997423,4250444⟩,
  ⟨3997343,4250368⟩,
  ⟨3997262,4250292⟩,
  ⟨3997182,4250216⟩,
  ⟨3997102,4250140⟩,
  ⟨3997021,4250064⟩,
  ⟨3996941,4249988⟩,
  ⟨3996861,4249912⟩,
  ⟨3996781,4249836⟩,
  ⟨3996700,4249760⟩,
  ⟨3996620,4249685⟩,
  ⟨3996540,4249609⟩,
  ⟨3996460,4249533⟩,
  ⟨3996380,4249457⟩,
  ⟨3996299,4249381⟩,
  ⟨3996219,4249305⟩,
  ⟨3996139,4249230⟩,
  ⟨3996059,4249154⟩,
  ⟨3995979,4249078⟩,
  ⟨3995899,4249002⟩,
  ⟨3995819,4248927⟩,
  ⟨3995738,4248851⟩,
  ⟨3995658,4248775⟩
]

theorem screenA537900Block05888_05920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05888 screenA537900Boundary05920 screenA537900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5888 screenA537900Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05920_05952 : List CellEndpoint := [
  ⟨3995578,4248700⟩,
  ⟨3995498,4248624⟩,
  ⟨3995418,4248548⟩,
  ⟨3995338,4248473⟩,
  ⟨3995258,4248397⟩,
  ⟨3995178,4248321⟩,
  ⟨3995098,4248246⟩,
  ⟨3995018,4248170⟩,
  ⟨3994938,4248094⟩,
  ⟨3994858,4248019⟩,
  ⟨3994778,4247943⟩,
  ⟨3994698,4247868⟩,
  ⟨3994618,4247792⟩,
  ⟨3994538,4247717⟩,
  ⟨3994458,4247641⟩,
  ⟨3994379,4247565⟩,
  ⟨3994299,4247490⟩,
  ⟨3994219,4247414⟩,
  ⟨3994139,4247339⟩,
  ⟨3994059,4247263⟩,
  ⟨3993979,4247188⟩,
  ⟨3993899,4247113⟩,
  ⟨3993820,4247037⟩,
  ⟨3993740,4246962⟩,
  ⟨3993660,4246886⟩,
  ⟨3993580,4246811⟩,
  ⟨3993501,4246735⟩,
  ⟨3993421,4246660⟩,
  ⟨3993341,4246585⟩,
  ⟨3993261,4246509⟩,
  ⟨3993182,4246434⟩,
  ⟨3993102,4246359⟩
]

theorem screenA537900Block05920_05952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05920 screenA537900Boundary05952 screenA537900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5920 screenA537900Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05952_05984 : List CellEndpoint := [
  ⟨3993022,4246283⟩,
  ⟨3992943,4246208⟩,
  ⟨3992863,4246133⟩,
  ⟨3992783,4246057⟩,
  ⟨3992704,4245982⟩,
  ⟨3992624,4245907⟩,
  ⟨3992544,4245832⟩,
  ⟨3992465,4245756⟩,
  ⟨3992385,4245681⟩,
  ⟨3992305,4245606⟩,
  ⟨3992226,4245531⟩,
  ⟨3992146,4245455⟩,
  ⟨3992067,4245380⟩,
  ⟨3991987,4245305⟩,
  ⟨3991908,4245230⟩,
  ⟨3991828,4245155⟩,
  ⟨3991749,4245080⟩,
  ⟨3991669,4245004⟩,
  ⟨3991590,4244929⟩,
  ⟨3991510,4244854⟩,
  ⟨3991431,4244779⟩,
  ⟨3991351,4244704⟩,
  ⟨3991272,4244629⟩,
  ⟨3991193,4244554⟩,
  ⟨3991113,4244479⟩,
  ⟨3991034,4244404⟩,
  ⟨3990954,4244329⟩,
  ⟨3990875,4244254⟩,
  ⟨3990796,4244179⟩,
  ⟨3990716,4244104⟩,
  ⟨3990637,4244029⟩,
  ⟨3990558,4243954⟩
]

theorem screenA537900Block05952_05984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05952 screenA537900Boundary05984 screenA537900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5952 screenA537900Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05984_06016 : List CellEndpoint := [
  ⟨3990478,4243879⟩,
  ⟨3990399,4243804⟩,
  ⟨3990320,4243729⟩,
  ⟨3990240,4243654⟩,
  ⟨3990161,4243579⟩,
  ⟨3990082,4243504⟩,
  ⟨3990003,4243429⟩,
  ⟨3989923,4243354⟩,
  ⟨3989844,4243279⟩,
  ⟨3989765,4243204⟩,
  ⟨3989686,4243130⟩,
  ⟨3989607,4243055⟩,
  ⟨3989527,4242980⟩,
  ⟨3989448,4242905⟩,
  ⟨3989369,4242830⟩,
  ⟨3989290,4242756⟩,
  ⟨3989211,4242681⟩,
  ⟨3989132,4242606⟩,
  ⟨3989053,4242531⟩,
  ⟨3988973,4242456⟩,
  ⟨3988894,4242382⟩,
  ⟨3988815,4242307⟩,
  ⟨3988736,4242232⟩,
  ⟨3988657,4242158⟩,
  ⟨3988578,4242083⟩,
  ⟨3988499,4242008⟩,
  ⟨3988420,4241933⟩,
  ⟨3988341,4241859⟩,
  ⟨3988262,4241784⟩,
  ⟨3988183,4241710⟩,
  ⟨3988104,4241635⟩,
  ⟨3988025,4241560⟩
]

theorem screenA537900Block05984_06016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05984 screenA537900Boundary06016 screenA537900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5984 screenA537900Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06016_06048 : List CellEndpoint := [
  ⟨3987946,4241486⟩,
  ⟨3987867,4241411⟩,
  ⟨3987788,4241337⟩,
  ⟨3987710,4241262⟩,
  ⟨3987631,4241187⟩,
  ⟨3987552,4241113⟩,
  ⟨3987473,4241038⟩,
  ⟨3987394,4240964⟩,
  ⟨3987315,4240889⟩,
  ⟨3987236,4240815⟩,
  ⟨3987158,4240740⟩,
  ⟨3987079,4240666⟩,
  ⟨3987000,4240591⟩,
  ⟨3986921,4240517⟩,
  ⟨3986842,4240442⟩,
  ⟨3986764,4240368⟩,
  ⟨3986685,4240293⟩,
  ⟨3986606,4240219⟩,
  ⟨3986527,4240145⟩,
  ⟨3986449,4240070⟩,
  ⟨3986370,4239996⟩,
  ⟨3986291,4239922⟩,
  ⟨3986213,4239847⟩,
  ⟨3986134,4239773⟩,
  ⟨3986055,4239698⟩,
  ⟨3985977,4239624⟩,
  ⟨3985898,4239550⟩,
  ⟨3985819,4239476⟩,
  ⟨3985741,4239401⟩,
  ⟨3985662,4239327⟩,
  ⟨3985584,4239253⟩,
  ⟨3985505,4239178⟩
]

theorem screenA537900Block06016_06048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06016 screenA537900Boundary06048 screenA537900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6016 screenA537900Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06048_06080 : List CellEndpoint := [
  ⟨3985426,4239104⟩,
  ⟨3985348,4239030⟩,
  ⟨3985269,4238956⟩,
  ⟨3985191,4238881⟩,
  ⟨3985112,4238807⟩,
  ⟨3985034,4238733⟩,
  ⟨3984955,4238659⟩,
  ⟨3984877,4238585⟩,
  ⟨3984798,4238511⟩,
  ⟨3984720,4238436⟩,
  ⟨3984641,4238362⟩,
  ⟨3984563,4238288⟩,
  ⟨3984484,4238214⟩,
  ⟨3984406,4238140⟩,
  ⟨3984328,4238066⟩,
  ⟨3984249,4237992⟩,
  ⟨3984171,4237918⟩,
  ⟨3984092,4237844⟩,
  ⟨3984014,4237770⟩,
  ⟨3983936,4237696⟩,
  ⟨3983857,4237621⟩,
  ⟨3983779,4237547⟩,
  ⟨3983701,4237473⟩,
  ⟨3983622,4237399⟩,
  ⟨3983544,4237325⟩,
  ⟨3983466,4237252⟩,
  ⟨3983388,4237178⟩,
  ⟨3983309,4237104⟩,
  ⟨3983231,4237030⟩,
  ⟨3983153,4236956⟩,
  ⟨3983075,4236882⟩,
  ⟨3982996,4236808⟩
]

theorem screenA537900Block06048_06080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06048 screenA537900Boundary06080 screenA537900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6048 screenA537900Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06080_06112 : List CellEndpoint := [
  ⟨3982918,4236734⟩,
  ⟨3982840,4236660⟩,
  ⟨3982762,4236586⟩,
  ⟨3982684,4236512⟩,
  ⟨3982605,4236439⟩,
  ⟨3982527,4236365⟩,
  ⟨3982449,4236291⟩,
  ⟨3982371,4236217⟩,
  ⟨3982293,4236143⟩,
  ⟨3982215,4236069⟩,
  ⟨3982137,4235996⟩,
  ⟨3982059,4235922⟩,
  ⟨3981981,4235848⟩,
  ⟨3981903,4235774⟩,
  ⟨3981825,4235701⟩,
  ⟨3981746,4235627⟩,
  ⟨3981668,4235553⟩,
  ⟨3981590,4235479⟩,
  ⟨3981512,4235406⟩,
  ⟨3981434,4235332⟩,
  ⟨3981356,4235258⟩,
  ⟨3981278,4235185⟩,
  ⟨3981201,4235111⟩,
  ⟨3981123,4235037⟩,
  ⟨3981045,4234964⟩,
  ⟨3980967,4234890⟩,
  ⟨3980889,4234817⟩,
  ⟨3980811,4234743⟩,
  ⟨3980733,4234669⟩,
  ⟨3980655,4234596⟩,
  ⟨3980577,4234522⟩,
  ⟨3980499,4234449⟩
]

theorem screenA537900Block06080_06112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06080 screenA537900Boundary06112 screenA537900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6080 screenA537900Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06112_06144 : List CellEndpoint := [
  ⟨3980422,4234375⟩,
  ⟨3980344,4234302⟩,
  ⟨3980266,4234228⟩,
  ⟨3980188,4234154⟩,
  ⟨3980110,4234081⟩,
  ⟨3980033,4234008⟩,
  ⟨3979955,4233934⟩,
  ⟨3979877,4233861⟩,
  ⟨3979799,4233787⟩,
  ⟨3979722,4233714⟩,
  ⟨3979644,4233640⟩,
  ⟨3979566,4233567⟩,
  ⟨3979488,4233493⟩,
  ⟨3979411,4233420⟩,
  ⟨3979333,4233347⟩,
  ⟨3979255,4233273⟩,
  ⟨3979178,4233200⟩,
  ⟨3979100,4233126⟩,
  ⟨3979022,4233053⟩,
  ⟨3978945,4232980⟩,
  ⟨3978867,4232906⟩,
  ⟨3978789,4232833⟩,
  ⟨3978712,4232760⟩,
  ⟨3978634,4232686⟩,
  ⟨3978557,4232613⟩,
  ⟨3978479,4232540⟩,
  ⟨3978402,4232467⟩,
  ⟨3978324,4232393⟩,
  ⟨3978247,4232320⟩,
  ⟨3978169,4232247⟩,
  ⟨3978092,4232174⟩,
  ⟨3978014,4232100⟩
]

theorem screenA537900Block06112_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06112 screenA537900Boundary06144 screenA537900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6112 screenA537900Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05632_05696 : List CellEndpoint := screenA537900Rows05632_05664++screenA537900Rows05664_05696
theorem screenA537900Block05632_05696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05632 screenA537900Boundary05696 screenA537900Rows05632_05696 :=
  screenA537900Block05632_05664.append screenA537900Block05664_05696

def screenA537900Rows05696_05760 : List CellEndpoint := screenA537900Rows05696_05728++screenA537900Rows05728_05760
theorem screenA537900Block05696_05760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05696 screenA537900Boundary05760 screenA537900Rows05696_05760 :=
  screenA537900Block05696_05728.append screenA537900Block05728_05760

def screenA537900Rows05632_05760 : List CellEndpoint := screenA537900Rows05632_05696++screenA537900Rows05696_05760
theorem screenA537900Block05632_05760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05632 screenA537900Boundary05760 screenA537900Rows05632_05760 :=
  screenA537900Block05632_05696.append screenA537900Block05696_05760

def screenA537900Rows05760_05824 : List CellEndpoint := screenA537900Rows05760_05792++screenA537900Rows05792_05824
theorem screenA537900Block05760_05824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05760 screenA537900Boundary05824 screenA537900Rows05760_05824 :=
  screenA537900Block05760_05792.append screenA537900Block05792_05824

def screenA537900Rows05824_05888 : List CellEndpoint := screenA537900Rows05824_05856++screenA537900Rows05856_05888
theorem screenA537900Block05824_05888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05824 screenA537900Boundary05888 screenA537900Rows05824_05888 :=
  screenA537900Block05824_05856.append screenA537900Block05856_05888

def screenA537900Rows05760_05888 : List CellEndpoint := screenA537900Rows05760_05824++screenA537900Rows05824_05888
theorem screenA537900Block05760_05888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05760 screenA537900Boundary05888 screenA537900Rows05760_05888 :=
  screenA537900Block05760_05824.append screenA537900Block05824_05888

def screenA537900Rows05632_05888 : List CellEndpoint := screenA537900Rows05632_05760++screenA537900Rows05760_05888
theorem screenA537900Block05632_05888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05632 screenA537900Boundary05888 screenA537900Rows05632_05888 :=
  screenA537900Block05632_05760.append screenA537900Block05760_05888

def screenA537900Rows05888_05952 : List CellEndpoint := screenA537900Rows05888_05920++screenA537900Rows05920_05952
theorem screenA537900Block05888_05952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05888 screenA537900Boundary05952 screenA537900Rows05888_05952 :=
  screenA537900Block05888_05920.append screenA537900Block05920_05952

def screenA537900Rows05952_06016 : List CellEndpoint := screenA537900Rows05952_05984++screenA537900Rows05984_06016
theorem screenA537900Block05952_06016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05952 screenA537900Boundary06016 screenA537900Rows05952_06016 :=
  screenA537900Block05952_05984.append screenA537900Block05984_06016

def screenA537900Rows05888_06016 : List CellEndpoint := screenA537900Rows05888_05952++screenA537900Rows05952_06016
theorem screenA537900Block05888_06016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05888 screenA537900Boundary06016 screenA537900Rows05888_06016 :=
  screenA537900Block05888_05952.append screenA537900Block05952_06016

def screenA537900Rows06016_06080 : List CellEndpoint := screenA537900Rows06016_06048++screenA537900Rows06048_06080
theorem screenA537900Block06016_06080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06016 screenA537900Boundary06080 screenA537900Rows06016_06080 :=
  screenA537900Block06016_06048.append screenA537900Block06048_06080

def screenA537900Rows06080_06144 : List CellEndpoint := screenA537900Rows06080_06112++screenA537900Rows06112_06144
theorem screenA537900Block06080_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06080 screenA537900Boundary06144 screenA537900Rows06080_06144 :=
  screenA537900Block06080_06112.append screenA537900Block06112_06144

def screenA537900Rows06016_06144 : List CellEndpoint := screenA537900Rows06016_06080++screenA537900Rows06080_06144
theorem screenA537900Block06016_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06016 screenA537900Boundary06144 screenA537900Rows06016_06144 :=
  screenA537900Block06016_06080.append screenA537900Block06080_06144

def screenA537900Rows05888_06144 : List CellEndpoint := screenA537900Rows05888_06016++screenA537900Rows06016_06144
theorem screenA537900Block05888_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05888 screenA537900Boundary06144 screenA537900Rows05888_06144 :=
  screenA537900Block05888_06016.append screenA537900Block06016_06144

def screenA537900Rows05632_06144 : List CellEndpoint := screenA537900Rows05632_05888++screenA537900Rows05888_06144
theorem screenA537900Block05632_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05632 screenA537900Boundary06144 screenA537900Rows05632_06144 :=
  screenA537900Block05632_05888.append screenA537900Block05888_06144

end V8.RealModel.ScreenGrid
