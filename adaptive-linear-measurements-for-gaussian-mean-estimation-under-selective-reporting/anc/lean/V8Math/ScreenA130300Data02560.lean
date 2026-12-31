import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows02560_02592 : List CellEndpoint := [
  ⟨4036735,4287712⟩,
  ⟨4036552,4287539⟩,
  ⟨4036369,4287365⟩,
  ⟨4036186,4287192⟩,
  ⟨4036003,4287018⟩,
  ⟨4035820,4286845⟩,
  ⟨4035637,4286672⟩,
  ⟨4035454,4286499⟩,
  ⟨4035271,4286325⟩,
  ⟨4035088,4286152⟩,
  ⟨4034906,4285979⟩,
  ⟨4034723,4285806⟩,
  ⟨4034540,4285634⟩,
  ⟨4034358,4285461⟩,
  ⟨4034175,4285288⟩,
  ⟨4033993,4285115⟩,
  ⟨4033811,4284943⟩,
  ⟨4033629,4284770⟩,
  ⟨4033446,4284598⟩,
  ⟨4033264,4284425⟩,
  ⟨4033082,4284253⟩,
  ⟨4032900,4284080⟩,
  ⟨4032718,4283908⟩,
  ⟨4032536,4283736⟩,
  ⟨4032355,4283564⟩,
  ⟨4032173,4283392⟩,
  ⟨4031991,4283220⟩,
  ⟨4031810,4283048⟩,
  ⟨4031628,4282876⟩,
  ⟨4031447,4282704⟩,
  ⟨4031265,4282532⟩,
  ⟨4031084,4282360⟩
]

theorem screenA130300Block02560_02592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02560 screenA130300Boundary02592 screenA130300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2560 screenA130300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02592_02624 : List CellEndpoint := [
  ⟨4030902,4282189⟩,
  ⟨4030721,4282017⟩,
  ⟨4030540,4281845⟩,
  ⟨4030359,4281674⟩,
  ⟨4030178,4281502⟩,
  ⟨4029997,4281331⟩,
  ⟨4029816,4281160⟩,
  ⟨4029635,4280989⟩,
  ⟨4029454,4280817⟩,
  ⟨4029274,4280646⟩,
  ⟨4029093,4280475⟩,
  ⟨4028912,4280304⟩,
  ⟨4028732,4280133⟩,
  ⟨4028551,4279962⟩,
  ⟨4028371,4279791⟩,
  ⟨4028190,4279621⟩,
  ⟨4028010,4279450⟩,
  ⟨4027830,4279279⟩,
  ⟨4027650,4279109⟩,
  ⟨4027470,4278938⟩,
  ⟨4027290,4278768⟩,
  ⟨4027110,4278597⟩,
  ⟨4026930,4278427⟩,
  ⟨4026750,4278256⟩,
  ⟨4026570,4278086⟩,
  ⟨4026390,4277916⟩,
  ⟨4026210,4277746⟩,
  ⟨4026031,4277576⟩,
  ⟨4025851,4277406⟩,
  ⟨4025672,4277236⟩,
  ⟨4025492,4277066⟩,
  ⟨4025313,4276896⟩
]

theorem screenA130300Block02592_02624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02592 screenA130300Boundary02624 screenA130300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2592 screenA130300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02624_02656 : List CellEndpoint := [
  ⟨4025134,4276726⟩,
  ⟨4024954,4276557⟩,
  ⟨4024775,4276387⟩,
  ⟨4024596,4276217⟩,
  ⟨4024417,4276048⟩,
  ⟨4024238,4275878⟩,
  ⟨4024059,4275709⟩,
  ⟨4023880,4275539⟩,
  ⟨4023701,4275370⟩,
  ⟨4023522,4275201⟩,
  ⟨4023344,4275032⟩,
  ⟨4023165,4274863⟩,
  ⟨4022987,4274694⟩,
  ⟨4022808,4274524⟩,
  ⟨4022630,4274356⟩,
  ⟨4022451,4274187⟩,
  ⟨4022273,4274018⟩,
  ⟨4022094,4273849⟩,
  ⟨4021916,4273680⟩,
  ⟨4021738,4273512⟩,
  ⟨4021560,4273343⟩,
  ⟨4021382,4273174⟩,
  ⟨4021204,4273006⟩,
  ⟨4021026,4272837⟩,
  ⟨4020848,4272669⟩,
  ⟨4020670,4272501⟩,
  ⟨4020493,4272332⟩,
  ⟨4020315,4272164⟩,
  ⟨4020137,4271996⟩,
  ⟨4019960,4271828⟩,
  ⟨4019782,4271660⟩,
  ⟨4019605,4271492⟩
]

theorem screenA130300Block02624_02656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02624 screenA130300Boundary02656 screenA130300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2624 screenA130300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02656_02688 : List CellEndpoint := [
  ⟨4019427,4271324⟩,
  ⟨4019250,4271156⟩,
  ⟨4019073,4270988⟩,
  ⟨4018896,4270821⟩,
  ⟨4018718,4270653⟩,
  ⟨4018541,4270485⟩,
  ⟨4018364,4270318⟩,
  ⟨4018187,4270150⟩,
  ⟨4018010,4269983⟩,
  ⟨4017834,4269815⟩,
  ⟨4017657,4269648⟩,
  ⟨4017480,4269481⟩,
  ⟨4017303,4269313⟩,
  ⟨4017127,4269146⟩,
  ⟨4016950,4268979⟩,
  ⟨4016774,4268812⟩,
  ⟨4016597,4268645⟩,
  ⟨4016421,4268478⟩,
  ⟨4016245,4268311⟩,
  ⟨4016068,4268144⟩,
  ⟨4015892,4267977⟩,
  ⟨4015716,4267811⟩,
  ⟨4015540,4267644⟩,
  ⟨4015364,4267477⟩,
  ⟨4015188,4267311⟩,
  ⟨4015012,4267144⟩,
  ⟨4014836,4266978⟩,
  ⟨4014660,4266811⟩,
  ⟨4014485,4266645⟩,
  ⟨4014309,4266479⟩,
  ⟨4014133,4266313⟩,
  ⟨4013958,4266146⟩
]

theorem screenA130300Block02656_02688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02656 screenA130300Boundary02688 screenA130300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2656 screenA130300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02688_02720 : List CellEndpoint := [
  ⟨4013782,4265980⟩,
  ⟨4013607,4265814⟩,
  ⟨4013431,4265648⟩,
  ⟨4013256,4265482⟩,
  ⟨4013081,4265316⟩,
  ⟨4012906,4265151⟩,
  ⟨4012730,4264985⟩,
  ⟨4012555,4264819⟩,
  ⟨4012380,4264653⟩,
  ⟨4012205,4264488⟩,
  ⟨4012030,4264322⟩,
  ⟨4011856,4264157⟩,
  ⟨4011681,4263991⟩,
  ⟨4011506,4263826⟩,
  ⟨4011331,4263660⟩,
  ⟨4011157,4263495⟩,
  ⟨4010982,4263330⟩,
  ⟨4010808,4263165⟩,
  ⟨4010633,4263000⟩,
  ⟨4010459,4262835⟩,
  ⟨4010284,4262670⟩,
  ⟨4010110,4262505⟩,
  ⟨4009936,4262340⟩,
  ⟨4009762,4262175⟩,
  ⟨4009588,4262010⟩,
  ⟨4009414,4261845⟩,
  ⟨4009240,4261681⟩,
  ⟨4009066,4261516⟩,
  ⟨4008892,4261352⟩,
  ⟨4008718,4261187⟩,
  ⟨4008544,4261023⟩,
  ⟨4008370,4260858⟩
]

theorem screenA130300Block02688_02720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02688 screenA130300Boundary02720 screenA130300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2688 screenA130300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02720_02752 : List CellEndpoint := [
  ⟨4008197,4260694⟩,
  ⟨4008023,4260530⟩,
  ⟨4007850,4260365⟩,
  ⟨4007676,4260201⟩,
  ⟨4007503,4260037⟩,
  ⟨4007329,4259873⟩,
  ⟨4007156,4259709⟩,
  ⟨4006983,4259545⟩,
  ⟨4006810,4259381⟩,
  ⟨4006636,4259217⟩,
  ⟨4006463,4259053⟩,
  ⟨4006290,4258890⟩,
  ⟨4006117,4258726⟩,
  ⟨4005944,4258562⟩,
  ⟨4005772,4258399⟩,
  ⟨4005599,4258235⟩,
  ⟨4005426,4258072⟩,
  ⟨4005253,4257908⟩,
  ⟨4005081,4257745⟩,
  ⟨4004908,4257582⟩,
  ⟨4004736,4257418⟩,
  ⟨4004563,4257255⟩,
  ⟨4004391,4257092⟩,
  ⟨4004218,4256929⟩,
  ⟨4004046,4256766⟩,
  ⟨4003874,4256603⟩,
  ⟨4003702,4256440⟩,
  ⟨4003530,4256277⟩,
  ⟨4003357,4256114⟩,
  ⟨4003185,4255951⟩,
  ⟨4003013,4255789⟩,
  ⟨4002842,4255626⟩
]

theorem screenA130300Block02720_02752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02720 screenA130300Boundary02752 screenA130300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2720 screenA130300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02752_02784 : List CellEndpoint := [
  ⟨4002670,4255463⟩,
  ⟨4002498,4255301⟩,
  ⟨4002326,4255138⟩,
  ⟨4002155,4254976⟩,
  ⟨4001983,4254813⟩,
  ⟨4001811,4254651⟩,
  ⟨4001640,4254489⟩,
  ⟨4001468,4254326⟩,
  ⟨4001297,4254164⟩,
  ⟨4001126,4254002⟩,
  ⟨4000954,4253840⟩,
  ⟨4000783,4253678⟩,
  ⟨4000612,4253516⟩,
  ⟨4000441,4253354⟩,
  ⟨4000270,4253192⟩,
  ⟨4000099,4253030⟩,
  ⟨3999928,4252869⟩,
  ⟨3999757,4252707⟩,
  ⟨3999586,4252545⟩,
  ⟨3999415,4252384⟩,
  ⟨3999244,4252222⟩,
  ⟨3999074,4252061⟩,
  ⟨3998903,4251899⟩,
  ⟨3998733,4251738⟩,
  ⟨3998562,4251576⟩,
  ⟨3998392,4251415⟩,
  ⟨3998221,4251254⟩,
  ⟨3998051,4251093⟩,
  ⟨3997880,4250931⟩,
  ⟨3997710,4250770⟩,
  ⟨3997540,4250609⟩,
  ⟨3997370,4250448⟩
]

theorem screenA130300Block02752_02784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02752 screenA130300Boundary02784 screenA130300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2752 screenA130300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02784_02816 : List CellEndpoint := [
  ⟨3997200,4250287⟩,
  ⟨3997030,4250127⟩,
  ⟨3996860,4249966⟩,
  ⟨3996690,4249805⟩,
  ⟨3996520,4249644⟩,
  ⟨3996350,4249484⟩,
  ⟨3996180,4249323⟩,
  ⟨3996011,4249162⟩,
  ⟨3995841,4249002⟩,
  ⟨3995671,4248841⟩,
  ⟨3995502,4248681⟩,
  ⟨3995332,4248521⟩,
  ⟨3995163,4248360⟩,
  ⟨3994994,4248200⟩,
  ⟨3994824,4248040⟩,
  ⟨3994655,4247880⟩,
  ⟨3994486,4247720⟩,
  ⟨3994317,4247560⟩,
  ⟨3994148,4247400⟩,
  ⟨3993978,4247240⟩,
  ⟨3993809,4247080⟩,
  ⟨3993641,4246920⟩,
  ⟨3993472,4246760⟩,
  ⟨3993303,4246600⟩,
  ⟨3993134,4246441⟩,
  ⟨3992965,4246281⟩,
  ⟨3992797,4246121⟩,
  ⟨3992628,4245962⟩,
  ⟨3992459,4245802⟩,
  ⟨3992291,4245643⟩,
  ⟨3992122,4245484⟩,
  ⟨3991954,4245324⟩
]

theorem screenA130300Block02784_02816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02784 screenA130300Boundary02816 screenA130300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2784 screenA130300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02816_02848 : List CellEndpoint := [
  ⟨3991786,4245165⟩,
  ⟨3991617,4245006⟩,
  ⟨3991449,4244847⟩,
  ⟨3991281,4244688⟩,
  ⟨3991113,4244528⟩,
  ⟨3990945,4244369⟩,
  ⟨3990777,4244211⟩,
  ⟨3990609,4244052⟩,
  ⟨3990441,4243893⟩,
  ⟨3990273,4243734⟩,
  ⟨3990105,4243575⟩,
  ⟨3989937,4243416⟩,
  ⟨3989770,4243258⟩,
  ⟨3989602,4243099⟩,
  ⟨3989434,4242941⟩,
  ⟨3989267,4242782⟩,
  ⟨3989099,4242624⟩,
  ⟨3988932,4242465⟩,
  ⟨3988764,4242307⟩,
  ⟨3988597,4242149⟩,
  ⟨3988430,4241990⟩,
  ⟨3988262,4241832⟩,
  ⟨3988095,4241674⟩,
  ⟨3987928,4241516⟩,
  ⟨3987761,4241358⟩,
  ⟨3987594,4241200⟩,
  ⟨3987427,4241042⟩,
  ⟨3987260,4240884⟩,
  ⟨3987093,4240726⟩,
  ⟨3986926,4240568⟩,
  ⟨3986760,4240410⟩,
  ⟨3986593,4240253⟩
]

theorem screenA130300Block02816_02848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02816 screenA130300Boundary02848 screenA130300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2816 screenA130300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02848_02880 : List CellEndpoint := [
  ⟨3986426,4240095⟩,
  ⟨3986260,4239937⟩,
  ⟨3986093,4239780⟩,
  ⟨3985926,4239622⟩,
  ⟨3985760,4239465⟩,
  ⟨3985594,4239308⟩,
  ⟨3985427,4239150⟩,
  ⟨3985261,4238993⟩,
  ⟨3985095,4238836⟩,
  ⟨3984929,4238678⟩,
  ⟨3984762,4238521⟩,
  ⟨3984596,4238364⟩,
  ⟨3984430,4238207⟩,
  ⟨3984264,4238050⟩,
  ⟨3984098,4237893⟩,
  ⟨3983932,4237736⟩,
  ⟨3983767,4237579⟩,
  ⟨3983601,4237423⟩,
  ⟨3983435,4237266⟩,
  ⟨3983269,4237109⟩,
  ⟨3983104,4236952⟩,
  ⟨3982938,4236796⟩,
  ⟨3982773,4236639⟩,
  ⟨3982607,4236483⟩,
  ⟨3982442,4236326⟩,
  ⟨3982276,4236170⟩,
  ⟨3982111,4236013⟩,
  ⟨3981946,4235857⟩,
  ⟨3981781,4235701⟩,
  ⟨3981615,4235545⟩,
  ⟨3981450,4235388⟩,
  ⟨3981285,4235232⟩
]

theorem screenA130300Block02848_02880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02848 screenA130300Boundary02880 screenA130300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2848 screenA130300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02880_02912 : List CellEndpoint := [
  ⟨3981120,4235076⟩,
  ⟨3980955,4234920⟩,
  ⟨3980790,4234764⟩,
  ⟨3980625,4234608⟩,
  ⟨3980461,4234452⟩,
  ⟨3980296,4234297⟩,
  ⟨3980131,4234141⟩,
  ⟨3979966,4233985⟩,
  ⟨3979802,4233829⟩,
  ⟨3979637,4233674⟩,
  ⟨3979473,4233518⟩,
  ⟨3979308,4233363⟩,
  ⟨3979144,4233207⟩,
  ⟨3978980,4233052⟩,
  ⟨3978815,4232896⟩,
  ⟨3978651,4232741⟩,
  ⟨3978487,4232586⟩,
  ⟨3978323,4232431⟩,
  ⟨3978159,4232275⟩,
  ⟨3977995,4232120⟩,
  ⟨3977831,4231965⟩,
  ⟨3977667,4231810⟩,
  ⟨3977503,4231655⟩,
  ⟨3977339,4231500⟩,
  ⟨3977175,4231345⟩,
  ⟨3977011,4231190⟩,
  ⟨3976848,4231035⟩,
  ⟨3976684,4230881⟩,
  ⟨3976520,4230726⟩,
  ⟨3976357,4230571⟩,
  ⟨3976193,4230417⟩,
  ⟨3976030,4230262⟩
]

theorem screenA130300Block02880_02912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02880 screenA130300Boundary02912 screenA130300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2880 screenA130300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02912_02944 : List CellEndpoint := [
  ⟨3975866,4230108⟩,
  ⟨3975703,4229953⟩,
  ⟨3975540,4229799⟩,
  ⟨3975377,4229644⟩,
  ⟨3975213,4229490⟩,
  ⟨3975050,4229336⟩,
  ⟨3974887,4229181⟩,
  ⟨3974724,4229027⟩,
  ⟨3974561,4228873⟩,
  ⟨3974398,4228719⟩,
  ⟨3974235,4228565⟩,
  ⟨3974072,4228411⟩,
  ⟨3973910,4228257⟩,
  ⟨3973747,4228103⟩,
  ⟨3973584,4227949⟩,
  ⟨3973421,4227796⟩,
  ⟨3973259,4227642⟩,
  ⟨3973096,4227488⟩,
  ⟨3972934,4227334⟩,
  ⟨3972771,4227181⟩,
  ⟨3972609,4227027⟩,
  ⟨3972447,4226874⟩,
  ⟨3972284,4226720⟩,
  ⟨3972122,4226567⟩,
  ⟨3971960,4226413⟩,
  ⟨3971798,4226260⟩,
  ⟨3971636,4226107⟩,
  ⟨3971474,4225954⟩,
  ⟨3971312,4225800⟩,
  ⟨3971150,4225647⟩,
  ⟨3970988,4225494⟩,
  ⟨3970826,4225341⟩
]

theorem screenA130300Block02912_02944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02912 screenA130300Boundary02944 screenA130300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2912 screenA130300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02944_02976 : List CellEndpoint := [
  ⟨3970664,4225188⟩,
  ⟨3970502,4225035⟩,
  ⟨3970341,4224882⟩,
  ⟨3970179,4224729⟩,
  ⟨3970017,4224576⟩,
  ⟨3969856,4224424⟩,
  ⟨3969694,4224271⟩,
  ⟨3969533,4224118⟩,
  ⟨3969371,4223966⟩,
  ⟨3969210,4223813⟩,
  ⟨3969049,4223661⟩,
  ⟨3968887,4223508⟩,
  ⟨3968726,4223356⟩,
  ⟨3968565,4223203⟩,
  ⟨3968404,4223051⟩,
  ⟨3968243,4222899⟩,
  ⟨3968082,4222746⟩,
  ⟨3967921,4222594⟩,
  ⟨3967760,4222442⟩,
  ⟨3967599,4222290⟩,
  ⟨3967438,4222138⟩,
  ⟨3967277,4221986⟩,
  ⟨3967116,4221834⟩,
  ⟨3966956,4221682⟩,
  ⟨3966795,4221530⟩,
  ⟨3966635,4221378⟩,
  ⟨3966474,4221226⟩,
  ⟨3966313,4221075⟩,
  ⟨3966153,4220923⟩,
  ⟨3965993,4220771⟩,
  ⟨3965832,4220620⟩,
  ⟨3965672,4220468⟩
]

theorem screenA130300Block02944_02976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02944 screenA130300Boundary02976 screenA130300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2944 screenA130300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02976_03008 : List CellEndpoint := [
  ⟨3965512,4220316⟩,
  ⟨3965351,4220165⟩,
  ⟨3965191,4220014⟩,
  ⟨3965031,4219862⟩,
  ⟨3964871,4219711⟩,
  ⟨3964711,4219560⟩,
  ⟨3964551,4219408⟩,
  ⟨3964391,4219257⟩,
  ⟨3964231,4219106⟩,
  ⟨3964071,4218955⟩,
  ⟨3963912,4218804⟩,
  ⟨3963752,4218653⟩,
  ⟨3963592,4218502⟩,
  ⟨3963433,4218351⟩,
  ⟨3963273,4218200⟩,
  ⟨3963114,4218049⟩,
  ⟨3962954,4217898⟩,
  ⟨3962795,4217748⟩,
  ⟨3962635,4217597⟩,
  ⟨3962476,4217446⟩,
  ⟨3962317,4217296⟩,
  ⟨3962157,4217145⟩,
  ⟨3961998,4216995⟩,
  ⟨3961839,4216844⟩,
  ⟨3961680,4216694⟩,
  ⟨3961521,4216543⟩,
  ⟨3961362,4216393⟩,
  ⟨3961203,4216243⟩,
  ⟨3961044,4216092⟩,
  ⟨3960885,4215942⟩,
  ⟨3960726,4215792⟩,
  ⟨3960567,4215642⟩
]

theorem screenA130300Block02976_03008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02976 screenA130300Boundary03008 screenA130300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2976 screenA130300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03008_03040 : List CellEndpoint := [
  ⟨3960409,4215492⟩,
  ⟨3960250,4215342⟩,
  ⟨3960091,4215192⟩,
  ⟨3959933,4215042⟩,
  ⟨3959774,4214892⟩,
  ⟨3959616,4214742⟩,
  ⟨3959457,4214593⟩,
  ⟨3959299,4214443⟩,
  ⟨3959140,4214293⟩,
  ⟨3958982,4214143⟩,
  ⟨3958824,4213994⟩,
  ⟨3958665,4213844⟩,
  ⟨3958507,4213695⟩,
  ⟨3958349,4213545⟩,
  ⟨3958191,4213396⟩,
  ⟨3958033,4213246⟩,
  ⟨3957875,4213097⟩,
  ⟨3957717,4212948⟩,
  ⟨3957559,4212799⟩,
  ⟨3957401,4212649⟩,
  ⟨3957244,4212500⟩,
  ⟨3957086,4212351⟩,
  ⟨3956928,4212202⟩,
  ⟨3956770,4212053⟩,
  ⟨3956613,4211904⟩,
  ⟨3956455,4211755⟩,
  ⟨3956298,4211606⟩,
  ⟨3956140,4211457⟩,
  ⟨3955983,4211308⟩,
  ⟨3955825,4211160⟩,
  ⟨3955668,4211011⟩,
  ⟨3955511,4210862⟩
]

theorem screenA130300Block03008_03040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03008 screenA130300Boundary03040 screenA130300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3008 screenA130300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03040_03072 : List CellEndpoint := [
  ⟨3955353,4210714⟩,
  ⟨3955196,4210565⟩,
  ⟨3955039,4210416⟩,
  ⟨3954882,4210268⟩,
  ⟨3954725,4210119⟩,
  ⟨3954568,4209971⟩,
  ⟨3954411,4209823⟩,
  ⟨3954254,4209674⟩,
  ⟨3954097,4209526⟩,
  ⟨3953940,4209378⟩,
  ⟨3953784,4209230⟩,
  ⟨3953627,4209081⟩,
  ⟨3953470,4208933⟩,
  ⟨3953313,4208785⟩,
  ⟨3953157,4208637⟩,
  ⟨3953000,4208489⟩,
  ⟨3952844,4208341⟩,
  ⟨3952687,4208193⟩,
  ⟨3952531,4208046⟩,
  ⟨3952374,4207898⟩,
  ⟨3952218,4207750⟩,
  ⟨3952062,4207602⟩,
  ⟨3951906,4207455⟩,
  ⟨3951749,4207307⟩,
  ⟨3951593,4207159⟩,
  ⟨3951437,4207012⟩,
  ⟨3951281,4206864⟩,
  ⟨3951125,4206717⟩,
  ⟨3950969,4206570⟩,
  ⟨3950813,4206422⟩,
  ⟨3950657,4206275⟩,
  ⟨3950501,4206128⟩
]

theorem screenA130300Block03040_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03040 screenA130300Boundary03072 screenA130300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3040 screenA130300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02560_02624 : List CellEndpoint := screenA130300Rows02560_02592++screenA130300Rows02592_02624
theorem screenA130300Block02560_02624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02560 screenA130300Boundary02624 screenA130300Rows02560_02624 :=
  screenA130300Block02560_02592.append screenA130300Block02592_02624

def screenA130300Rows02624_02688 : List CellEndpoint := screenA130300Rows02624_02656++screenA130300Rows02656_02688
theorem screenA130300Block02624_02688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02624 screenA130300Boundary02688 screenA130300Rows02624_02688 :=
  screenA130300Block02624_02656.append screenA130300Block02656_02688

def screenA130300Rows02560_02688 : List CellEndpoint := screenA130300Rows02560_02624++screenA130300Rows02624_02688
theorem screenA130300Block02560_02688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02560 screenA130300Boundary02688 screenA130300Rows02560_02688 :=
  screenA130300Block02560_02624.append screenA130300Block02624_02688

def screenA130300Rows02688_02752 : List CellEndpoint := screenA130300Rows02688_02720++screenA130300Rows02720_02752
theorem screenA130300Block02688_02752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02688 screenA130300Boundary02752 screenA130300Rows02688_02752 :=
  screenA130300Block02688_02720.append screenA130300Block02720_02752

def screenA130300Rows02752_02816 : List CellEndpoint := screenA130300Rows02752_02784++screenA130300Rows02784_02816
theorem screenA130300Block02752_02816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02752 screenA130300Boundary02816 screenA130300Rows02752_02816 :=
  screenA130300Block02752_02784.append screenA130300Block02784_02816

def screenA130300Rows02688_02816 : List CellEndpoint := screenA130300Rows02688_02752++screenA130300Rows02752_02816
theorem screenA130300Block02688_02816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02688 screenA130300Boundary02816 screenA130300Rows02688_02816 :=
  screenA130300Block02688_02752.append screenA130300Block02752_02816

def screenA130300Rows02560_02816 : List CellEndpoint := screenA130300Rows02560_02688++screenA130300Rows02688_02816
theorem screenA130300Block02560_02816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02560 screenA130300Boundary02816 screenA130300Rows02560_02816 :=
  screenA130300Block02560_02688.append screenA130300Block02688_02816

def screenA130300Rows02816_02880 : List CellEndpoint := screenA130300Rows02816_02848++screenA130300Rows02848_02880
theorem screenA130300Block02816_02880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02816 screenA130300Boundary02880 screenA130300Rows02816_02880 :=
  screenA130300Block02816_02848.append screenA130300Block02848_02880

def screenA130300Rows02880_02944 : List CellEndpoint := screenA130300Rows02880_02912++screenA130300Rows02912_02944
theorem screenA130300Block02880_02944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02880 screenA130300Boundary02944 screenA130300Rows02880_02944 :=
  screenA130300Block02880_02912.append screenA130300Block02912_02944

def screenA130300Rows02816_02944 : List CellEndpoint := screenA130300Rows02816_02880++screenA130300Rows02880_02944
theorem screenA130300Block02816_02944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02816 screenA130300Boundary02944 screenA130300Rows02816_02944 :=
  screenA130300Block02816_02880.append screenA130300Block02880_02944

def screenA130300Rows02944_03008 : List CellEndpoint := screenA130300Rows02944_02976++screenA130300Rows02976_03008
theorem screenA130300Block02944_03008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02944 screenA130300Boundary03008 screenA130300Rows02944_03008 :=
  screenA130300Block02944_02976.append screenA130300Block02976_03008

def screenA130300Rows03008_03072 : List CellEndpoint := screenA130300Rows03008_03040++screenA130300Rows03040_03072
theorem screenA130300Block03008_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03008 screenA130300Boundary03072 screenA130300Rows03008_03072 :=
  screenA130300Block03008_03040.append screenA130300Block03040_03072

def screenA130300Rows02944_03072 : List CellEndpoint := screenA130300Rows02944_03008++screenA130300Rows03008_03072
theorem screenA130300Block02944_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02944 screenA130300Boundary03072 screenA130300Rows02944_03072 :=
  screenA130300Block02944_03008.append screenA130300Block03008_03072

def screenA130300Rows02816_03072 : List CellEndpoint := screenA130300Rows02816_02944++screenA130300Rows02944_03072
theorem screenA130300Block02816_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02816 screenA130300Boundary03072 screenA130300Rows02816_03072 :=
  screenA130300Block02816_02944.append screenA130300Block02944_03072

def screenA130300Rows02560_03072 : List CellEndpoint := screenA130300Rows02560_02816++screenA130300Rows02816_03072
theorem screenA130300Block02560_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02560 screenA130300Boundary03072 screenA130300Rows02560_03072 :=
  screenA130300Block02560_02816.append screenA130300Block02816_03072

end V8.RealModel.ScreenGrid
