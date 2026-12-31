import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows02560_02592 : List CellEndpoint := [
  ⟨3979770,4233819⟩,
  ⟨3979584,4233643⟩,
  ⟨3979399,4233468⟩,
  ⟨3979213,4233292⟩,
  ⟨3979028,4233117⟩,
  ⟨3978842,4232941⟩,
  ⟨3978657,4232766⟩,
  ⟨3978472,4232591⟩,
  ⟨3978287,4232416⟩,
  ⟨3978102,4232241⟩,
  ⟨3977916,4232066⟩,
  ⟨3977731,4231891⟩,
  ⟨3977547,4231716⟩,
  ⟨3977362,4231541⟩,
  ⟨3977177,4231366⟩,
  ⟨3976992,4231192⟩,
  ⟨3976808,4231017⟩,
  ⟨3976623,4230842⟩,
  ⟨3976438,4230668⟩,
  ⟨3976254,4230493⟩,
  ⟨3976070,4230319⟩,
  ⟨3975885,4230145⟩,
  ⟨3975701,4229970⟩,
  ⟨3975517,4229796⟩,
  ⟨3975333,4229622⟩,
  ⟨3975148,4229448⟩,
  ⟨3974964,4229274⟩,
  ⟨3974780,4229100⟩,
  ⟨3974597,4228926⟩,
  ⟨3974413,4228752⟩,
  ⟨3974229,4228578⟩,
  ⟨3974045,4228405⟩
]

theorem screenA104000Block02560_02592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02560 screenA104000Boundary02592 screenA104000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2560 screenA104000Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02592_02624 : List CellEndpoint := [
  ⟨3973862,4228231⟩,
  ⟨3973678,4228057⟩,
  ⟨3973494,4227884⟩,
  ⟨3973311,4227710⟩,
  ⟨3973128,4227537⟩,
  ⟨3972944,4227363⟩,
  ⟨3972761,4227190⟩,
  ⟨3972578,4227017⟩,
  ⟨3972395,4226844⟩,
  ⟨3972212,4226671⟩,
  ⟨3972029,4226497⟩,
  ⟨3971846,4226324⟩,
  ⟨3971663,4226151⟩,
  ⟨3971480,4225979⟩,
  ⟨3971297,4225806⟩,
  ⟨3971114,4225633⟩,
  ⟨3970932,4225460⟩,
  ⟨3970749,4225288⟩,
  ⟨3970567,4225115⟩,
  ⟨3970384,4224943⟩,
  ⟨3970202,4224770⟩,
  ⟨3970019,4224598⟩,
  ⟨3969837,4224425⟩,
  ⟨3969655,4224253⟩,
  ⟨3969473,4224081⟩,
  ⟨3969291,4223909⟩,
  ⟨3969109,4223736⟩,
  ⟨3968927,4223564⟩,
  ⟨3968745,4223392⟩,
  ⟨3968563,4223220⟩,
  ⟨3968381,4223049⟩,
  ⟨3968200,4222877⟩
]

theorem screenA104000Block02592_02624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02592 screenA104000Boundary02624 screenA104000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2592 screenA104000Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02624_02656 : List CellEndpoint := [
  ⟨3968018,4222705⟩,
  ⟨3967836,4222533⟩,
  ⟨3967655,4222362⟩,
  ⟨3967473,4222190⟩,
  ⟨3967292,4222019⟩,
  ⟨3967111,4221847⟩,
  ⟨3966929,4221676⟩,
  ⟨3966748,4221504⟩,
  ⟨3966567,4221333⟩,
  ⟨3966386,4221162⟩,
  ⟨3966205,4220991⟩,
  ⟨3966024,4220820⟩,
  ⟨3965843,4220648⟩,
  ⟨3965662,4220477⟩,
  ⟨3965481,4220307⟩,
  ⟨3965301,4220136⟩,
  ⟨3965120,4219965⟩,
  ⟨3964939,4219794⟩,
  ⟨3964759,4219623⟩,
  ⟨3964578,4219453⟩,
  ⟨3964398,4219282⟩,
  ⟨3964218,4219112⟩,
  ⟨3964037,4218941⟩,
  ⟨3963857,4218771⟩,
  ⟨3963677,4218600⟩,
  ⟨3963497,4218430⟩,
  ⟨3963317,4218260⟩,
  ⟨3963137,4218090⟩,
  ⟨3962957,4217920⟩,
  ⟨3962777,4217750⟩,
  ⟨3962597,4217580⟩,
  ⟨3962417,4217410⟩
]

theorem screenA104000Block02624_02656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02624 screenA104000Boundary02656 screenA104000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2624 screenA104000Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02656_02688 : List CellEndpoint := [
  ⟨3962238,4217240⟩,
  ⟨3962058,4217070⟩,
  ⟨3961878,4216900⟩,
  ⟨3961699,4216730⟩,
  ⟨3961519,4216561⟩,
  ⟨3961340,4216391⟩,
  ⟨3961161,4216222⟩,
  ⟨3960981,4216052⟩,
  ⟨3960802,4215883⟩,
  ⟨3960623,4215713⟩,
  ⟨3960444,4215544⟩,
  ⟨3960265,4215375⟩,
  ⟨3960086,4215205⟩,
  ⟨3959907,4215036⟩,
  ⟨3959728,4214867⟩,
  ⟨3959549,4214698⟩,
  ⟨3959371,4214529⟩,
  ⟨3959192,4214360⟩,
  ⟨3959013,4214191⟩,
  ⟨3958835,4214023⟩,
  ⟨3958656,4213854⟩,
  ⟨3958478,4213685⟩,
  ⟨3958299,4213517⟩,
  ⟨3958121,4213348⟩,
  ⟨3957943,4213180⟩,
  ⟨3957765,4213011⟩,
  ⟨3957586,4212843⟩,
  ⟨3957408,4212674⟩,
  ⟨3957230,4212506⟩,
  ⟨3957052,4212338⟩,
  ⟨3956874,4212170⟩,
  ⟨3956697,4212002⟩
]

theorem screenA104000Block02656_02688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02656 screenA104000Boundary02688 screenA104000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2656 screenA104000Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02688_02720 : List CellEndpoint := [
  ⟨3956519,4211833⟩,
  ⟨3956341,4211665⟩,
  ⟨3956163,4211497⟩,
  ⟨3955986,4211330⟩,
  ⟨3955808,4211162⟩,
  ⟨3955631,4210994⟩,
  ⟨3955453,4210826⟩,
  ⟨3955276,4210659⟩,
  ⟨3955099,4210491⟩,
  ⟨3954921,4210323⟩,
  ⟨3954744,4210156⟩,
  ⟨3954567,4209988⟩,
  ⟨3954390,4209821⟩,
  ⟨3954213,4209654⟩,
  ⟨3954036,4209486⟩,
  ⟨3953859,4209319⟩,
  ⟨3953682,4209152⟩,
  ⟨3953505,4208985⟩,
  ⟨3953329,4208818⟩,
  ⟨3953152,4208651⟩,
  ⟨3952975,4208484⟩,
  ⟨3952799,4208317⟩,
  ⟨3952622,4208150⟩,
  ⟨3952446,4207983⟩,
  ⟨3952269,4207817⟩,
  ⟨3952093,4207650⟩,
  ⟨3951917,4207484⟩,
  ⟨3951741,4207317⟩,
  ⟨3951564,4207150⟩,
  ⟨3951388,4206984⟩,
  ⟨3951212,4206818⟩,
  ⟨3951036,4206651⟩
]

theorem screenA104000Block02688_02720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02688 screenA104000Boundary02720 screenA104000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2688 screenA104000Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02720_02752 : List CellEndpoint := [
  ⟨3950860,4206485⟩,
  ⟨3950685,4206319⟩,
  ⟨3950509,4206153⟩,
  ⟨3950333,4205987⟩,
  ⟨3950157,4205820⟩,
  ⟨3949982,4205654⟩,
  ⟨3949806,4205488⟩,
  ⟨3949631,4205323⟩,
  ⟨3949455,4205157⟩,
  ⟨3949280,4204991⟩,
  ⟨3949104,4204825⟩,
  ⟨3948929,4204660⟩,
  ⟨3948754,4204494⟩,
  ⟨3948579,4204328⟩,
  ⟨3948404,4204163⟩,
  ⟨3948228,4203997⟩,
  ⟨3948053,4203832⟩,
  ⟨3947879,4203667⟩,
  ⟨3947704,4203501⟩,
  ⟨3947529,4203336⟩,
  ⟨3947354,4203171⟩,
  ⟨3947179,4203006⟩,
  ⟨3947005,4202841⟩,
  ⟨3946830,4202676⟩,
  ⟨3946655,4202511⟩,
  ⟨3946481,4202346⟩,
  ⟨3946306,4202181⟩,
  ⟨3946132,4202016⟩,
  ⟨3945958,4201851⟩,
  ⟨3945784,4201687⟩,
  ⟨3945609,4201522⟩,
  ⟨3945435,4201358⟩
]

theorem screenA104000Block02720_02752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02720 screenA104000Boundary02752 screenA104000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2720 screenA104000Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02752_02784 : List CellEndpoint := [
  ⟨3945261,4201193⟩,
  ⟨3945087,4201029⟩,
  ⟨3944913,4200864⟩,
  ⟨3944739,4200700⟩,
  ⟨3944565,4200535⟩,
  ⟨3944391,4200371⟩,
  ⟨3944218,4200207⟩,
  ⟨3944044,4200043⟩,
  ⟨3943870,4199879⟩,
  ⟨3943697,4199715⟩,
  ⟨3943523,4199551⟩,
  ⟨3943350,4199387⟩,
  ⟨3943176,4199223⟩,
  ⟨3943003,4199059⟩,
  ⟨3942830,4198895⟩,
  ⟨3942656,4198731⟩,
  ⟨3942483,4198568⟩,
  ⟨3942310,4198404⟩,
  ⟨3942137,4198241⟩,
  ⟨3941964,4198077⟩,
  ⟨3941791,4197914⟩,
  ⟨3941618,4197750⟩,
  ⟨3941445,4197587⟩,
  ⟨3941272,4197424⟩,
  ⟨3941099,4197260⟩,
  ⟨3940927,4197097⟩,
  ⟨3940754,4196934⟩,
  ⟨3940581,4196771⟩,
  ⟨3940409,4196608⟩,
  ⟨3940236,4196445⟩,
  ⟨3940064,4196282⟩,
  ⟨3939892,4196119⟩
]

theorem screenA104000Block02752_02784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02752 screenA104000Boundary02784 screenA104000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2752 screenA104000Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02784_02816 : List CellEndpoint := [
  ⟨3939719,4195956⟩,
  ⟨3939547,4195793⟩,
  ⟨3939375,4195631⟩,
  ⟨3939203,4195468⟩,
  ⟨3939031,4195305⟩,
  ⟨3938859,4195143⟩,
  ⟨3938687,4194980⟩,
  ⟨3938515,4194818⟩,
  ⟨3938343,4194656⟩,
  ⟨3938171,4194493⟩,
  ⟨3937999,4194331⟩,
  ⟨3937827,4194169⟩,
  ⟨3937656,4194006⟩,
  ⟨3937484,4193844⟩,
  ⟨3937313,4193682⟩,
  ⟨3937141,4193520⟩,
  ⟨3936970,4193358⟩,
  ⟨3936798,4193196⟩,
  ⟨3936627,4193034⟩,
  ⟨3936456,4192873⟩,
  ⟨3936284,4192711⟩,
  ⟨3936113,4192549⟩,
  ⟨3935942,4192387⟩,
  ⟨3935771,4192226⟩,
  ⟨3935600,4192064⟩,
  ⟨3935429,4191903⟩,
  ⟨3935258,4191741⟩,
  ⟨3935087,4191580⟩,
  ⟨3934917,4191418⟩,
  ⟨3934746,4191257⟩,
  ⟨3934575,4191096⟩,
  ⟨3934405,4190935⟩
]

theorem screenA104000Block02784_02816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02784 screenA104000Boundary02816 screenA104000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2784 screenA104000Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02816_02848 : List CellEndpoint := [
  ⟨3934234,4190773⟩,
  ⟨3934063,4190612⟩,
  ⟨3933893,4190451⟩,
  ⟨3933723,4190290⟩,
  ⟨3933552,4190129⟩,
  ⟨3933382,4189968⟩,
  ⟨3933212,4189808⟩,
  ⟨3933041,4189647⟩,
  ⟨3932871,4189486⟩,
  ⟨3932701,4189325⟩,
  ⟨3932531,4189165⟩,
  ⟨3932361,4189004⟩,
  ⟨3932191,4188844⟩,
  ⟨3932021,4188683⟩,
  ⟨3931852,4188523⟩,
  ⟨3931682,4188362⟩,
  ⟨3931512,4188202⟩,
  ⟨3931342,4188042⟩,
  ⟨3931173,4187881⟩,
  ⟨3931003,4187721⟩,
  ⟨3930834,4187561⟩,
  ⟨3930664,4187401⟩,
  ⟨3930495,4187241⟩,
  ⟨3930326,4187081⟩,
  ⟨3930156,4186921⟩,
  ⟨3929987,4186761⟩,
  ⟨3929818,4186601⟩,
  ⟨3929649,4186442⟩,
  ⟨3929480,4186282⟩,
  ⟨3929311,4186122⟩,
  ⟨3929142,4185963⟩,
  ⟨3928973,4185803⟩
]

theorem screenA104000Block02816_02848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02816 screenA104000Boundary02848 screenA104000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2816 screenA104000Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02848_02880 : List CellEndpoint := [
  ⟨3928804,4185644⟩,
  ⟨3928635,4185484⟩,
  ⟨3928466,4185325⟩,
  ⟨3928298,4185165⟩,
  ⟨3928129,4185006⟩,
  ⟨3927960,4184847⟩,
  ⟨3927792,4184687⟩,
  ⟨3927623,4184528⟩,
  ⟨3927455,4184369⟩,
  ⟨3927286,4184210⟩,
  ⟨3927118,4184051⟩,
  ⟨3926950,4183892⟩,
  ⟨3926781,4183733⟩,
  ⟨3926613,4183574⟩,
  ⟨3926445,4183416⟩,
  ⟨3926277,4183257⟩,
  ⟨3926109,4183098⟩,
  ⟨3925941,4182939⟩,
  ⟨3925773,4182781⟩,
  ⟨3925605,4182622⟩,
  ⟨3925437,4182464⟩,
  ⟨3925270,4182305⟩,
  ⟨3925102,4182147⟩,
  ⟨3924934,4181988⟩,
  ⟨3924767,4181830⟩,
  ⟨3924599,4181672⟩,
  ⟨3924432,4181514⟩,
  ⟨3924264,4181355⟩,
  ⟨3924097,4181197⟩,
  ⟨3923929,4181039⟩,
  ⟨3923762,4180881⟩,
  ⟨3923595,4180723⟩
]

theorem screenA104000Block02848_02880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02848 screenA104000Boundary02880 screenA104000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2848 screenA104000Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02880_02912 : List CellEndpoint := [
  ⟨3923428,4180565⟩,
  ⟨3923260,4180407⟩,
  ⟨3923093,4180250⟩,
  ⟨3922926,4180092⟩,
  ⟨3922759,4179934⟩,
  ⟨3922592,4179776⟩,
  ⟨3922426,4179619⟩,
  ⟨3922259,4179461⟩,
  ⟨3922092,4179304⟩,
  ⟨3921925,4179146⟩,
  ⟨3921758,4178989⟩,
  ⟨3921592,4178831⟩,
  ⟨3921425,4178674⟩,
  ⟨3921259,4178517⟩,
  ⟨3921092,4178360⟩,
  ⟨3920926,4178202⟩,
  ⟨3920759,4178045⟩,
  ⟨3920593,4177888⟩,
  ⟨3920427,4177731⟩,
  ⟨3920261,4177574⟩,
  ⟨3920094,4177417⟩,
  ⟨3919928,4177260⟩,
  ⟨3919762,4177103⟩,
  ⟨3919596,4176947⟩,
  ⟨3919430,4176790⟩,
  ⟨3919264,4176633⟩,
  ⟨3919098,4176477⟩,
  ⟨3918933,4176320⟩,
  ⟨3918767,4176163⟩,
  ⟨3918601,4176007⟩,
  ⟨3918435,4175850⟩,
  ⟨3918270,4175694⟩
]

theorem screenA104000Block02880_02912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02880 screenA104000Boundary02912 screenA104000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2880 screenA104000Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02912_02944 : List CellEndpoint := [
  ⟨3918104,4175538⟩,
  ⟨3917939,4175381⟩,
  ⟨3917773,4175225⟩,
  ⟨3917608,4175069⟩,
  ⟨3917443,4174913⟩,
  ⟨3917277,4174757⟩,
  ⟨3917112,4174601⟩,
  ⟨3916947,4174444⟩,
  ⟨3916782,4174289⟩,
  ⟨3916616,4174133⟩,
  ⟨3916451,4173977⟩,
  ⟨3916286,4173821⟩,
  ⟨3916121,4173665⟩,
  ⟨3915957,4173509⟩,
  ⟨3915792,4173354⟩,
  ⟨3915627,4173198⟩,
  ⟨3915462,4173042⟩,
  ⟨3915297,4172887⟩,
  ⟨3915133,4172731⟩,
  ⟨3914968,4172576⟩,
  ⟨3914804,4172421⟩,
  ⟨3914639,4172265⟩,
  ⟨3914475,4172110⟩,
  ⟨3914310,4171955⟩,
  ⟨3914146,4171799⟩,
  ⟨3913982,4171644⟩,
  ⟨3913817,4171489⟩,
  ⟨3913653,4171334⟩,
  ⟨3913489,4171179⟩,
  ⟨3913325,4171024⟩,
  ⟨3913161,4170869⟩,
  ⟨3912997,4170714⟩
]

theorem screenA104000Block02912_02944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02912 screenA104000Boundary02944 screenA104000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2912 screenA104000Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02944_02976 : List CellEndpoint := [
  ⟨3912833,4170560⟩,
  ⟨3912669,4170405⟩,
  ⟨3912505,4170250⟩,
  ⟨3912341,4170095⟩,
  ⟨3912177,4169941⟩,
  ⟨3912014,4169786⟩,
  ⟨3911850,4169632⟩,
  ⟨3911686,4169477⟩,
  ⟨3911523,4169323⟩,
  ⟨3911359,4169168⟩,
  ⟨3911196,4169014⟩,
  ⟨3911032,4168860⟩,
  ⟨3910869,4168705⟩,
  ⟨3910706,4168551⟩,
  ⟨3910542,4168397⟩,
  ⟨3910379,4168243⟩,
  ⟨3910216,4168089⟩,
  ⟨3910053,4167935⟩,
  ⟨3909890,4167781⟩,
  ⟨3909727,4167627⟩,
  ⟨3909564,4167473⟩,
  ⟨3909401,4167319⟩,
  ⟨3909238,4167165⟩,
  ⟨3909075,4167012⟩,
  ⟨3908912,4166858⟩,
  ⟨3908750,4166704⟩,
  ⟨3908587,4166551⟩,
  ⟨3908424,4166397⟩,
  ⟨3908262,4166243⟩,
  ⟨3908099,4166090⟩,
  ⟨3907937,4165937⟩,
  ⟨3907774,4165783⟩
]

theorem screenA104000Block02944_02976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02944 screenA104000Boundary02976 screenA104000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2944 screenA104000Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02976_03008 : List CellEndpoint := [
  ⟨3907612,4165630⟩,
  ⟨3907450,4165477⟩,
  ⟨3907287,4165323⟩,
  ⟨3907125,4165170⟩,
  ⟨3906963,4165017⟩,
  ⟨3906801,4164864⟩,
  ⟨3906638,4164711⟩,
  ⟨3906476,4164558⟩,
  ⟨3906314,4164405⟩,
  ⟨3906152,4164252⟩,
  ⟨3905991,4164099⟩,
  ⟨3905829,4163946⟩,
  ⟨3905667,4163794⟩,
  ⟨3905505,4163641⟩,
  ⟨3905343,4163488⟩,
  ⟨3905182,4163336⟩,
  ⟨3905020,4163183⟩,
  ⟨3904859,4163030⟩,
  ⟨3904697,4162878⟩,
  ⟨3904535,4162725⟩,
  ⟨3904374,4162573⟩,
  ⟨3904213,4162421⟩,
  ⟨3904051,4162268⟩,
  ⟨3903890,4162116⟩,
  ⟨3903729,4161964⟩,
  ⟨3903568,4161812⟩,
  ⟨3903406,4161660⟩,
  ⟨3903245,4161508⟩,
  ⟨3903084,4161355⟩,
  ⟨3902923,4161203⟩,
  ⟨3902762,4161052⟩,
  ⟨3902601,4160900⟩
]

theorem screenA104000Block02976_03008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02976 screenA104000Boundary03008 screenA104000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2976 screenA104000Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03008_03040 : List CellEndpoint := [
  ⟨3902441,4160748⟩,
  ⟨3902280,4160596⟩,
  ⟨3902119,4160444⟩,
  ⟨3901958,4160292⟩,
  ⟨3901798,4160141⟩,
  ⟨3901637,4159989⟩,
  ⟨3901476,4159838⟩,
  ⟨3901316,4159686⟩,
  ⟨3901155,4159535⟩,
  ⟨3900995,4159383⟩,
  ⟨3900835,4159232⟩,
  ⟨3900674,4159080⟩,
  ⟨3900514,4158929⟩,
  ⟨3900354,4158778⟩,
  ⟨3900194,4158627⟩,
  ⟨3900033,4158475⟩,
  ⟨3899873,4158324⟩,
  ⟨3899713,4158173⟩,
  ⟨3899553,4158022⟩,
  ⟨3899393,4157871⟩,
  ⟨3899233,4157720⟩,
  ⟨3899073,4157569⟩,
  ⟨3898914,4157418⟩,
  ⟨3898754,4157268⟩,
  ⟨3898594,4157117⟩,
  ⟨3898434,4156966⟩,
  ⟨3898275,4156815⟩,
  ⟨3898115,4156665⟩,
  ⟨3897956,4156514⟩,
  ⟨3897796,4156364⟩,
  ⟨3897637,4156213⟩,
  ⟨3897477,4156063⟩
]

theorem screenA104000Block03008_03040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03008 screenA104000Boundary03040 screenA104000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3008 screenA104000Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03040_03072 : List CellEndpoint := [
  ⟨3897318,4155912⟩,
  ⟨3897159,4155762⟩,
  ⟨3896999,4155611⟩,
  ⟨3896840,4155461⟩,
  ⟨3896681,4155311⟩,
  ⟨3896522,4155161⟩,
  ⟨3896363,4155011⟩,
  ⟨3896204,4154861⟩,
  ⟨3896045,4154710⟩,
  ⟨3895886,4154560⟩,
  ⟨3895727,4154410⟩,
  ⟨3895568,4154261⟩,
  ⟨3895409,4154111⟩,
  ⟨3895251,4153961⟩,
  ⟨3895092,4153811⟩,
  ⟨3894933,4153661⟩,
  ⟨3894775,4153512⟩,
  ⟨3894616,4153362⟩,
  ⟨3894457,4153212⟩,
  ⟨3894299,4153063⟩,
  ⟨3894141,4152913⟩,
  ⟨3893982,4152764⟩,
  ⟨3893824,4152614⟩,
  ⟨3893666,4152465⟩,
  ⟨3893507,4152315⟩,
  ⟨3893349,4152166⟩,
  ⟨3893191,4152017⟩,
  ⟨3893033,4151868⟩,
  ⟨3892875,4151718⟩,
  ⟨3892717,4151569⟩,
  ⟨3892559,4151420⟩,
  ⟨3892401,4151271⟩
]

theorem screenA104000Block03040_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03040 screenA104000Boundary03072 screenA104000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3040 screenA104000Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02560_02624 : List CellEndpoint := screenA104000Rows02560_02592++screenA104000Rows02592_02624
theorem screenA104000Block02560_02624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02560 screenA104000Boundary02624 screenA104000Rows02560_02624 :=
  screenA104000Block02560_02592.append screenA104000Block02592_02624

def screenA104000Rows02624_02688 : List CellEndpoint := screenA104000Rows02624_02656++screenA104000Rows02656_02688
theorem screenA104000Block02624_02688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02624 screenA104000Boundary02688 screenA104000Rows02624_02688 :=
  screenA104000Block02624_02656.append screenA104000Block02656_02688

def screenA104000Rows02560_02688 : List CellEndpoint := screenA104000Rows02560_02624++screenA104000Rows02624_02688
theorem screenA104000Block02560_02688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02560 screenA104000Boundary02688 screenA104000Rows02560_02688 :=
  screenA104000Block02560_02624.append screenA104000Block02624_02688

def screenA104000Rows02688_02752 : List CellEndpoint := screenA104000Rows02688_02720++screenA104000Rows02720_02752
theorem screenA104000Block02688_02752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02688 screenA104000Boundary02752 screenA104000Rows02688_02752 :=
  screenA104000Block02688_02720.append screenA104000Block02720_02752

def screenA104000Rows02752_02816 : List CellEndpoint := screenA104000Rows02752_02784++screenA104000Rows02784_02816
theorem screenA104000Block02752_02816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02752 screenA104000Boundary02816 screenA104000Rows02752_02816 :=
  screenA104000Block02752_02784.append screenA104000Block02784_02816

def screenA104000Rows02688_02816 : List CellEndpoint := screenA104000Rows02688_02752++screenA104000Rows02752_02816
theorem screenA104000Block02688_02816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02688 screenA104000Boundary02816 screenA104000Rows02688_02816 :=
  screenA104000Block02688_02752.append screenA104000Block02752_02816

def screenA104000Rows02560_02816 : List CellEndpoint := screenA104000Rows02560_02688++screenA104000Rows02688_02816
theorem screenA104000Block02560_02816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02560 screenA104000Boundary02816 screenA104000Rows02560_02816 :=
  screenA104000Block02560_02688.append screenA104000Block02688_02816

def screenA104000Rows02816_02880 : List CellEndpoint := screenA104000Rows02816_02848++screenA104000Rows02848_02880
theorem screenA104000Block02816_02880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02816 screenA104000Boundary02880 screenA104000Rows02816_02880 :=
  screenA104000Block02816_02848.append screenA104000Block02848_02880

def screenA104000Rows02880_02944 : List CellEndpoint := screenA104000Rows02880_02912++screenA104000Rows02912_02944
theorem screenA104000Block02880_02944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02880 screenA104000Boundary02944 screenA104000Rows02880_02944 :=
  screenA104000Block02880_02912.append screenA104000Block02912_02944

def screenA104000Rows02816_02944 : List CellEndpoint := screenA104000Rows02816_02880++screenA104000Rows02880_02944
theorem screenA104000Block02816_02944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02816 screenA104000Boundary02944 screenA104000Rows02816_02944 :=
  screenA104000Block02816_02880.append screenA104000Block02880_02944

def screenA104000Rows02944_03008 : List CellEndpoint := screenA104000Rows02944_02976++screenA104000Rows02976_03008
theorem screenA104000Block02944_03008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02944 screenA104000Boundary03008 screenA104000Rows02944_03008 :=
  screenA104000Block02944_02976.append screenA104000Block02976_03008

def screenA104000Rows03008_03072 : List CellEndpoint := screenA104000Rows03008_03040++screenA104000Rows03040_03072
theorem screenA104000Block03008_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03008 screenA104000Boundary03072 screenA104000Rows03008_03072 :=
  screenA104000Block03008_03040.append screenA104000Block03040_03072

def screenA104000Rows02944_03072 : List CellEndpoint := screenA104000Rows02944_03008++screenA104000Rows03008_03072
theorem screenA104000Block02944_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02944 screenA104000Boundary03072 screenA104000Rows02944_03072 :=
  screenA104000Block02944_03008.append screenA104000Block03008_03072

def screenA104000Rows02816_03072 : List CellEndpoint := screenA104000Rows02816_02944++screenA104000Rows02944_03072
theorem screenA104000Block02816_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02816 screenA104000Boundary03072 screenA104000Rows02816_03072 :=
  screenA104000Block02816_02944.append screenA104000Block02944_03072

def screenA104000Rows02560_03072 : List CellEndpoint := screenA104000Rows02560_02816++screenA104000Rows02816_03072
theorem screenA104000Block02560_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02560 screenA104000Boundary03072 screenA104000Rows02560_03072 :=
  screenA104000Block02560_02816.append screenA104000Block02816_03072

end V8.RealModel.ScreenGrid
