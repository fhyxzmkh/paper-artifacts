import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows02560_02592 : List CellEndpoint := [
  ⟨4011402,4263736⟩,
  ⟨4011218,4263562⟩,
  ⟨4011033,4263387⟩,
  ⟨4010849,4263213⟩,
  ⟨4010665,4263039⟩,
  ⟨4010481,4262865⟩,
  ⟨4010297,4262691⟩,
  ⟨4010113,4262516⟩,
  ⟨4009929,4262342⟩,
  ⟨4009746,4262168⟩,
  ⟨4009562,4261995⟩,
  ⟨4009378,4261821⟩,
  ⟨4009195,4261647⟩,
  ⟨4009011,4261473⟩,
  ⟨4008828,4261300⟩,
  ⟨4008644,4261126⟩,
  ⟨4008461,4260952⟩,
  ⟨4008277,4260779⟩,
  ⟨4008094,4260606⟩,
  ⟨4007911,4260432⟩,
  ⟨4007728,4260259⟩,
  ⟨4007545,4260086⟩,
  ⟨4007362,4259913⟩,
  ⟨4007179,4259739⟩,
  ⟨4006996,4259566⟩,
  ⟨4006814,4259393⟩,
  ⟨4006631,4259221⟩,
  ⟨4006448,4259048⟩,
  ⟨4006266,4258875⟩,
  ⟨4006083,4258702⟩,
  ⟨4005901,4258529⟩,
  ⟨4005718,4258357⟩
]

theorem screenA118500Block02560_02592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02560 screenA118500Boundary02592 screenA118500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2560 screenA118500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02592_02624 : List CellEndpoint := [
  ⟨4005536,4258184⟩,
  ⟨4005354,4258012⟩,
  ⟨4005171,4257839⟩,
  ⟨4004989,4257667⟩,
  ⟨4004807,4257495⟩,
  ⟨4004625,4257322⟩,
  ⟨4004443,4257150⟩,
  ⟨4004261,4256978⟩,
  ⟨4004079,4256806⟩,
  ⟨4003898,4256634⟩,
  ⟨4003716,4256462⟩,
  ⟨4003534,4256290⟩,
  ⟨4003353,4256118⟩,
  ⟨4003171,4255946⟩,
  ⟨4002990,4255775⟩,
  ⟨4002808,4255603⟩,
  ⟨4002627,4255431⟩,
  ⟨4002446,4255260⟩,
  ⟨4002264,4255088⟩,
  ⟨4002083,4254917⟩,
  ⟨4001902,4254746⟩,
  ⟨4001721,4254574⟩,
  ⟨4001540,4254403⟩,
  ⟨4001359,4254232⟩,
  ⟨4001179,4254061⟩,
  ⟨4000998,4253890⟩,
  ⟨4000817,4253719⟩,
  ⟨4000636,4253548⟩,
  ⟨4000456,4253377⟩,
  ⟨4000275,4253206⟩,
  ⟨4000095,4253035⟩,
  ⟨3999914,4252865⟩
]

theorem screenA118500Block02592_02624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02592 screenA118500Boundary02624 screenA118500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2592 screenA118500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02624_02656 : List CellEndpoint := [
  ⟨3999734,4252694⟩,
  ⟨3999554,4252523⟩,
  ⟨3999373,4252353⟩,
  ⟨3999193,4252182⟩,
  ⟨3999013,4252012⟩,
  ⟨3998833,4251841⟩,
  ⟨3998653,4251671⟩,
  ⟨3998473,4251501⟩,
  ⟨3998293,4251331⟩,
  ⟨3998114,4251161⟩,
  ⟨3997934,4250991⟩,
  ⟨3997754,4250821⟩,
  ⟨3997575,4250651⟩,
  ⟨3997395,4250481⟩,
  ⟨3997216,4250311⟩,
  ⟨3997036,4250141⟩,
  ⟨3996857,4249971⟩,
  ⟨3996677,4249802⟩,
  ⟨3996498,4249632⟩,
  ⟨3996319,4249463⟩,
  ⟨3996140,4249293⟩,
  ⟨3995961,4249124⟩,
  ⟨3995782,4248954⟩,
  ⟨3995603,4248785⟩,
  ⟨3995424,4248616⟩,
  ⟨3995245,4248447⟩,
  ⟨3995066,4248277⟩,
  ⟨3994888,4248108⟩,
  ⟨3994709,4247939⟩,
  ⟨3994530,4247770⟩,
  ⟨3994352,4247601⟩,
  ⟨3994173,4247433⟩
]

theorem screenA118500Block02624_02656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02624 screenA118500Boundary02656 screenA118500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2624 screenA118500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02656_02688 : List CellEndpoint := [
  ⟨3993995,4247264⟩,
  ⟨3993817,4247095⟩,
  ⟨3993638,4246926⟩,
  ⟨3993460,4246758⟩,
  ⟨3993282,4246589⟩,
  ⟨3993104,4246421⟩,
  ⟨3992926,4246252⟩,
  ⟨3992748,4246084⟩,
  ⟨3992570,4245915⟩,
  ⟨3992392,4245747⟩,
  ⟨3992214,4245579⟩,
  ⟨3992036,4245411⟩,
  ⟨3991859,4245243⟩,
  ⟨3991681,4245075⟩,
  ⟨3991504,4244907⟩,
  ⟨3991326,4244739⟩,
  ⟨3991149,4244571⟩,
  ⟨3990971,4244403⟩,
  ⟨3990794,4244235⟩,
  ⟨3990617,4244067⟩,
  ⟨3990439,4243900⟩,
  ⟨3990262,4243732⟩,
  ⟨3990085,4243565⟩,
  ⟨3989908,4243397⟩,
  ⟨3989731,4243230⟩,
  ⟨3989554,4243062⟩,
  ⟨3989377,4242895⟩,
  ⟨3989201,4242728⟩,
  ⟨3989024,4242561⟩,
  ⟨3988847,4242393⟩,
  ⟨3988670,4242226⟩,
  ⟨3988494,4242059⟩
]

theorem screenA118500Block02656_02688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02656 screenA118500Boundary02688 screenA118500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2656 screenA118500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02688_02720 : List CellEndpoint := [
  ⟨3988317,4241892⟩,
  ⟨3988141,4241725⟩,
  ⟨3987965,4241559⟩,
  ⟨3987788,4241392⟩,
  ⟨3987612,4241225⟩,
  ⟨3987436,4241058⟩,
  ⟨3987260,4240892⟩,
  ⟨3987083,4240725⟩,
  ⟨3986907,4240559⟩,
  ⟨3986731,4240392⟩,
  ⟨3986555,4240226⟩,
  ⟨3986380,4240059⟩,
  ⟨3986204,4239893⟩,
  ⟨3986028,4239727⟩,
  ⟨3985852,4239561⟩,
  ⟨3985677,4239394⟩,
  ⟨3985501,4239228⟩,
  ⟨3985326,4239062⟩,
  ⟨3985150,4238896⟩,
  ⟨3984975,4238730⟩,
  ⟨3984799,4238565⟩,
  ⟨3984624,4238399⟩,
  ⟨3984449,4238233⟩,
  ⟨3984274,4238067⟩,
  ⟨3984099,4237902⟩,
  ⟨3983924,4237736⟩,
  ⟨3983749,4237571⟩,
  ⟨3983574,4237405⟩,
  ⟨3983399,4237240⟩,
  ⟨3983224,4237074⟩,
  ⟨3983049,4236909⟩,
  ⟨3982874,4236744⟩
]

theorem screenA118500Block02688_02720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02688 screenA118500Boundary02720 screenA118500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2688 screenA118500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02720_02752 : List CellEndpoint := [
  ⟨3982700,4236578⟩,
  ⟨3982525,4236413⟩,
  ⟨3982351,4236248⟩,
  ⟨3982176,4236083⟩,
  ⟨3982002,4235918⟩,
  ⟨3981827,4235753⟩,
  ⟨3981653,4235588⟩,
  ⟨3981479,4235424⟩,
  ⟨3981305,4235259⟩,
  ⟨3981130,4235094⟩,
  ⟨3980956,4234929⟩,
  ⟨3980782,4234765⟩,
  ⟨3980608,4234600⟩,
  ⟨3980434,4234436⟩,
  ⟨3980261,4234271⟩,
  ⟨3980087,4234107⟩,
  ⟨3979913,4233943⟩,
  ⟨3979739,4233778⟩,
  ⟨3979566,4233614⟩,
  ⟨3979392,4233450⟩,
  ⟨3979219,4233286⟩,
  ⟨3979045,4233122⟩,
  ⟨3978872,4232958⟩,
  ⟨3978698,4232794⟩,
  ⟨3978525,4232630⟩,
  ⟨3978352,4232466⟩,
  ⟨3978179,4232302⟩,
  ⟨3978006,4232139⟩,
  ⟨3977832,4231975⟩,
  ⟨3977659,4231811⟩,
  ⟨3977487,4231648⟩,
  ⟨3977314,4231484⟩
]

theorem screenA118500Block02720_02752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02720 screenA118500Boundary02752 screenA118500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2720 screenA118500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02752_02784 : List CellEndpoint := [
  ⟨3977141,4231321⟩,
  ⟨3976968,4231157⟩,
  ⟨3976795,4230994⟩,
  ⟨3976623,4230831⟩,
  ⟨3976450,4230667⟩,
  ⟨3976277,4230504⟩,
  ⟨3976105,4230341⟩,
  ⟨3975932,4230178⟩,
  ⟨3975760,4230015⟩,
  ⟨3975588,4229852⟩,
  ⟨3975415,4229689⟩,
  ⟨3975243,4229526⟩,
  ⟨3975071,4229363⟩,
  ⟨3974899,4229201⟩,
  ⟨3974727,4229038⟩,
  ⟨3974555,4228875⟩,
  ⟨3974383,4228713⟩,
  ⟨3974211,4228550⟩,
  ⟨3974039,4228388⟩,
  ⟨3973867,4228225⟩,
  ⟨3973696,4228063⟩,
  ⟨3973524,4227900⟩,
  ⟨3973352,4227738⟩,
  ⟨3973181,4227576⟩,
  ⟨3973009,4227414⟩,
  ⟨3972838,4227251⟩,
  ⟨3972666,4227089⟩,
  ⟨3972495,4226927⟩,
  ⟨3972324,4226765⟩,
  ⟨3972153,4226603⟩,
  ⟨3971981,4226442⟩,
  ⟨3971810,4226280⟩
]

theorem screenA118500Block02752_02784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02752 screenA118500Boundary02784 screenA118500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2752 screenA118500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02784_02816 : List CellEndpoint := [
  ⟨3971639,4226118⟩,
  ⟨3971468,4225956⟩,
  ⟨3971297,4225795⟩,
  ⟨3971126,4225633⟩,
  ⟨3970955,4225471⟩,
  ⟨3970785,4225310⟩,
  ⟨3970614,4225149⟩,
  ⟨3970443,4224987⟩,
  ⟨3970273,4224826⟩,
  ⟨3970102,4224664⟩,
  ⟨3969931,4224503⟩,
  ⟨3969761,4224342⟩,
  ⟨3969591,4224181⟩,
  ⟨3969420,4224020⟩,
  ⟨3969250,4223859⟩,
  ⟨3969080,4223698⟩,
  ⟨3968909,4223537⟩,
  ⟨3968739,4223376⟩,
  ⟨3968569,4223215⟩,
  ⟨3968399,4223054⟩,
  ⟨3968229,4222894⟩,
  ⟨3968059,4222733⟩,
  ⟨3967889,4222572⟩,
  ⟨3967720,4222412⟩,
  ⟨3967550,4222251⟩,
  ⟨3967380,4222091⟩,
  ⟨3967210,4221930⟩,
  ⟨3967041,4221770⟩,
  ⟨3966871,4221610⟩,
  ⟨3966702,4221449⟩,
  ⟨3966532,4221289⟩,
  ⟨3966363,4221129⟩
]

theorem screenA118500Block02784_02816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02784 screenA118500Boundary02816 screenA118500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2784 screenA118500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02816_02848 : List CellEndpoint := [
  ⟨3966194,4220969⟩,
  ⟨3966024,4220809⟩,
  ⟨3965855,4220649⟩,
  ⟨3965686,4220489⟩,
  ⟨3965517,4220329⟩,
  ⟨3965348,4220169⟩,
  ⟨3965179,4220009⟩,
  ⟨3965010,4219850⟩,
  ⟨3964841,4219690⟩,
  ⟨3964672,4219530⟩,
  ⟨3964503,4219371⟩,
  ⟨3964334,4219211⟩,
  ⟨3964166,4219052⟩,
  ⟨3963997,4218892⟩,
  ⟨3963828,4218733⟩,
  ⟨3963660,4218573⟩,
  ⟨3963491,4218414⟩,
  ⟨3963323,4218255⟩,
  ⟨3963155,4218096⟩,
  ⟨3962986,4217937⟩,
  ⟨3962818,4217778⟩,
  ⟨3962650,4217619⟩,
  ⟨3962482,4217460⟩,
  ⟨3962314,4217301⟩,
  ⟨3962146,4217142⟩,
  ⟨3961978,4216983⟩,
  ⟨3961810,4216824⟩,
  ⟨3961642,4216665⟩,
  ⟨3961474,4216507⟩,
  ⟨3961306,4216348⟩,
  ⟨3961138,4216189⟩,
  ⟨3960971,4216031⟩
]

theorem screenA118500Block02816_02848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02816 screenA118500Boundary02848 screenA118500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2816 screenA118500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02848_02880 : List CellEndpoint := [
  ⟨3960803,4215872⟩,
  ⟨3960635,4215714⟩,
  ⟨3960468,4215556⟩,
  ⟨3960300,4215397⟩,
  ⟨3960133,4215239⟩,
  ⟨3959966,4215081⟩,
  ⟨3959798,4214923⟩,
  ⟨3959631,4214764⟩,
  ⟨3959464,4214606⟩,
  ⟨3959297,4214448⟩,
  ⟨3959129,4214290⟩,
  ⟨3958962,4214132⟩,
  ⟨3958795,4213975⟩,
  ⟨3958628,4213817⟩,
  ⟨3958461,4213659⟩,
  ⟨3958295,4213501⟩,
  ⟨3958128,4213344⟩,
  ⟨3957961,4213186⟩,
  ⟨3957794,4213028⟩,
  ⟨3957628,4212871⟩,
  ⟨3957461,4212713⟩,
  ⟨3957295,4212556⟩,
  ⟨3957128,4212399⟩,
  ⟨3956962,4212241⟩,
  ⟨3956795,4212084⟩,
  ⟨3956629,4211927⟩,
  ⟨3956463,4211769⟩,
  ⟨3956296,4211612⟩,
  ⟨3956130,4211455⟩,
  ⟨3955964,4211298⟩,
  ⟨3955798,4211141⟩,
  ⟨3955632,4210984⟩
]

theorem screenA118500Block02848_02880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02848 screenA118500Boundary02880 screenA118500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2848 screenA118500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02880_02912 : List CellEndpoint := [
  ⟨3955466,4210827⟩,
  ⟨3955300,4210671⟩,
  ⟨3955134,4210514⟩,
  ⟨3954968,4210357⟩,
  ⟨3954803,4210200⟩,
  ⟨3954637,4210044⟩,
  ⟨3954471,4209887⟩,
  ⟨3954306,4209731⟩,
  ⟨3954140,4209574⟩,
  ⟨3953974,4209418⟩,
  ⟨3953809,4209261⟩,
  ⟨3953644,4209105⟩,
  ⟨3953478,4208949⟩,
  ⟨3953313,4208792⟩,
  ⟨3953148,4208636⟩,
  ⟨3952982,4208480⟩,
  ⟨3952817,4208324⟩,
  ⟨3952652,4208168⟩,
  ⟨3952487,4208012⟩,
  ⟨3952322,4207856⟩,
  ⟨3952157,4207700⟩,
  ⟨3951992,4207544⟩,
  ⟨3951827,4207388⟩,
  ⟨3951663,4207232⟩,
  ⟨3951498,4207077⟩,
  ⟨3951333,4206921⟩,
  ⟨3951168,4206765⟩,
  ⟨3951004,4206610⟩,
  ⟨3950839,4206454⟩,
  ⟨3950675,4206299⟩,
  ⟨3950510,4206143⟩,
  ⟨3950346,4205988⟩
]

theorem screenA118500Block02880_02912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02880 screenA118500Boundary02912 screenA118500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2880 screenA118500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02912_02944 : List CellEndpoint := [
  ⟨3950182,4205833⟩,
  ⟨3950017,4205677⟩,
  ⟨3949853,4205522⟩,
  ⟨3949689,4205367⟩,
  ⟨3949525,4205212⟩,
  ⟨3949361,4205057⟩,
  ⟨3949196,4204902⟩,
  ⟨3949032,4204747⟩,
  ⟨3948869,4204592⟩,
  ⟨3948705,4204437⟩,
  ⟨3948541,4204282⟩,
  ⟨3948377,4204127⟩,
  ⟨3948213,4203972⟩,
  ⟨3948050,4203818⟩,
  ⟨3947886,4203663⟩,
  ⟨3947722,4203508⟩,
  ⟨3947559,4203354⟩,
  ⟨3947395,4203199⟩,
  ⟨3947232,4203045⟩,
  ⟨3947068,4202890⟩,
  ⟨3946905,4202736⟩,
  ⟨3946742,4202582⟩,
  ⟨3946578,4202427⟩,
  ⟨3946415,4202273⟩,
  ⟨3946252,4202119⟩,
  ⟨3946089,4201965⟩,
  ⟨3945926,4201811⟩,
  ⟨3945763,4201657⟩,
  ⟨3945600,4201503⟩,
  ⟨3945437,4201349⟩,
  ⟨3945274,4201195⟩,
  ⟨3945111,4201041⟩
]

theorem screenA118500Block02912_02944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02912 screenA118500Boundary02944 screenA118500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2912 screenA118500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02944_02976 : List CellEndpoint := [
  ⟨3944949,4200887⟩,
  ⟨3944786,4200733⟩,
  ⟨3944623,4200580⟩,
  ⟨3944461,4200426⟩,
  ⟨3944298,4200272⟩,
  ⟨3944136,4200119⟩,
  ⟨3943973,4199965⟩,
  ⟨3943811,4199812⟩,
  ⟨3943648,4199658⟩,
  ⟨3943486,4199505⟩,
  ⟨3943324,4199352⟩,
  ⟨3943161,4199198⟩,
  ⟨3942999,4199045⟩,
  ⟨3942837,4198892⟩,
  ⟨3942675,4198739⟩,
  ⟨3942513,4198586⟩,
  ⟨3942351,4198433⟩,
  ⟨3942189,4198280⟩,
  ⟨3942027,4198127⟩,
  ⟨3941865,4197974⟩,
  ⟨3941704,4197821⟩,
  ⟨3941542,4197668⟩,
  ⟨3941380,4197515⟩,
  ⟨3941219,4197362⟩,
  ⟨3941057,4197210⟩,
  ⟨3940896,4197057⟩,
  ⟨3940734,4196905⟩,
  ⟨3940573,4196752⟩,
  ⟨3940411,4196599⟩,
  ⟨3940250,4196447⟩,
  ⟨3940089,4196295⟩,
  ⟨3939927,4196142⟩
]

theorem screenA118500Block02944_02976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02944 screenA118500Boundary02976 screenA118500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2944 screenA118500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02976_03008 : List CellEndpoint := [
  ⟨3939766,4195990⟩,
  ⟨3939605,4195838⟩,
  ⟨3939444,4195685⟩,
  ⟨3939283,4195533⟩,
  ⟨3939122,4195381⟩,
  ⟨3938961,4195229⟩,
  ⟨3938800,4195077⟩,
  ⟨3938639,4194925⟩,
  ⟨3938478,4194773⟩,
  ⟨3938317,4194621⟩,
  ⟨3938157,4194469⟩,
  ⟨3937996,4194317⟩,
  ⟨3937835,4194166⟩,
  ⟨3937675,4194014⟩,
  ⟨3937514,4193862⟩,
  ⟨3937354,4193711⟩,
  ⟨3937193,4193559⟩,
  ⟨3937033,4193408⟩,
  ⟨3936873,4193256⟩,
  ⟨3936712,4193105⟩,
  ⟨3936552,4192953⟩,
  ⟨3936392,4192802⟩,
  ⟨3936232,4192651⟩,
  ⟨3936072,4192499⟩,
  ⟨3935912,4192348⟩,
  ⟨3935752,4192197⟩,
  ⟨3935592,4192046⟩,
  ⟨3935432,4191895⟩,
  ⟨3935272,4191744⟩,
  ⟨3935112,4191593⟩,
  ⟨3934952,4191442⟩,
  ⟨3934793,4191291⟩
]

theorem screenA118500Block02976_03008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02976 screenA118500Boundary03008 screenA118500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2976 screenA118500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03008_03040 : List CellEndpoint := [
  ⟨3934633,4191140⟩,
  ⟨3934473,4190989⟩,
  ⟨3934314,4190838⟩,
  ⟨3934154,4190688⟩,
  ⟨3933995,4190537⟩,
  ⟨3933835,4190386⟩,
  ⟨3933676,4190236⟩,
  ⟨3933516,4190085⟩,
  ⟨3933357,4189935⟩,
  ⟨3933198,4189784⟩,
  ⟨3933039,4189634⟩,
  ⟨3932880,4189484⟩,
  ⟨3932720,4189333⟩,
  ⟨3932561,4189183⟩,
  ⟨3932402,4189033⟩,
  ⟨3932243,4188883⟩,
  ⟨3932084,4188732⟩,
  ⟨3931926,4188582⟩,
  ⟨3931767,4188432⟩,
  ⟨3931608,4188282⟩,
  ⟨3931449,4188132⟩,
  ⟨3931291,4187982⟩,
  ⟨3931132,4187833⟩,
  ⟨3930973,4187683⟩,
  ⟨3930815,4187533⟩,
  ⟨3930656,4187383⟩,
  ⟨3930498,4187234⟩,
  ⟨3930339,4187084⟩,
  ⟨3930181,4186934⟩,
  ⟨3930023,4186785⟩,
  ⟨3929864,4186635⟩,
  ⟨3929706,4186486⟩
]

theorem screenA118500Block03008_03040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03008 screenA118500Boundary03040 screenA118500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3008 screenA118500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows03040_03072 : List CellEndpoint := [
  ⟨3929548,4186336⟩,
  ⟨3929390,4186187⟩,
  ⟨3929232,4186038⟩,
  ⟨3929074,4185888⟩,
  ⟨3928916,4185739⟩,
  ⟨3928758,4185590⟩,
  ⟨3928600,4185441⟩,
  ⟨3928442,4185292⟩,
  ⟨3928284,4185143⟩,
  ⟨3928127,4184993⟩,
  ⟨3927969,4184845⟩,
  ⟨3927811,4184696⟩,
  ⟨3927654,4184547⟩,
  ⟨3927496,4184398⟩,
  ⟨3927338,4184249⟩,
  ⟨3927181,4184100⟩,
  ⟨3927023,4183952⟩,
  ⟨3926866,4183803⟩,
  ⟨3926709,4183654⟩,
  ⟨3926551,4183506⟩,
  ⟨3926394,4183357⟩,
  ⟨3926237,4183209⟩,
  ⟨3926080,4183060⟩,
  ⟨3925923,4182912⟩,
  ⟨3925766,4182763⟩,
  ⟨3925609,4182615⟩,
  ⟨3925452,4182467⟩,
  ⟨3925295,4182319⟩,
  ⟨3925138,4182170⟩,
  ⟨3924981,4182022⟩,
  ⟨3924824,4181874⟩,
  ⟨3924667,4181726⟩
]

theorem screenA118500Block03040_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03040 screenA118500Boundary03072 screenA118500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 3040 screenA118500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02560_02624 : List CellEndpoint := screenA118500Rows02560_02592++screenA118500Rows02592_02624
theorem screenA118500Block02560_02624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02560 screenA118500Boundary02624 screenA118500Rows02560_02624 :=
  screenA118500Block02560_02592.append screenA118500Block02592_02624

def screenA118500Rows02624_02688 : List CellEndpoint := screenA118500Rows02624_02656++screenA118500Rows02656_02688
theorem screenA118500Block02624_02688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02624 screenA118500Boundary02688 screenA118500Rows02624_02688 :=
  screenA118500Block02624_02656.append screenA118500Block02656_02688

def screenA118500Rows02560_02688 : List CellEndpoint := screenA118500Rows02560_02624++screenA118500Rows02624_02688
theorem screenA118500Block02560_02688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02560 screenA118500Boundary02688 screenA118500Rows02560_02688 :=
  screenA118500Block02560_02624.append screenA118500Block02624_02688

def screenA118500Rows02688_02752 : List CellEndpoint := screenA118500Rows02688_02720++screenA118500Rows02720_02752
theorem screenA118500Block02688_02752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02688 screenA118500Boundary02752 screenA118500Rows02688_02752 :=
  screenA118500Block02688_02720.append screenA118500Block02720_02752

def screenA118500Rows02752_02816 : List CellEndpoint := screenA118500Rows02752_02784++screenA118500Rows02784_02816
theorem screenA118500Block02752_02816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02752 screenA118500Boundary02816 screenA118500Rows02752_02816 :=
  screenA118500Block02752_02784.append screenA118500Block02784_02816

def screenA118500Rows02688_02816 : List CellEndpoint := screenA118500Rows02688_02752++screenA118500Rows02752_02816
theorem screenA118500Block02688_02816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02688 screenA118500Boundary02816 screenA118500Rows02688_02816 :=
  screenA118500Block02688_02752.append screenA118500Block02752_02816

def screenA118500Rows02560_02816 : List CellEndpoint := screenA118500Rows02560_02688++screenA118500Rows02688_02816
theorem screenA118500Block02560_02816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02560 screenA118500Boundary02816 screenA118500Rows02560_02816 :=
  screenA118500Block02560_02688.append screenA118500Block02688_02816

def screenA118500Rows02816_02880 : List CellEndpoint := screenA118500Rows02816_02848++screenA118500Rows02848_02880
theorem screenA118500Block02816_02880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02816 screenA118500Boundary02880 screenA118500Rows02816_02880 :=
  screenA118500Block02816_02848.append screenA118500Block02848_02880

def screenA118500Rows02880_02944 : List CellEndpoint := screenA118500Rows02880_02912++screenA118500Rows02912_02944
theorem screenA118500Block02880_02944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02880 screenA118500Boundary02944 screenA118500Rows02880_02944 :=
  screenA118500Block02880_02912.append screenA118500Block02912_02944

def screenA118500Rows02816_02944 : List CellEndpoint := screenA118500Rows02816_02880++screenA118500Rows02880_02944
theorem screenA118500Block02816_02944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02816 screenA118500Boundary02944 screenA118500Rows02816_02944 :=
  screenA118500Block02816_02880.append screenA118500Block02880_02944

def screenA118500Rows02944_03008 : List CellEndpoint := screenA118500Rows02944_02976++screenA118500Rows02976_03008
theorem screenA118500Block02944_03008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02944 screenA118500Boundary03008 screenA118500Rows02944_03008 :=
  screenA118500Block02944_02976.append screenA118500Block02976_03008

def screenA118500Rows03008_03072 : List CellEndpoint := screenA118500Rows03008_03040++screenA118500Rows03040_03072
theorem screenA118500Block03008_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03008 screenA118500Boundary03072 screenA118500Rows03008_03072 :=
  screenA118500Block03008_03040.append screenA118500Block03040_03072

def screenA118500Rows02944_03072 : List CellEndpoint := screenA118500Rows02944_03008++screenA118500Rows03008_03072
theorem screenA118500Block02944_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02944 screenA118500Boundary03072 screenA118500Rows02944_03072 :=
  screenA118500Block02944_03008.append screenA118500Block03008_03072

def screenA118500Rows02816_03072 : List CellEndpoint := screenA118500Rows02816_02944++screenA118500Rows02944_03072
theorem screenA118500Block02816_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02816 screenA118500Boundary03072 screenA118500Rows02816_03072 :=
  screenA118500Block02816_02944.append screenA118500Block02944_03072

def screenA118500Rows02560_03072 : List CellEndpoint := screenA118500Rows02560_02816++screenA118500Rows02816_03072
theorem screenA118500Block02560_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02560 screenA118500Boundary03072 screenA118500Rows02560_03072 :=
  screenA118500Block02560_02816.append screenA118500Block02816_03072

end V8.RealModel.ScreenGrid
