import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows02560_02592 : List CellEndpoint := [
  ⟨3997573,4250654⟩,
  ⟨3997388,4250479⟩,
  ⟨3997203,4250304⟩,
  ⟨3997018,4250129⟩,
  ⟨3996834,4249954⟩,
  ⟨3996649,4249780⟩,
  ⟨3996464,4249605⟩,
  ⟨3996280,4249431⟩,
  ⟨3996095,4249256⟩,
  ⟨3995911,4249082⟩,
  ⟨3995727,4248907⟩,
  ⟨3995543,4248733⟩,
  ⟨3995358,4248559⟩,
  ⟨3995174,4248384⟩,
  ⟨3994990,4248210⟩,
  ⟨3994806,4248036⟩,
  ⟨3994622,4247862⟩,
  ⟨3994438,4247688⟩,
  ⟨3994255,4247514⟩,
  ⟨3994071,4247341⟩,
  ⟨3993887,4247167⟩,
  ⟨3993704,4246993⟩,
  ⟨3993520,4246819⟩,
  ⟨3993337,4246646⟩,
  ⟨3993153,4246472⟩,
  ⟨3992970,4246299⟩,
  ⟨3992787,4246125⟩,
  ⟨3992603,4245952⟩,
  ⟨3992420,4245779⟩,
  ⟨3992237,4245606⟩,
  ⟨3992054,4245432⟩,
  ⟨3991871,4245259⟩
]

theorem screenA111900Block02560_02592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02560 screenA111900Boundary02592 screenA111900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2560 screenA111900Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02592_02624 : List CellEndpoint := [
  ⟨3991688,4245086⟩,
  ⟨3991505,4244913⟩,
  ⟨3991323,4244740⟩,
  ⟨3991140,4244567⟩,
  ⟨3990957,4244395⟩,
  ⟨3990775,4244222⟩,
  ⟨3990592,4244049⟩,
  ⟨3990410,4243877⟩,
  ⟨3990227,4243704⟩,
  ⟨3990045,4243532⟩,
  ⟨3989863,4243359⟩,
  ⟨3989680,4243187⟩,
  ⟨3989498,4243014⟩,
  ⟨3989316,4242842⟩,
  ⟨3989134,4242670⟩,
  ⟨3988952,4242498⟩,
  ⟨3988770,4242326⟩,
  ⟨3988588,4242154⟩,
  ⟨3988407,4241982⟩,
  ⟨3988225,4241810⟩,
  ⟨3988043,4241638⟩,
  ⟨3987862,4241466⟩,
  ⟨3987680,4241294⟩,
  ⟨3987499,4241123⟩,
  ⟨3987317,4240951⟩,
  ⟨3987136,4240780⟩,
  ⟨3986955,4240608⟩,
  ⟨3986773,4240437⟩,
  ⟨3986592,4240265⟩,
  ⟨3986411,4240094⟩,
  ⟨3986230,4239923⟩,
  ⟨3986049,4239752⟩
]

theorem screenA111900Block02592_02624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02592 screenA111900Boundary02624 screenA111900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2592 screenA111900Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02624_02656 : List CellEndpoint := [
  ⟨3985868,4239580⟩,
  ⟨3985687,4239409⟩,
  ⟨3985507,4239238⟩,
  ⟨3985326,4239067⟩,
  ⟨3985145,4238896⟩,
  ⟨3984965,4238726⟩,
  ⟨3984784,4238555⟩,
  ⟨3984603,4238384⟩,
  ⟨3984423,4238213⟩,
  ⟨3984243,4238043⟩,
  ⟨3984062,4237872⟩,
  ⟨3983882,4237702⟩,
  ⟨3983702,4237531⟩,
  ⟨3983522,4237361⟩,
  ⟨3983342,4237191⟩,
  ⟨3983162,4237020⟩,
  ⟨3982982,4236850⟩,
  ⟨3982802,4236680⟩,
  ⟨3982622,4236510⟩,
  ⟨3982442,4236340⟩,
  ⟨3982263,4236170⟩,
  ⟨3982083,4236000⟩,
  ⟨3981904,4235830⟩,
  ⟨3981724,4235660⟩,
  ⟨3981545,4235491⟩,
  ⟨3981365,4235321⟩,
  ⟨3981186,4235151⟩,
  ⟨3981007,4234982⟩,
  ⟨3980827,4234812⟩,
  ⟨3980648,4234643⟩,
  ⟨3980469,4234474⟩,
  ⟨3980290,4234304⟩
]

theorem screenA111900Block02624_02656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02624 screenA111900Boundary02656 screenA111900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2624 screenA111900Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02656_02688 : List CellEndpoint := [
  ⟨3980111,4234135⟩,
  ⟨3979932,4233966⟩,
  ⟨3979753,4233797⟩,
  ⟨3979575,4233627⟩,
  ⟨3979396,4233458⟩,
  ⟨3979217,4233289⟩,
  ⟨3979039,4233121⟩,
  ⟨3978860,4232952⟩,
  ⟨3978682,4232783⟩,
  ⟨3978503,4232614⟩,
  ⟨3978325,4232445⟩,
  ⟨3978146,4232277⟩,
  ⟨3977968,4232108⟩,
  ⟨3977790,4231940⟩,
  ⟨3977612,4231771⟩,
  ⟨3977434,4231603⟩,
  ⟨3977256,4231434⟩,
  ⟨3977078,4231266⟩,
  ⟨3976900,4231098⟩,
  ⟨3976722,4230930⟩,
  ⟨3976544,4230762⟩,
  ⟨3976367,4230593⟩,
  ⟨3976189,4230425⟩,
  ⟨3976011,4230257⟩,
  ⟨3975834,4230090⟩,
  ⟨3975656,4229922⟩,
  ⟨3975479,4229754⟩,
  ⟨3975302,4229586⟩,
  ⟨3975124,4229419⟩,
  ⟨3974947,4229251⟩,
  ⟨3974770,4229083⟩,
  ⟨3974593,4228916⟩
]

theorem screenA111900Block02656_02688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02656 screenA111900Boundary02688 screenA111900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2656 screenA111900Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02688_02720 : List CellEndpoint := [
  ⟨3974416,4228748⟩,
  ⟨3974239,4228581⟩,
  ⟨3974062,4228414⟩,
  ⟨3973885,4228246⟩,
  ⟨3973708,4228079⟩,
  ⟨3973531,4227912⟩,
  ⟨3973354,4227745⟩,
  ⟨3973178,4227578⟩,
  ⟨3973001,4227411⟩,
  ⟨3972825,4227244⟩,
  ⟨3972648,4227077⟩,
  ⟨3972472,4226910⟩,
  ⟨3972295,4226743⟩,
  ⟨3972119,4226577⟩,
  ⟨3971943,4226410⟩,
  ⟨3971767,4226243⟩,
  ⟨3971590,4226077⟩,
  ⟨3971414,4225910⟩,
  ⟨3971238,4225744⟩,
  ⟨3971062,4225577⟩,
  ⟨3970887,4225411⟩,
  ⟨3970711,4225245⟩,
  ⟨3970535,4225079⟩,
  ⟨3970359,4224912⟩,
  ⟨3970184,4224746⟩,
  ⟨3970008,4224580⟩,
  ⟨3969832,4224414⟩,
  ⟨3969657,4224248⟩,
  ⟨3969481,4224082⟩,
  ⟨3969306,4223917⟩,
  ⟨3969131,4223751⟩,
  ⟨3968955,4223585⟩
]

theorem screenA111900Block02688_02720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02688 screenA111900Boundary02720 screenA111900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2688 screenA111900Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02720_02752 : List CellEndpoint := [
  ⟨3968780,4223419⟩,
  ⟨3968605,4223254⟩,
  ⟨3968430,4223088⟩,
  ⟨3968255,4222923⟩,
  ⟨3968080,4222757⟩,
  ⟨3967905,4222592⟩,
  ⟨3967730,4222427⟩,
  ⟨3967555,4222261⟩,
  ⟨3967381,4222096⟩,
  ⟨3967206,4221931⟩,
  ⟨3967031,4221766⟩,
  ⟨3966857,4221601⟩,
  ⟨3966682,4221436⟩,
  ⟨3966508,4221271⟩,
  ⟨3966333,4221106⟩,
  ⟨3966159,4220941⟩,
  ⟨3965985,4220776⟩,
  ⟨3965810,4220611⟩,
  ⟨3965636,4220447⟩,
  ⟨3965462,4220282⟩,
  ⟨3965288,4220118⟩,
  ⟨3965114,4219953⟩,
  ⟨3964940,4219789⟩,
  ⟨3964766,4219624⟩,
  ⟨3964592,4219460⟩,
  ⟨3964419,4219295⟩,
  ⟨3964245,4219131⟩,
  ⟨3964071,4218967⟩,
  ⟨3963898,4218803⟩,
  ⟨3963724,4218639⟩,
  ⟨3963550,4218475⟩,
  ⟨3963377,4218311⟩
]

theorem screenA111900Block02720_02752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02720 screenA111900Boundary02752 screenA111900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2720 screenA111900Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02752_02784 : List CellEndpoint := [
  ⟨3963204,4218147⟩,
  ⟨3963030,4217983⟩,
  ⟨3962857,4217819⟩,
  ⟨3962684,4217655⟩,
  ⟨3962511,4217492⟩,
  ⟨3962338,4217328⟩,
  ⟨3962164,4217164⟩,
  ⟨3961991,4217001⟩,
  ⟨3961819,4216837⟩,
  ⟨3961646,4216674⟩,
  ⟨3961473,4216510⟩,
  ⟨3961300,4216347⟩,
  ⟨3961127,4216184⟩,
  ⟨3960955,4216021⟩,
  ⟨3960782,4215857⟩,
  ⟨3960609,4215694⟩,
  ⟨3960437,4215531⟩,
  ⟨3960265,4215368⟩,
  ⟨3960092,4215205⟩,
  ⟨3959920,4215042⟩,
  ⟨3959748,4214879⟩,
  ⟨3959575,4214717⟩,
  ⟨3959403,4214554⟩,
  ⟨3959231,4214391⟩,
  ⟨3959059,4214229⟩,
  ⟨3958887,4214066⟩,
  ⟨3958715,4213903⟩,
  ⟨3958543,4213741⟩,
  ⟨3958371,4213578⟩,
  ⟨3958200,4213416⟩,
  ⟨3958028,4213254⟩,
  ⟨3957856,4213091⟩
]

theorem screenA111900Block02752_02784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02752 screenA111900Boundary02784 screenA111900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2752 screenA111900Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02784_02816 : List CellEndpoint := [
  ⟨3957685,4212929⟩,
  ⟨3957513,4212767⟩,
  ⟨3957341,4212605⟩,
  ⟨3957170,4212443⟩,
  ⟨3956999,4212281⟩,
  ⟨3956827,4212119⟩,
  ⟨3956656,4211957⟩,
  ⟨3956485,4211795⟩,
  ⟨3956314,4211633⟩,
  ⟨3956142,4211472⟩,
  ⟨3955971,4211310⟩,
  ⟨3955800,4211148⟩,
  ⟨3955629,4210987⟩,
  ⟨3955459,4210825⟩,
  ⟨3955288,4210664⟩,
  ⟨3955117,4210502⟩,
  ⟨3954946,4210341⟩,
  ⟨3954775,4210179⟩,
  ⟨3954605,4210018⟩,
  ⟨3954434,4209857⟩,
  ⟨3954264,4209696⟩,
  ⟨3954093,4209535⟩,
  ⟨3953923,4209373⟩,
  ⟨3953752,4209212⟩,
  ⟨3953582,4209051⟩,
  ⟨3953412,4208891⟩,
  ⟨3953242,4208730⟩,
  ⟨3953072,4208569⟩,
  ⟨3952902,4208408⟩,
  ⟨3952731,4208247⟩,
  ⟨3952561,4208087⟩,
  ⟨3952392,4207926⟩
]

theorem screenA111900Block02784_02816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02784 screenA111900Boundary02816 screenA111900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2784 screenA111900Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02816_02848 : List CellEndpoint := [
  ⟨3952222,4207765⟩,
  ⟨3952052,4207605⟩,
  ⟨3951882,4207445⟩,
  ⟨3951712,4207284⟩,
  ⟨3951543,4207124⟩,
  ⟨3951373,4206963⟩,
  ⟨3951204,4206803⟩,
  ⟨3951034,4206643⟩,
  ⟨3950865,4206483⟩,
  ⟨3950695,4206323⟩,
  ⟨3950526,4206163⟩,
  ⟨3950357,4206003⟩,
  ⟨3950187,4205843⟩,
  ⟨3950018,4205683⟩,
  ⟨3949849,4205523⟩,
  ⟨3949680,4205363⟩,
  ⟨3949511,4205203⟩,
  ⟨3949342,4205044⟩,
  ⟨3949173,4204884⟩,
  ⟨3949004,4204724⟩,
  ⟨3948835,4204565⟩,
  ⟨3948667,4204405⟩,
  ⟨3948498,4204246⟩,
  ⟨3948329,4204087⟩,
  ⟨3948161,4203927⟩,
  ⟨3947992,4203768⟩,
  ⟨3947824,4203609⟩,
  ⟨3947655,4203450⟩,
  ⟨3947487,4203290⟩,
  ⟨3947318,4203131⟩,
  ⟨3947150,4202972⟩,
  ⟨3946982,4202813⟩
]

theorem screenA111900Block02816_02848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02816 screenA111900Boundary02848 screenA111900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2816 screenA111900Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02848_02880 : List CellEndpoint := [
  ⟨3946814,4202654⟩,
  ⟨3946646,4202496⟩,
  ⟨3946478,4202337⟩,
  ⟨3946310,4202178⟩,
  ⟨3946142,4202019⟩,
  ⟨3945974,4201860⟩,
  ⟨3945806,4201702⟩,
  ⟨3945638,4201543⟩,
  ⟨3945470,4201385⟩,
  ⟨3945303,4201226⟩,
  ⟨3945135,4201068⟩,
  ⟨3944967,4200909⟩,
  ⟨3944800,4200751⟩,
  ⟨3944632,4200593⟩,
  ⟨3944465,4200435⟩,
  ⟨3944297,4200276⟩,
  ⟨3944130,4200118⟩,
  ⟨3943963,4199960⟩,
  ⟨3943796,4199802⟩,
  ⟨3943628,4199644⟩,
  ⟨3943461,4199486⟩,
  ⟨3943294,4199328⟩,
  ⟨3943127,4199171⟩,
  ⟨3942960,4199013⟩,
  ⟨3942793,4198855⟩,
  ⟨3942626,4198697⟩,
  ⟨3942460,4198540⟩,
  ⟨3942293,4198382⟩,
  ⟨3942126,4198225⟩,
  ⟨3941959,4198067⟩,
  ⟨3941793,4197910⟩,
  ⟨3941626,4197752⟩
]

theorem screenA111900Block02848_02880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02848 screenA111900Boundary02880 screenA111900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2848 screenA111900Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02880_02912 : List CellEndpoint := [
  ⟨3941460,4197595⟩,
  ⟨3941293,4197438⟩,
  ⟨3941127,4197280⟩,
  ⟨3940961,4197123⟩,
  ⟨3940794,4196966⟩,
  ⟨3940628,4196809⟩,
  ⟨3940462,4196652⟩,
  ⟨3940296,4196495⟩,
  ⟨3940130,4196338⟩,
  ⟨3939964,4196181⟩,
  ⟨3939798,4196024⟩,
  ⟨3939632,4195867⟩,
  ⟨3939466,4195711⟩,
  ⟨3939300,4195554⟩,
  ⟨3939134,4195397⟩,
  ⟨3938968,4195241⟩,
  ⟨3938803,4195084⟩,
  ⟨3938637,4194928⟩,
  ⟨3938471,4194771⟩,
  ⟨3938306,4194615⟩,
  ⟨3938140,4194458⟩,
  ⟨3937975,4194302⟩,
  ⟨3937810,4194146⟩,
  ⟨3937644,4193990⟩,
  ⟨3937479,4193833⟩,
  ⟨3937314,4193677⟩,
  ⟨3937148,4193521⟩,
  ⟨3936983,4193365⟩,
  ⟨3936818,4193209⟩,
  ⟨3936653,4193053⟩,
  ⟨3936488,4192897⟩,
  ⟨3936323,4192742⟩
]

theorem screenA111900Block02880_02912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02880 screenA111900Boundary02912 screenA111900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2880 screenA111900Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02912_02944 : List CellEndpoint := [
  ⟨3936158,4192586⟩,
  ⟨3935994,4192430⟩,
  ⟨3935829,4192274⟩,
  ⟨3935664,4192119⟩,
  ⟨3935499,4191963⟩,
  ⟨3935335,4191808⟩,
  ⟨3935170,4191652⟩,
  ⟨3935006,4191497⟩,
  ⟨3934841,4191341⟩,
  ⟨3934677,4191186⟩,
  ⟨3934512,4191031⟩,
  ⟨3934348,4190875⟩,
  ⟨3934184,4190720⟩,
  ⟨3934020,4190565⟩,
  ⟨3933855,4190410⟩,
  ⟨3933691,4190255⟩,
  ⟨3933527,4190100⟩,
  ⟨3933363,4189945⟩,
  ⟨3933199,4189790⟩,
  ⟨3933035,4189635⟩,
  ⟨3932871,4189480⟩,
  ⟨3932708,4189325⟩,
  ⟨3932544,4189171⟩,
  ⟨3932380,4189016⟩,
  ⟨3932216,4188861⟩,
  ⟨3932053,4188707⟩,
  ⟨3931889,4188552⟩,
  ⟨3931726,4188398⟩,
  ⟨3931562,4188243⟩,
  ⟨3931399,4188089⟩,
  ⟨3931235,4187935⟩,
  ⟨3931072,4187780⟩
]

theorem screenA111900Block02912_02944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02912 screenA111900Boundary02944 screenA111900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2912 screenA111900Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02944_02976 : List CellEndpoint := [
  ⟨3930909,4187626⟩,
  ⟨3930745,4187472⟩,
  ⟨3930582,4187318⟩,
  ⟨3930419,4187164⟩,
  ⟨3930256,4187010⟩,
  ⟨3930093,4186856⟩,
  ⟨3929930,4186702⟩,
  ⟨3929767,4186548⟩,
  ⟨3929604,4186394⟩,
  ⟨3929441,4186240⟩,
  ⟨3929279,4186086⟩,
  ⟨3929116,4185932⟩,
  ⟨3928953,4185779⟩,
  ⟨3928790,4185625⟩,
  ⟨3928628,4185471⟩,
  ⟨3928465,4185318⟩,
  ⟨3928303,4185164⟩,
  ⟨3928140,4185011⟩,
  ⟨3927978,4184858⟩,
  ⟨3927816,4184704⟩,
  ⟨3927653,4184551⟩,
  ⟨3927491,4184398⟩,
  ⟨3927329,4184244⟩,
  ⟨3927167,4184091⟩,
  ⟨3927005,4183938⟩,
  ⟨3926843,4183785⟩,
  ⟨3926681,4183632⟩,
  ⟨3926519,4183479⟩,
  ⟨3926357,4183326⟩,
  ⟨3926195,4183173⟩,
  ⟨3926033,4183020⟩,
  ⟨3925871,4182868⟩
]

theorem screenA111900Block02944_02976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02944 screenA111900Boundary02976 screenA111900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2944 screenA111900Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02976_03008 : List CellEndpoint := [
  ⟨3925709,4182715⟩,
  ⟨3925548,4182562⟩,
  ⟨3925386,4182409⟩,
  ⟨3925225,4182257⟩,
  ⟨3925063,4182104⟩,
  ⟨3924902,4181952⟩,
  ⟨3924740,4181799⟩,
  ⟨3924579,4181647⟩,
  ⟨3924417,4181494⟩,
  ⟨3924256,4181342⟩,
  ⟨3924095,4181190⟩,
  ⟨3923934,4181037⟩,
  ⟨3923773,4180885⟩,
  ⟨3923611,4180733⟩,
  ⟨3923450,4180581⟩,
  ⟨3923289,4180429⟩,
  ⟨3923128,4180277⟩,
  ⟨3922968,4180125⟩,
  ⟨3922807,4179973⟩,
  ⟨3922646,4179821⟩,
  ⟨3922485,4179669⟩,
  ⟨3922324,4179517⟩,
  ⟨3922164,4179366⟩,
  ⟨3922003,4179214⟩,
  ⟨3921843,4179062⟩,
  ⟨3921682,4178911⟩,
  ⟨3921522,4178759⟩,
  ⟨3921361,4178608⟩,
  ⟨3921201,4178456⟩,
  ⟨3921040,4178305⟩,
  ⟨3920880,4178153⟩,
  ⟨3920720,4178002⟩
]

theorem screenA111900Block02976_03008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02976 screenA111900Boundary03008 screenA111900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2976 screenA111900Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03008_03040 : List CellEndpoint := [
  ⟨3920560,4177851⟩,
  ⟨3920400,4177700⟩,
  ⟨3920239,4177548⟩,
  ⟨3920079,4177397⟩,
  ⟨3919919,4177246⟩,
  ⟨3919759,4177095⟩,
  ⟨3919600,4176944⟩,
  ⟨3919440,4176793⟩,
  ⟨3919280,4176642⟩,
  ⟨3919120,4176491⟩,
  ⟨3918960,4176340⟩,
  ⟨3918801,4176190⟩,
  ⟨3918641,4176039⟩,
  ⟨3918481,4175888⟩,
  ⟨3918322,4175737⟩,
  ⟨3918162,4175587⟩,
  ⟨3918003,4175436⟩,
  ⟨3917844,4175286⟩,
  ⟨3917684,4175135⟩,
  ⟨3917525,4174985⟩,
  ⟨3917366,4174834⟩,
  ⟨3917207,4174684⟩,
  ⟨3917047,4174534⟩,
  ⟨3916888,4174384⟩,
  ⟨3916729,4174233⟩,
  ⟨3916570,4174083⟩,
  ⟨3916411,4173933⟩,
  ⟨3916252,4173783⟩,
  ⟨3916093,4173633⟩,
  ⟨3915935,4173483⟩,
  ⟨3915776,4173333⟩,
  ⟨3915617,4173183⟩
]

theorem screenA111900Block03008_03040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03008 screenA111900Boundary03040 screenA111900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3008 screenA111900Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03040_03072 : List CellEndpoint := [
  ⟨3915458,4173033⟩,
  ⟨3915300,4172883⟩,
  ⟨3915141,4172734⟩,
  ⟨3914983,4172584⟩,
  ⟨3914824,4172434⟩,
  ⟨3914666,4172285⟩,
  ⟨3914507,4172135⟩,
  ⟨3914349,4171985⟩,
  ⟨3914191,4171836⟩,
  ⟨3914032,4171686⟩,
  ⟨3913874,4171537⟩,
  ⟨3913716,4171388⟩,
  ⟨3913558,4171238⟩,
  ⟨3913400,4171089⟩,
  ⟨3913242,4170940⟩,
  ⟨3913084,4170791⟩,
  ⟨3912926,4170642⟩,
  ⟨3912768,4170492⟩,
  ⟨3912610,4170343⟩,
  ⟨3912452,4170194⟩,
  ⟨3912294,4170045⟩,
  ⟨3912137,4169896⟩,
  ⟨3911979,4169748⟩,
  ⟨3911821,4169599⟩,
  ⟨3911664,4169450⟩,
  ⟨3911506,4169301⟩,
  ⟨3911349,4169152⟩,
  ⟨3911191,4169004⟩,
  ⟨3911034,4168855⟩,
  ⟨3910876,4168707⟩,
  ⟨3910719,4168558⟩,
  ⟨3910562,4168410⟩
]

theorem screenA111900Block03040_03072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03040 screenA111900Boundary03072 screenA111900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3040 screenA111900Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02560_02624 : List CellEndpoint := screenA111900Rows02560_02592++screenA111900Rows02592_02624
theorem screenA111900Block02560_02624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02560 screenA111900Boundary02624 screenA111900Rows02560_02624 :=
  screenA111900Block02560_02592.append screenA111900Block02592_02624

def screenA111900Rows02624_02688 : List CellEndpoint := screenA111900Rows02624_02656++screenA111900Rows02656_02688
theorem screenA111900Block02624_02688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02624 screenA111900Boundary02688 screenA111900Rows02624_02688 :=
  screenA111900Block02624_02656.append screenA111900Block02656_02688

def screenA111900Rows02560_02688 : List CellEndpoint := screenA111900Rows02560_02624++screenA111900Rows02624_02688
theorem screenA111900Block02560_02688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02560 screenA111900Boundary02688 screenA111900Rows02560_02688 :=
  screenA111900Block02560_02624.append screenA111900Block02624_02688

def screenA111900Rows02688_02752 : List CellEndpoint := screenA111900Rows02688_02720++screenA111900Rows02720_02752
theorem screenA111900Block02688_02752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02688 screenA111900Boundary02752 screenA111900Rows02688_02752 :=
  screenA111900Block02688_02720.append screenA111900Block02720_02752

def screenA111900Rows02752_02816 : List CellEndpoint := screenA111900Rows02752_02784++screenA111900Rows02784_02816
theorem screenA111900Block02752_02816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02752 screenA111900Boundary02816 screenA111900Rows02752_02816 :=
  screenA111900Block02752_02784.append screenA111900Block02784_02816

def screenA111900Rows02688_02816 : List CellEndpoint := screenA111900Rows02688_02752++screenA111900Rows02752_02816
theorem screenA111900Block02688_02816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02688 screenA111900Boundary02816 screenA111900Rows02688_02816 :=
  screenA111900Block02688_02752.append screenA111900Block02752_02816

def screenA111900Rows02560_02816 : List CellEndpoint := screenA111900Rows02560_02688++screenA111900Rows02688_02816
theorem screenA111900Block02560_02816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02560 screenA111900Boundary02816 screenA111900Rows02560_02816 :=
  screenA111900Block02560_02688.append screenA111900Block02688_02816

def screenA111900Rows02816_02880 : List CellEndpoint := screenA111900Rows02816_02848++screenA111900Rows02848_02880
theorem screenA111900Block02816_02880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02816 screenA111900Boundary02880 screenA111900Rows02816_02880 :=
  screenA111900Block02816_02848.append screenA111900Block02848_02880

def screenA111900Rows02880_02944 : List CellEndpoint := screenA111900Rows02880_02912++screenA111900Rows02912_02944
theorem screenA111900Block02880_02944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02880 screenA111900Boundary02944 screenA111900Rows02880_02944 :=
  screenA111900Block02880_02912.append screenA111900Block02912_02944

def screenA111900Rows02816_02944 : List CellEndpoint := screenA111900Rows02816_02880++screenA111900Rows02880_02944
theorem screenA111900Block02816_02944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02816 screenA111900Boundary02944 screenA111900Rows02816_02944 :=
  screenA111900Block02816_02880.append screenA111900Block02880_02944

def screenA111900Rows02944_03008 : List CellEndpoint := screenA111900Rows02944_02976++screenA111900Rows02976_03008
theorem screenA111900Block02944_03008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02944 screenA111900Boundary03008 screenA111900Rows02944_03008 :=
  screenA111900Block02944_02976.append screenA111900Block02976_03008

def screenA111900Rows03008_03072 : List CellEndpoint := screenA111900Rows03008_03040++screenA111900Rows03040_03072
theorem screenA111900Block03008_03072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03008 screenA111900Boundary03072 screenA111900Rows03008_03072 :=
  screenA111900Block03008_03040.append screenA111900Block03040_03072

def screenA111900Rows02944_03072 : List CellEndpoint := screenA111900Rows02944_03008++screenA111900Rows03008_03072
theorem screenA111900Block02944_03072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02944 screenA111900Boundary03072 screenA111900Rows02944_03072 :=
  screenA111900Block02944_03008.append screenA111900Block03008_03072

def screenA111900Rows02816_03072 : List CellEndpoint := screenA111900Rows02816_02944++screenA111900Rows02944_03072
theorem screenA111900Block02816_03072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02816 screenA111900Boundary03072 screenA111900Rows02816_03072 :=
  screenA111900Block02816_02944.append screenA111900Block02944_03072

def screenA111900Rows02560_03072 : List CellEndpoint := screenA111900Rows02560_02816++screenA111900Rows02816_03072
theorem screenA111900Block02560_03072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02560 screenA111900Boundary03072 screenA111900Rows02560_03072 :=
  screenA111900Block02560_02816.append screenA111900Block02816_03072

end V8.RealModel.ScreenGrid
