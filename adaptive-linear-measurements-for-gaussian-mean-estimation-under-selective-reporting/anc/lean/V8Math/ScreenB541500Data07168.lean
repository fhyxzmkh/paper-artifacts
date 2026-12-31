import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows07168_07200 : List CellEndpoint := [
  ⟨3905524,4163730⟩,
  ⟨3905456,4163666⟩,
  ⟨3905388,4163602⟩,
  ⟨3905321,4163539⟩,
  ⟨3905253,4163475⟩,
  ⟨3905185,4163411⟩,
  ⟨3905118,4163348⟩,
  ⟨3905050,4163284⟩,
  ⟨3904983,4163220⟩,
  ⟨3904915,4163157⟩,
  ⟨3904847,4163093⟩,
  ⟨3904780,4163030⟩,
  ⟨3904712,4162966⟩,
  ⟨3904645,4162902⟩,
  ⟨3904577,4162839⟩,
  ⟨3904510,4162775⟩,
  ⟨3904442,4162712⟩,
  ⟨3904375,4162648⟩,
  ⟨3904307,4162585⟩,
  ⟨3904240,4162521⟩,
  ⟨3904172,4162458⟩,
  ⟨3904105,4162394⟩,
  ⟨3904037,4162331⟩,
  ⟨3903970,4162267⟩,
  ⟨3903902,4162204⟩,
  ⟨3903835,4162140⟩,
  ⟨3903768,4162077⟩,
  ⟨3903700,4162013⟩,
  ⟨3903633,4161950⟩,
  ⟨3903565,4161886⟩,
  ⟨3903498,4161823⟩,
  ⟨3903430,4161759⟩
]

theorem screenB541500Block07168_07200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary07200 screenB541500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7168 screenB541500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07200_07232 : List CellEndpoint := [
  ⟨3903363,4161696⟩,
  ⟨3903296,4161633⟩,
  ⟨3903228,4161569⟩,
  ⟨3903161,4161506⟩,
  ⟨3903094,4161442⟩,
  ⟨3903026,4161379⟩,
  ⟨3902959,4161316⟩,
  ⟨3902892,4161252⟩,
  ⟨3902824,4161189⟩,
  ⟨3902757,4161126⟩,
  ⟨3902690,4161062⟩,
  ⟨3902622,4160999⟩,
  ⟨3902555,4160936⟩,
  ⟨3902488,4160872⟩,
  ⟨3902421,4160809⟩,
  ⟨3902353,4160746⟩,
  ⟨3902286,4160682⟩,
  ⟨3902219,4160619⟩,
  ⟨3902152,4160556⟩,
  ⟨3902084,4160493⟩,
  ⟨3902017,4160429⟩,
  ⟨3901950,4160366⟩,
  ⟨3901883,4160303⟩,
  ⟨3901815,4160240⟩,
  ⟨3901748,4160176⟩,
  ⟨3901681,4160113⟩,
  ⟨3901614,4160050⟩,
  ⟨3901547,4159987⟩,
  ⟨3901480,4159923⟩,
  ⟨3901412,4159860⟩,
  ⟨3901345,4159797⟩,
  ⟨3901278,4159734⟩
]

theorem screenB541500Block07200_07232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07200 screenB541500Boundary07232 screenB541500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7200 screenB541500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07232_07264 : List CellEndpoint := [
  ⟨3901211,4159671⟩,
  ⟨3901144,4159608⟩,
  ⟨3901077,4159544⟩,
  ⟨3901010,4159481⟩,
  ⟨3900943,4159418⟩,
  ⟨3900876,4159355⟩,
  ⟨3900808,4159292⟩,
  ⟨3900741,4159229⟩,
  ⟨3900674,4159166⟩,
  ⟨3900607,4159103⟩,
  ⟨3900540,4159039⟩,
  ⟨3900473,4158976⟩,
  ⟨3900406,4158913⟩,
  ⟨3900339,4158850⟩,
  ⟨3900272,4158787⟩,
  ⟨3900205,4158724⟩,
  ⟨3900138,4158661⟩,
  ⟨3900071,4158598⟩,
  ⟨3900004,4158535⟩,
  ⟨3899937,4158472⟩,
  ⟨3899870,4158409⟩,
  ⟨3899803,4158346⟩,
  ⟨3899736,4158283⟩,
  ⟨3899669,4158220⟩,
  ⟨3899602,4158157⟩,
  ⟨3899535,4158094⟩,
  ⟨3899469,4158031⟩,
  ⟨3899402,4157968⟩,
  ⟨3899335,4157905⟩,
  ⟨3899268,4157842⟩,
  ⟨3899201,4157779⟩,
  ⟨3899134,4157716⟩
]

theorem screenB541500Block07232_07264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07232 screenB541500Boundary07264 screenB541500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7232 screenB541500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07264_07296 : List CellEndpoint := [
  ⟨3899067,4157653⟩,
  ⟨3899000,4157590⟩,
  ⟨3898933,4157528⟩,
  ⟨3898867,4157465⟩,
  ⟨3898800,4157402⟩,
  ⟨3898733,4157339⟩,
  ⟨3898666,4157276⟩,
  ⟨3898599,4157213⟩,
  ⟨3898532,4157150⟩,
  ⟨3898466,4157087⟩,
  ⟨3898399,4157025⟩,
  ⟨3898332,4156962⟩,
  ⟨3898265,4156899⟩,
  ⟨3898199,4156836⟩,
  ⟨3898132,4156773⟩,
  ⟨3898065,4156710⟩,
  ⟨3897998,4156648⟩,
  ⟨3897932,4156585⟩,
  ⟨3897865,4156522⟩,
  ⟨3897798,4156459⟩,
  ⟨3897731,4156397⟩,
  ⟨3897665,4156334⟩,
  ⟨3897598,4156271⟩,
  ⟨3897531,4156208⟩,
  ⟨3897465,4156146⟩,
  ⟨3897398,4156083⟩,
  ⟨3897331,4156020⟩,
  ⟨3897265,4155957⟩,
  ⟨3897198,4155895⟩,
  ⟨3897131,4155832⟩,
  ⟨3897065,4155769⟩,
  ⟨3896998,4155707⟩
]

theorem screenB541500Block07264_07296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07264 screenB541500Boundary07296 screenB541500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7264 screenB541500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07296_07328 : List CellEndpoint := [
  ⟨3896931,4155644⟩,
  ⟨3896865,4155581⟩,
  ⟨3896798,4155519⟩,
  ⟨3896732,4155456⟩,
  ⟨3896665,4155393⟩,
  ⟨3896599,4155331⟩,
  ⟨3896532,4155268⟩,
  ⟨3896465,4155206⟩,
  ⟨3896399,4155143⟩,
  ⟨3896332,4155080⟩,
  ⟨3896266,4155018⟩,
  ⟨3896199,4154955⟩,
  ⟨3896133,4154893⟩,
  ⟨3896066,4154830⟩,
  ⟨3896000,4154767⟩,
  ⟨3895933,4154705⟩,
  ⟨3895867,4154642⟩,
  ⟨3895800,4154580⟩,
  ⟨3895734,4154517⟩,
  ⟨3895667,4154455⟩,
  ⟨3895601,4154392⟩,
  ⟨3895534,4154330⟩,
  ⟨3895468,4154267⟩,
  ⟨3895402,4154205⟩,
  ⟨3895335,4154142⟩,
  ⟨3895269,4154080⟩,
  ⟨3895202,4154017⟩,
  ⟨3895136,4153955⟩,
  ⟨3895069,4153892⟩,
  ⟨3895003,4153830⟩,
  ⟨3894937,4153767⟩,
  ⟨3894870,4153705⟩
]

theorem screenB541500Block07296_07328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07296 screenB541500Boundary07328 screenB541500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7296 screenB541500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07328_07360 : List CellEndpoint := [
  ⟨3894804,4153643⟩,
  ⟨3894738,4153580⟩,
  ⟨3894671,4153518⟩,
  ⟨3894605,4153455⟩,
  ⟨3894539,4153393⟩,
  ⟨3894472,4153331⟩,
  ⟨3894406,4153268⟩,
  ⟨3894340,4153206⟩,
  ⟨3894273,4153143⟩,
  ⟨3894207,4153081⟩,
  ⟨3894141,4153019⟩,
  ⟨3894074,4152956⟩,
  ⟨3894008,4152894⟩,
  ⟨3893942,4152832⟩,
  ⟨3893876,4152769⟩,
  ⟨3893809,4152707⟩,
  ⟨3893743,4152645⟩,
  ⟨3893677,4152583⟩,
  ⟨3893611,4152520⟩,
  ⟨3893545,4152458⟩,
  ⟨3893478,4152396⟩,
  ⟨3893412,4152333⟩,
  ⟨3893346,4152271⟩,
  ⟨3893280,4152209⟩,
  ⟨3893214,4152147⟩,
  ⟨3893147,4152084⟩,
  ⟨3893081,4152022⟩,
  ⟨3893015,4151960⟩,
  ⟨3892949,4151898⟩,
  ⟨3892883,4151836⟩,
  ⟨3892817,4151773⟩,
  ⟨3892751,4151711⟩
]

theorem screenB541500Block07328_07360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07328 screenB541500Boundary07360 screenB541500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7328 screenB541500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07360_07392 : List CellEndpoint := [
  ⟨3892684,4151649⟩,
  ⟨3892618,4151587⟩,
  ⟨3892552,4151525⟩,
  ⟨3892486,4151462⟩,
  ⟨3892420,4151400⟩,
  ⟨3892354,4151338⟩,
  ⟨3892288,4151276⟩,
  ⟨3892222,4151214⟩,
  ⟨3892156,4151152⟩,
  ⟨3892090,4151090⟩,
  ⟨3892024,4151028⟩,
  ⟨3891958,4150965⟩,
  ⟨3891892,4150903⟩,
  ⟨3891826,4150841⟩,
  ⟨3891760,4150779⟩,
  ⟨3891694,4150717⟩,
  ⟨3891628,4150655⟩,
  ⟨3891562,4150593⟩,
  ⟨3891496,4150531⟩,
  ⟨3891430,4150469⟩,
  ⟨3891364,4150407⟩,
  ⟨3891298,4150345⟩,
  ⟨3891232,4150283⟩,
  ⟨3891166,4150221⟩,
  ⟨3891100,4150159⟩,
  ⟨3891034,4150097⟩,
  ⟨3890968,4150035⟩,
  ⟨3890902,4149973⟩,
  ⟨3890836,4149911⟩,
  ⟨3890770,4149849⟩,
  ⟨3890705,4149787⟩,
  ⟨3890639,4149725⟩
]

theorem screenB541500Block07360_07392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07360 screenB541500Boundary07392 screenB541500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7360 screenB541500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07392_07424 : List CellEndpoint := [
  ⟨3890573,4149663⟩,
  ⟨3890507,4149601⟩,
  ⟨3890441,4149539⟩,
  ⟨3890375,4149477⟩,
  ⟨3890309,4149416⟩,
  ⟨3890244,4149354⟩,
  ⟨3890178,4149292⟩,
  ⟨3890112,4149230⟩,
  ⟨3890046,4149168⟩,
  ⟨3889980,4149106⟩,
  ⟨3889915,4149044⟩,
  ⟨3889849,4148982⟩,
  ⟨3889783,4148921⟩,
  ⟨3889717,4148859⟩,
  ⟨3889652,4148797⟩,
  ⟨3889586,4148735⟩,
  ⟨3889520,4148673⟩,
  ⟨3889454,4148611⟩,
  ⟨3889389,4148550⟩,
  ⟨3889323,4148488⟩,
  ⟨3889257,4148426⟩,
  ⟨3889191,4148364⟩,
  ⟨3889126,4148302⟩,
  ⟨3889060,4148241⟩,
  ⟨3888994,4148179⟩,
  ⟨3888929,4148117⟩,
  ⟨3888863,4148055⟩,
  ⟨3888797,4147994⟩,
  ⟨3888732,4147932⟩,
  ⟨3888666,4147870⟩,
  ⟨3888600,4147809⟩,
  ⟨3888535,4147747⟩
]

theorem screenB541500Block07392_07424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07392 screenB541500Boundary07424 screenB541500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7392 screenB541500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07424_07456 : List CellEndpoint := [
  ⟨3888469,4147685⟩,
  ⟨3888404,4147623⟩,
  ⟨3888338,4147562⟩,
  ⟨3888272,4147500⟩,
  ⟨3888207,4147438⟩,
  ⟨3888141,4147377⟩,
  ⟨3888076,4147315⟩,
  ⟨3888010,4147253⟩,
  ⟨3887945,4147192⟩,
  ⟨3887879,4147130⟩,
  ⟨3887813,4147069⟩,
  ⟨3887748,4147007⟩,
  ⟨3887682,4146945⟩,
  ⟨3887617,4146884⟩,
  ⟨3887551,4146822⟩,
  ⟨3887486,4146761⟩,
  ⟨3887420,4146699⟩,
  ⟨3887355,4146637⟩,
  ⟨3887289,4146576⟩,
  ⟨3887224,4146514⟩,
  ⟨3887158,4146453⟩,
  ⟨3887093,4146391⟩,
  ⟨3887027,4146330⟩,
  ⟨3886962,4146268⟩,
  ⟨3886897,4146207⟩,
  ⟨3886831,4146145⟩,
  ⟨3886766,4146084⟩,
  ⟨3886700,4146022⟩,
  ⟨3886635,4145961⟩,
  ⟨3886570,4145899⟩,
  ⟨3886504,4145838⟩,
  ⟨3886439,4145776⟩
]

theorem screenB541500Block07424_07456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07424 screenB541500Boundary07456 screenB541500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7424 screenB541500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07456_07488 : List CellEndpoint := [
  ⟨3886373,4145715⟩,
  ⟨3886308,4145653⟩,
  ⟨3886243,4145592⟩,
  ⟨3886177,4145530⟩,
  ⟨3886112,4145469⟩,
  ⟨3886047,4145407⟩,
  ⟨3885981,4145346⟩,
  ⟨3885916,4145285⟩,
  ⟨3885851,4145223⟩,
  ⟨3885785,4145162⟩,
  ⟨3885720,4145100⟩,
  ⟨3885655,4145039⟩,
  ⟨3885589,4144978⟩,
  ⟨3885524,4144916⟩,
  ⟨3885459,4144855⟩,
  ⟨3885394,4144794⟩,
  ⟨3885328,4144732⟩,
  ⟨3885263,4144671⟩,
  ⟨3885198,4144610⟩,
  ⟨3885133,4144548⟩,
  ⟨3885068,4144487⟩,
  ⟨3885002,4144426⟩,
  ⟨3884937,4144364⟩,
  ⟨3884872,4144303⟩,
  ⟨3884807,4144242⟩,
  ⟨3884742,4144181⟩,
  ⟨3884676,4144119⟩,
  ⟨3884611,4144058⟩,
  ⟨3884546,4143997⟩,
  ⟨3884481,4143936⟩,
  ⟨3884416,4143874⟩,
  ⟨3884351,4143813⟩
]

theorem screenB541500Block07456_07488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07456 screenB541500Boundary07488 screenB541500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7456 screenB541500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07488_07520 : List CellEndpoint := [
  ⟨3884285,4143752⟩,
  ⟨3884220,4143691⟩,
  ⟨3884155,4143629⟩,
  ⟨3884090,4143568⟩,
  ⟨3884025,4143507⟩,
  ⟨3883960,4143446⟩,
  ⟨3883895,4143385⟩,
  ⟨3883830,4143323⟩,
  ⟨3883765,4143262⟩,
  ⟨3883699,4143201⟩,
  ⟨3883634,4143140⟩,
  ⟨3883569,4143079⟩,
  ⟨3883504,4143018⟩,
  ⟨3883439,4142957⟩,
  ⟨3883374,4142895⟩,
  ⟨3883309,4142834⟩,
  ⟨3883244,4142773⟩,
  ⟨3883179,4142712⟩,
  ⟨3883114,4142651⟩,
  ⟨3883049,4142590⟩,
  ⟨3882984,4142529⟩,
  ⟨3882919,4142468⟩,
  ⟨3882854,4142407⟩,
  ⟨3882789,4142346⟩,
  ⟨3882724,4142285⟩,
  ⟨3882659,4142224⟩,
  ⟨3882594,4142163⟩,
  ⟨3882529,4142102⟩,
  ⟨3882465,4142041⟩,
  ⟨3882400,4141980⟩,
  ⟨3882335,4141919⟩,
  ⟨3882270,4141858⟩
]

theorem screenB541500Block07488_07520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07488 screenB541500Boundary07520 screenB541500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7488 screenB541500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07520_07552 : List CellEndpoint := [
  ⟨3882205,4141797⟩,
  ⟨3882140,4141736⟩,
  ⟨3882075,4141675⟩,
  ⟨3882010,4141614⟩,
  ⟨3881945,4141553⟩,
  ⟨3881881,4141492⟩,
  ⟨3881816,4141431⟩,
  ⟨3881751,4141370⟩,
  ⟨3881686,4141309⟩,
  ⟨3881621,4141248⟩,
  ⟨3881556,4141187⟩,
  ⟨3881492,4141126⟩,
  ⟨3881427,4141065⟩,
  ⟨3881362,4141004⟩,
  ⟨3881297,4140943⟩,
  ⟨3881232,4140883⟩,
  ⟨3881168,4140822⟩,
  ⟨3881103,4140761⟩,
  ⟨3881038,4140700⟩,
  ⟨3880973,4140639⟩,
  ⟨3880909,4140578⟩,
  ⟨3880844,4140517⟩,
  ⟨3880779,4140457⟩,
  ⟨3880714,4140396⟩,
  ⟨3880650,4140335⟩,
  ⟨3880585,4140274⟩,
  ⟨3880520,4140213⟩,
  ⟨3880456,4140153⟩,
  ⟨3880391,4140092⟩,
  ⟨3880326,4140031⟩,
  ⟨3880262,4139970⟩,
  ⟨3880197,4139909⟩
]

theorem screenB541500Block07520_07552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07520 screenB541500Boundary07552 screenB541500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7520 screenB541500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07552_07584 : List CellEndpoint := [
  ⟨3880132,4139849⟩,
  ⟨3880068,4139788⟩,
  ⟨3880003,4139727⟩,
  ⟨3879938,4139667⟩,
  ⟨3879874,4139606⟩,
  ⟨3879809,4139545⟩,
  ⟨3879744,4139484⟩,
  ⟨3879680,4139424⟩,
  ⟨3879615,4139363⟩,
  ⟨3879551,4139302⟩,
  ⟨3879486,4139242⟩,
  ⟨3879421,4139181⟩,
  ⟨3879357,4139120⟩,
  ⟨3879292,4139060⟩,
  ⟨3879228,4138999⟩,
  ⟨3879163,4138938⟩,
  ⟨3879099,4138878⟩,
  ⟨3879034,4138817⟩,
  ⟨3878970,4138756⟩,
  ⟨3878905,4138696⟩,
  ⟨3878841,4138635⟩,
  ⟨3878776,4138575⟩,
  ⟨3878712,4138514⟩,
  ⟨3878647,4138453⟩,
  ⟨3878583,4138393⟩,
  ⟨3878518,4138332⟩,
  ⟨3878454,4138272⟩,
  ⟨3878389,4138211⟩,
  ⟨3878325,4138150⟩,
  ⟨3878260,4138090⟩,
  ⟨3878196,4138029⟩,
  ⟨3878131,4137969⟩
]

theorem screenB541500Block07552_07584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07552 screenB541500Boundary07584 screenB541500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7552 screenB541500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07584_07616 : List CellEndpoint := [
  ⟨3878067,4137908⟩,
  ⟨3878003,4137848⟩,
  ⟨3877938,4137787⟩,
  ⟨3877874,4137727⟩,
  ⟨3877809,4137666⟩,
  ⟨3877745,4137606⟩,
  ⟨3877681,4137545⟩,
  ⟨3877616,4137485⟩,
  ⟨3877552,4137424⟩,
  ⟨3877488,4137364⟩,
  ⟨3877423,4137303⟩,
  ⟨3877359,4137243⟩,
  ⟨3877295,4137183⟩,
  ⟨3877230,4137122⟩,
  ⟨3877166,4137062⟩,
  ⟨3877102,4137001⟩,
  ⟨3877037,4136941⟩,
  ⟨3876973,4136880⟩,
  ⟨3876909,4136820⟩,
  ⟨3876844,4136760⟩,
  ⟨3876780,4136699⟩,
  ⟨3876716,4136639⟩,
  ⟨3876652,4136579⟩,
  ⟨3876587,4136518⟩,
  ⟨3876523,4136458⟩,
  ⟨3876459,4136397⟩,
  ⟨3876395,4136337⟩,
  ⟨3876330,4136277⟩,
  ⟨3876266,4136216⟩,
  ⟨3876202,4136156⟩,
  ⟨3876138,4136096⟩,
  ⟨3876074,4136036⟩
]

theorem screenB541500Block07584_07616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07584 screenB541500Boundary07616 screenB541500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7584 screenB541500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07616_07648 : List CellEndpoint := [
  ⟨3876009,4135975⟩,
  ⟨3875945,4135915⟩,
  ⟨3875881,4135855⟩,
  ⟨3875817,4135794⟩,
  ⟨3875753,4135734⟩,
  ⟨3875688,4135674⟩,
  ⟨3875624,4135614⟩,
  ⟨3875560,4135553⟩,
  ⟨3875496,4135493⟩,
  ⟨3875432,4135433⟩,
  ⟨3875368,4135373⟩,
  ⟨3875304,4135312⟩,
  ⟨3875240,4135252⟩,
  ⟨3875176,4135192⟩,
  ⟨3875111,4135132⟩,
  ⟨3875047,4135072⟩,
  ⟨3874983,4135011⟩,
  ⟨3874919,4134951⟩,
  ⟨3874855,4134891⟩,
  ⟨3874791,4134831⟩,
  ⟨3874727,4134771⟩,
  ⟨3874663,4134711⟩,
  ⟨3874599,4134650⟩,
  ⟨3874535,4134590⟩,
  ⟨3874471,4134530⟩,
  ⟨3874407,4134470⟩,
  ⟨3874343,4134410⟩,
  ⟨3874279,4134350⟩,
  ⟨3874215,4134290⟩,
  ⟨3874151,4134230⟩,
  ⟨3874087,4134170⟩,
  ⟨3874023,4134110⟩
]

theorem screenB541500Block07616_07648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07616 screenB541500Boundary07648 screenB541500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7616 screenB541500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07648_07680 : List CellEndpoint := [
  ⟨3873959,4134049⟩,
  ⟨3873895,4133989⟩,
  ⟨3873831,4133929⟩,
  ⟨3873767,4133869⟩,
  ⟨3873703,4133809⟩,
  ⟨3873639,4133749⟩,
  ⟨3873576,4133689⟩,
  ⟨3873512,4133629⟩,
  ⟨3873448,4133569⟩,
  ⟨3873384,4133509⟩,
  ⟨3873320,4133449⟩,
  ⟨3873256,4133389⟩,
  ⟨3873192,4133329⟩,
  ⟨3873128,4133269⟩,
  ⟨3873064,4133209⟩,
  ⟨3873001,4133149⟩,
  ⟨3872937,4133089⟩,
  ⟨3872873,4133029⟩,
  ⟨3872809,4132969⟩,
  ⟨3872745,4132909⟩,
  ⟨3872681,4132850⟩,
  ⟨3872618,4132790⟩,
  ⟨3872554,4132730⟩,
  ⟨3872490,4132670⟩,
  ⟨3872426,4132610⟩,
  ⟨3872362,4132550⟩,
  ⟨3872299,4132490⟩,
  ⟨3872235,4132430⟩,
  ⟨3872171,4132370⟩,
  ⟨3872107,4132310⟩,
  ⟨3872044,4132251⟩,
  ⟨3871980,4132191⟩
]

theorem screenB541500Block07648_07680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07648 screenB541500Boundary07680 screenB541500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7648 screenB541500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07680_07712 : List CellEndpoint := [
  ⟨3871916,4132131⟩,
  ⟨3871853,4132071⟩,
  ⟨3871789,4132011⟩,
  ⟨3871725,4131951⟩,
  ⟨3871661,4131892⟩,
  ⟨3871598,4131832⟩,
  ⟨3871534,4131772⟩,
  ⟨3871470,4131712⟩,
  ⟨3871407,4131652⟩,
  ⟨3871343,4131593⟩,
  ⟨3871279,4131533⟩,
  ⟨3871216,4131473⟩,
  ⟨3871152,4131413⟩,
  ⟨3871088,4131354⟩,
  ⟨3871025,4131294⟩,
  ⟨3870961,4131234⟩,
  ⟨3870898,4131174⟩,
  ⟨3870834,4131115⟩,
  ⟨3870770,4131055⟩,
  ⟨3870707,4130995⟩,
  ⟨3870643,4130935⟩,
  ⟨3870580,4130876⟩,
  ⟨3870516,4130816⟩,
  ⟨3870452,4130756⟩,
  ⟨3870389,4130697⟩,
  ⟨3870325,4130637⟩,
  ⟨3870262,4130577⟩,
  ⟨3870198,4130518⟩,
  ⟨3870135,4130458⟩,
  ⟨3870071,4130398⟩,
  ⟨3870008,4130339⟩,
  ⟨3869944,4130279⟩
]

theorem screenB541500Block07680_07712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07680 screenB541500Boundary07712 screenB541500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7680 screenB541500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07712_07744 : List CellEndpoint := [
  ⟨3869881,4130220⟩,
  ⟨3869817,4130160⟩,
  ⟨3869754,4130100⟩,
  ⟨3869690,4130041⟩,
  ⟨3869627,4129981⟩,
  ⟨3869563,4129922⟩,
  ⟨3869500,4129862⟩,
  ⟨3869436,4129802⟩,
  ⟨3869373,4129743⟩,
  ⟨3869309,4129683⟩,
  ⟨3869246,4129624⟩,
  ⟨3869183,4129564⟩,
  ⟨3869119,4129505⟩,
  ⟨3869056,4129445⟩,
  ⟨3868992,4129386⟩,
  ⟨3868929,4129326⟩,
  ⟨3868866,4129267⟩,
  ⟨3868802,4129207⟩,
  ⟨3868739,4129148⟩,
  ⟨3868675,4129088⟩,
  ⟨3868612,4129029⟩,
  ⟨3868549,4128969⟩,
  ⟨3868485,4128910⟩,
  ⟨3868422,4128850⟩,
  ⟨3868359,4128791⟩,
  ⟨3868295,4128731⟩,
  ⟨3868232,4128672⟩,
  ⟨3868169,4128612⟩,
  ⟨3868105,4128553⟩,
  ⟨3868042,4128494⟩,
  ⟨3867979,4128434⟩,
  ⟨3867916,4128375⟩
]

theorem screenB541500Block07712_07744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07712 screenB541500Boundary07744 screenB541500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7712 screenB541500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07744_07776 : List CellEndpoint := [
  ⟨3867852,4128315⟩,
  ⟨3867789,4128256⟩,
  ⟨3867726,4128197⟩,
  ⟨3867662,4128137⟩,
  ⟨3867599,4128078⟩,
  ⟨3867536,4128018⟩,
  ⟨3867473,4127959⟩,
  ⟨3867410,4127900⟩,
  ⟨3867346,4127840⟩,
  ⟨3867283,4127781⟩,
  ⟨3867220,4127722⟩,
  ⟨3867157,4127662⟩,
  ⟨3867094,4127603⟩,
  ⟨3867030,4127544⟩,
  ⟨3866967,4127484⟩,
  ⟨3866904,4127425⟩,
  ⟨3866841,4127366⟩,
  ⟨3866778,4127307⟩,
  ⟨3866715,4127247⟩,
  ⟨3866651,4127188⟩,
  ⟨3866588,4127129⟩,
  ⟨3866525,4127069⟩,
  ⟨3866462,4127010⟩,
  ⟨3866399,4126951⟩,
  ⟨3866336,4126892⟩,
  ⟨3866273,4126833⟩,
  ⟨3866210,4126773⟩,
  ⟨3866147,4126714⟩,
  ⟨3866083,4126655⟩,
  ⟨3866020,4126596⟩,
  ⟨3865957,4126536⟩,
  ⟨3865894,4126477⟩
]

theorem screenB541500Block07744_07776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07744 screenB541500Boundary07776 screenB541500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7744 screenB541500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07776_07808 : List CellEndpoint := [
  ⟨3865831,4126418⟩,
  ⟨3865768,4126359⟩,
  ⟨3865705,4126300⟩,
  ⟨3865642,4126241⟩,
  ⟨3865579,4126181⟩,
  ⟨3865516,4126122⟩,
  ⟨3865453,4126063⟩,
  ⟨3865390,4126004⟩,
  ⟨3865327,4125945⟩,
  ⟨3865264,4125886⟩,
  ⟨3865201,4125827⟩,
  ⟨3865138,4125768⟩,
  ⟨3865075,4125708⟩,
  ⟨3865012,4125649⟩,
  ⟨3864949,4125590⟩,
  ⟨3864886,4125531⟩,
  ⟨3864823,4125472⟩,
  ⟨3864760,4125413⟩,
  ⟨3864697,4125354⟩,
  ⟨3864635,4125295⟩,
  ⟨3864572,4125236⟩,
  ⟨3864509,4125177⟩,
  ⟨3864446,4125118⟩,
  ⟨3864383,4125059⟩,
  ⟨3864320,4125000⟩,
  ⟨3864257,4124941⟩,
  ⟨3864194,4124882⟩,
  ⟨3864131,4124823⟩,
  ⟨3864069,4124764⟩,
  ⟨3864006,4124705⟩,
  ⟨3863943,4124646⟩,
  ⟨3863880,4124587⟩
]

theorem screenB541500Block07776_07808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07776 screenB541500Boundary07808 screenB541500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7776 screenB541500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07808_07840 : List CellEndpoint := [
  ⟨3863817,4124528⟩,
  ⟨3863754,4124469⟩,
  ⟨3863691,4124410⟩,
  ⟨3863629,4124351⟩,
  ⟨3863566,4124292⟩,
  ⟨3863503,4124233⟩,
  ⟨3863440,4124174⟩,
  ⟨3863377,4124115⟩,
  ⟨3863315,4124056⟩,
  ⟨3863252,4123998⟩,
  ⟨3863189,4123939⟩,
  ⟨3863126,4123880⟩,
  ⟨3863064,4123821⟩,
  ⟨3863001,4123762⟩,
  ⟨3862938,4123703⟩,
  ⟨3862875,4123644⟩,
  ⟨3862813,4123585⟩,
  ⟨3862750,4123527⟩,
  ⟨3862687,4123468⟩,
  ⟨3862625,4123409⟩,
  ⟨3862562,4123350⟩,
  ⟨3862499,4123291⟩,
  ⟨3862437,4123232⟩,
  ⟨3862374,4123174⟩,
  ⟨3862311,4123115⟩,
  ⟨3862249,4123056⟩,
  ⟨3862186,4122997⟩,
  ⟨3862123,4122938⟩,
  ⟨3862061,4122880⟩,
  ⟨3861998,4122821⟩,
  ⟨3861935,4122762⟩,
  ⟨3861873,4122703⟩
]

theorem screenB541500Block07808_07840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07808 screenB541500Boundary07840 screenB541500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7808 screenB541500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07840_07872 : List CellEndpoint := [
  ⟨3861810,4122645⟩,
  ⟨3861748,4122586⟩,
  ⟨3861685,4122527⟩,
  ⟨3861622,4122468⟩,
  ⟨3861560,4122410⟩,
  ⟨3861497,4122351⟩,
  ⟨3861435,4122292⟩,
  ⟨3861372,4122234⟩,
  ⟨3861309,4122175⟩,
  ⟨3861247,4122116⟩,
  ⟨3861184,4122058⟩,
  ⟨3861122,4121999⟩,
  ⟨3861059,4121940⟩,
  ⟨3860997,4121882⟩,
  ⟨3860934,4121823⟩,
  ⟨3860872,4121764⟩,
  ⟨3860809,4121706⟩,
  ⟨3860747,4121647⟩,
  ⟨3860684,4121588⟩,
  ⟨3860622,4121530⟩,
  ⟨3860559,4121471⟩,
  ⟨3860497,4121413⟩,
  ⟨3860434,4121354⟩,
  ⟨3860372,4121295⟩,
  ⟨3860310,4121237⟩,
  ⟨3860247,4121178⟩,
  ⟨3860185,4121120⟩,
  ⟨3860122,4121061⟩,
  ⟨3860060,4121002⟩,
  ⟨3859997,4120944⟩,
  ⟨3859935,4120885⟩,
  ⟨3859873,4120827⟩
]

theorem screenB541500Block07840_07872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07840 screenB541500Boundary07872 screenB541500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7840 screenB541500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07872_07904 : List CellEndpoint := [
  ⟨3859810,4120768⟩,
  ⟨3859748,4120710⟩,
  ⟨3859685,4120651⟩,
  ⟨3859623,4120593⟩,
  ⟨3859561,4120534⟩,
  ⟨3859498,4120476⟩,
  ⟨3859436,4120417⟩,
  ⟨3859374,4120359⟩,
  ⟨3859311,4120300⟩,
  ⟨3859249,4120242⟩,
  ⟨3859187,4120183⟩,
  ⟨3859124,4120125⟩,
  ⟨3859062,4120066⟩,
  ⟨3859000,4120008⟩,
  ⟨3858937,4119950⟩,
  ⟨3858875,4119891⟩,
  ⟨3858813,4119833⟩,
  ⟨3858751,4119774⟩,
  ⟨3858688,4119716⟩,
  ⟨3858626,4119657⟩,
  ⟨3858564,4119599⟩,
  ⟨3858502,4119541⟩,
  ⟨3858439,4119482⟩,
  ⟨3858377,4119424⟩,
  ⟨3858315,4119366⟩,
  ⟨3858253,4119307⟩,
  ⟨3858190,4119249⟩,
  ⟨3858128,4119190⟩,
  ⟨3858066,4119132⟩,
  ⟨3858004,4119074⟩,
  ⟨3857942,4119015⟩,
  ⟨3857879,4118957⟩
]

theorem screenB541500Block07872_07904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07872 screenB541500Boundary07904 screenB541500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7872 screenB541500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07904_07936 : List CellEndpoint := [
  ⟨3857817,4118899⟩,
  ⟨3857755,4118840⟩,
  ⟨3857693,4118782⟩,
  ⟨3857631,4118724⟩,
  ⟨3857569,4118666⟩,
  ⟨3857506,4118607⟩,
  ⟨3857444,4118549⟩,
  ⟨3857382,4118491⟩,
  ⟨3857320,4118432⟩,
  ⟨3857258,4118374⟩,
  ⟨3857196,4118316⟩,
  ⟨3857134,4118258⟩,
  ⟨3857072,4118199⟩,
  ⟨3857010,4118141⟩,
  ⟨3856947,4118083⟩,
  ⟨3856885,4118025⟩,
  ⟨3856823,4117967⟩,
  ⟨3856761,4117908⟩,
  ⟨3856699,4117850⟩,
  ⟨3856637,4117792⟩,
  ⟨3856575,4117734⟩,
  ⟨3856513,4117676⟩,
  ⟨3856451,4117617⟩,
  ⟨3856389,4117559⟩,
  ⟨3856327,4117501⟩,
  ⟨3856265,4117443⟩,
  ⟨3856203,4117385⟩,
  ⟨3856141,4117327⟩,
  ⟨3856079,4117269⟩,
  ⟨3856017,4117210⟩,
  ⟨3855955,4117152⟩,
  ⟨3855893,4117094⟩
]

theorem screenB541500Block07904_07936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07904 screenB541500Boundary07936 screenB541500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7904 screenB541500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07936_07968 : List CellEndpoint := [
  ⟨3855831,4117036⟩,
  ⟨3855769,4116978⟩,
  ⟨3855707,4116920⟩,
  ⟨3855645,4116862⟩,
  ⟨3855583,4116804⟩,
  ⟨3855521,4116746⟩,
  ⟨3855459,4116688⟩,
  ⟨3855397,4116630⟩,
  ⟨3855336,4116571⟩,
  ⟨3855274,4116513⟩,
  ⟨3855212,4116455⟩,
  ⟨3855150,4116397⟩,
  ⟨3855088,4116339⟩,
  ⟨3855026,4116281⟩,
  ⟨3854964,4116223⟩,
  ⟨3854902,4116165⟩,
  ⟨3854841,4116107⟩,
  ⟨3854779,4116049⟩,
  ⟨3854717,4115991⟩,
  ⟨3854655,4115933⟩,
  ⟨3854593,4115875⟩,
  ⟨3854531,4115817⟩,
  ⟨3854470,4115759⟩,
  ⟨3854408,4115701⟩,
  ⟨3854346,4115643⟩,
  ⟨3854284,4115586⟩,
  ⟨3854222,4115528⟩,
  ⟨3854161,4115470⟩,
  ⟨3854099,4115412⟩,
  ⟨3854037,4115354⟩,
  ⟨3853975,4115296⟩,
  ⟨3853914,4115238⟩
]

theorem screenB541500Block07936_07968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07936 screenB541500Boundary07968 screenB541500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7936 screenB541500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07968_08000 : List CellEndpoint := [
  ⟨3853852,4115180⟩,
  ⟨3853790,4115122⟩,
  ⟨3853728,4115064⟩,
  ⟨3853667,4115006⟩,
  ⟨3853605,4114949⟩,
  ⟨3853543,4114891⟩,
  ⟨3853481,4114833⟩,
  ⟨3853420,4114775⟩,
  ⟨3853358,4114717⟩,
  ⟨3853296,4114659⟩,
  ⟨3853235,4114601⟩,
  ⟨3853173,4114544⟩,
  ⟨3853111,4114486⟩,
  ⟨3853050,4114428⟩,
  ⟨3852988,4114370⟩,
  ⟨3852926,4114312⟩,
  ⟨3852865,4114255⟩,
  ⟨3852803,4114197⟩,
  ⟨3852742,4114139⟩,
  ⟨3852680,4114081⟩,
  ⟨3852618,4114024⟩,
  ⟨3852557,4113966⟩,
  ⟨3852495,4113908⟩,
  ⟨3852433,4113850⟩,
  ⟨3852372,4113793⟩,
  ⟨3852310,4113735⟩,
  ⟨3852249,4113677⟩,
  ⟨3852187,4113619⟩,
  ⟨3852126,4113562⟩,
  ⟨3852064,4113504⟩,
  ⟨3852003,4113446⟩,
  ⟨3851941,4113389⟩
]

theorem screenB541500Block07968_08000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07968 screenB541500Boundary08000 screenB541500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7968 screenB541500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08000_08032 : List CellEndpoint := [
  ⟨3851879,4113331⟩,
  ⟨3851818,4113273⟩,
  ⟨3851756,4113215⟩,
  ⟨3851695,4113158⟩,
  ⟨3851633,4113100⟩,
  ⟨3851572,4113042⟩,
  ⟨3851510,4112985⟩,
  ⟨3851449,4112927⟩,
  ⟨3851387,4112870⟩,
  ⟨3851326,4112812⟩,
  ⟨3851264,4112754⟩,
  ⟨3851203,4112697⟩,
  ⟨3851141,4112639⟩,
  ⟨3851080,4112581⟩,
  ⟨3851019,4112524⟩,
  ⟨3850957,4112466⟩,
  ⟨3850896,4112409⟩,
  ⟨3850834,4112351⟩,
  ⟨3850773,4112294⟩,
  ⟨3850711,4112236⟩,
  ⟨3850650,4112178⟩,
  ⟨3850589,4112121⟩,
  ⟨3850527,4112063⟩,
  ⟨3850466,4112006⟩,
  ⟨3850404,4111948⟩,
  ⟨3850343,4111891⟩,
  ⟨3850282,4111833⟩,
  ⟨3850220,4111776⟩,
  ⟨3850159,4111718⟩,
  ⟨3850098,4111661⟩,
  ⟨3850036,4111603⟩,
  ⟨3849975,4111546⟩
]

theorem screenB541500Block08000_08032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08000 screenB541500Boundary08032 screenB541500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8000 screenB541500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08032_08064 : List CellEndpoint := [
  ⟨3849914,4111488⟩,
  ⟨3849852,4111431⟩,
  ⟨3849791,4111373⟩,
  ⟨3849730,4111316⟩,
  ⟨3849668,4111258⟩,
  ⟨3849607,4111201⟩,
  ⟨3849546,4111143⟩,
  ⟨3849484,4111086⟩,
  ⟨3849423,4111029⟩,
  ⟨3849362,4110971⟩,
  ⟨3849301,4110914⟩,
  ⟨3849239,4110856⟩,
  ⟨3849178,4110799⟩,
  ⟨3849117,4110741⟩,
  ⟨3849056,4110684⟩,
  ⟨3848994,4110627⟩,
  ⟨3848933,4110569⟩,
  ⟨3848872,4110512⟩,
  ⟨3848811,4110455⟩,
  ⟨3848749,4110397⟩,
  ⟨3848688,4110340⟩,
  ⟨3848627,4110282⟩,
  ⟨3848566,4110225⟩,
  ⟨3848505,4110168⟩,
  ⟨3848444,4110110⟩,
  ⟨3848382,4110053⟩,
  ⟨3848321,4109996⟩,
  ⟨3848260,4109939⟩,
  ⟨3848199,4109881⟩,
  ⟨3848138,4109824⟩,
  ⟨3848077,4109767⟩,
  ⟨3848016,4109709⟩
]

theorem screenB541500Block08032_08064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08032 screenB541500Boundary08064 screenB541500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8032 screenB541500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08064_08096 : List CellEndpoint := [
  ⟨3847954,4109652⟩,
  ⟨3847893,4109595⟩,
  ⟨3847832,4109538⟩,
  ⟨3847771,4109480⟩,
  ⟨3847710,4109423⟩,
  ⟨3847649,4109366⟩,
  ⟨3847588,4109309⟩,
  ⟨3847527,4109251⟩,
  ⟨3847466,4109194⟩,
  ⟨3847405,4109137⟩,
  ⟨3847344,4109080⟩,
  ⟨3847283,4109022⟩,
  ⟨3847221,4108965⟩,
  ⟨3847160,4108908⟩,
  ⟨3847099,4108851⟩,
  ⟨3847038,4108794⟩,
  ⟨3846977,4108736⟩,
  ⟨3846916,4108679⟩,
  ⟨3846855,4108622⟩,
  ⟨3846794,4108565⟩,
  ⟨3846733,4108508⟩,
  ⟨3846672,4108451⟩,
  ⟨3846611,4108394⟩,
  ⟨3846550,4108336⟩,
  ⟨3846489,4108279⟩,
  ⟨3846429,4108222⟩,
  ⟨3846368,4108165⟩,
  ⟨3846307,4108108⟩,
  ⟨3846246,4108051⟩,
  ⟨3846185,4107994⟩,
  ⟨3846124,4107937⟩,
  ⟨3846063,4107880⟩
]

theorem screenB541500Block08064_08096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08064 screenB541500Boundary08096 screenB541500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8064 screenB541500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08096_08128 : List CellEndpoint := [
  ⟨3846002,4107823⟩,
  ⟨3845941,4107765⟩,
  ⟨3845880,4107708⟩,
  ⟨3845819,4107651⟩,
  ⟨3845758,4107594⟩,
  ⟨3845698,4107537⟩,
  ⟨3845637,4107480⟩,
  ⟨3845576,4107423⟩,
  ⟨3845515,4107366⟩,
  ⟨3845454,4107309⟩,
  ⟨3845393,4107252⟩,
  ⟨3845332,4107195⟩,
  ⟨3845272,4107138⟩,
  ⟨3845211,4107081⟩,
  ⟨3845150,4107024⟩,
  ⟨3845089,4106967⟩,
  ⟨3845028,4106910⟩,
  ⟨3844968,4106853⟩,
  ⟨3844907,4106796⟩,
  ⟨3844846,4106739⟩,
  ⟨3844785,4106682⟩,
  ⟨3844724,4106625⟩,
  ⟨3844664,4106568⟩,
  ⟨3844603,4106512⟩,
  ⟨3844542,4106455⟩,
  ⟨3844481,4106398⟩,
  ⟨3844420,4106341⟩,
  ⟨3844360,4106284⟩,
  ⟨3844299,4106227⟩,
  ⟨3844238,4106170⟩,
  ⟨3844178,4106113⟩,
  ⟨3844117,4106056⟩
]

theorem screenB541500Block08096_08128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08096 screenB541500Boundary08128 screenB541500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8096 screenB541500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08128_08160 : List CellEndpoint := [
  ⟨3844056,4105999⟩,
  ⟨3843995,4105943⟩,
  ⟨3843935,4105886⟩,
  ⟨3843874,4105829⟩,
  ⟨3843813,4105772⟩,
  ⟨3843753,4105715⟩,
  ⟨3843692,4105658⟩,
  ⟨3843631,4105602⟩,
  ⟨3843571,4105545⟩,
  ⟨3843510,4105488⟩,
  ⟨3843449,4105431⟩,
  ⟨3843389,4105374⟩,
  ⟨3843328,4105317⟩,
  ⟨3843267,4105261⟩,
  ⟨3843207,4105204⟩,
  ⟨3843146,4105147⟩,
  ⟨3843085,4105090⟩,
  ⟨3843025,4105034⟩,
  ⟨3842964,4104977⟩,
  ⟨3842904,4104920⟩,
  ⟨3842843,4104863⟩,
  ⟨3842782,4104807⟩,
  ⟨3842722,4104750⟩,
  ⟨3842661,4104693⟩,
  ⟨3842601,4104636⟩,
  ⟨3842540,4104580⟩,
  ⟨3842480,4104523⟩,
  ⟨3842419,4104466⟩,
  ⟨3842359,4104410⟩,
  ⟨3842298,4104353⟩,
  ⟨3842238,4104296⟩,
  ⟨3842177,4104239⟩
]

theorem screenB541500Block08128_08160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08128 screenB541500Boundary08160 screenB541500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8128 screenB541500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08160_08192 : List CellEndpoint := [
  ⟨3842117,4104183⟩,
  ⟨3842056,4104126⟩,
  ⟨3841996,4104069⟩,
  ⟨3841935,4104013⟩,
  ⟨3841875,4103956⟩,
  ⟨3841814,4103900⟩,
  ⟨3841754,4103843⟩,
  ⟨3841693,4103786⟩,
  ⟨3841633,4103730⟩,
  ⟨3841572,4103673⟩,
  ⟨3841512,4103616⟩,
  ⟨3841451,4103560⟩,
  ⟨3841391,4103503⟩,
  ⟨3841330,4103447⟩,
  ⟨3841270,4103390⟩,
  ⟨3841210,4103333⟩,
  ⟨3841149,4103277⟩,
  ⟨3841089,4103220⟩,
  ⟨3841028,4103164⟩,
  ⟨3840968,4103107⟩,
  ⟨3840908,4103051⟩,
  ⟨3840847,4102994⟩,
  ⟨3840787,4102938⟩,
  ⟨3840727,4102881⟩,
  ⟨3840666,4102825⟩,
  ⟨3840606,4102768⟩,
  ⟨3840546,4102712⟩,
  ⟨3840485,4102655⟩,
  ⟨3840425,4102599⟩,
  ⟨3840365,4102542⟩,
  ⟨3840304,4102486⟩,
  ⟨3840244,4102429⟩
]

theorem screenB541500Block08160_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08160 screenB541500Boundary08192 screenB541500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8160 screenB541500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07168_07232 : List CellEndpoint := screenB541500Rows07168_07200++screenB541500Rows07200_07232
theorem screenB541500Block07168_07232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary07232 screenB541500Rows07168_07232 :=
  screenB541500Block07168_07200.append screenB541500Block07200_07232

def screenB541500Rows07232_07296 : List CellEndpoint := screenB541500Rows07232_07264++screenB541500Rows07264_07296
theorem screenB541500Block07232_07296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07232 screenB541500Boundary07296 screenB541500Rows07232_07296 :=
  screenB541500Block07232_07264.append screenB541500Block07264_07296

def screenB541500Rows07168_07296 : List CellEndpoint := screenB541500Rows07168_07232++screenB541500Rows07232_07296
theorem screenB541500Block07168_07296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary07296 screenB541500Rows07168_07296 :=
  screenB541500Block07168_07232.append screenB541500Block07232_07296

def screenB541500Rows07296_07360 : List CellEndpoint := screenB541500Rows07296_07328++screenB541500Rows07328_07360
theorem screenB541500Block07296_07360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07296 screenB541500Boundary07360 screenB541500Rows07296_07360 :=
  screenB541500Block07296_07328.append screenB541500Block07328_07360

def screenB541500Rows07360_07424 : List CellEndpoint := screenB541500Rows07360_07392++screenB541500Rows07392_07424
theorem screenB541500Block07360_07424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07360 screenB541500Boundary07424 screenB541500Rows07360_07424 :=
  screenB541500Block07360_07392.append screenB541500Block07392_07424

def screenB541500Rows07296_07424 : List CellEndpoint := screenB541500Rows07296_07360++screenB541500Rows07360_07424
theorem screenB541500Block07296_07424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07296 screenB541500Boundary07424 screenB541500Rows07296_07424 :=
  screenB541500Block07296_07360.append screenB541500Block07360_07424

def screenB541500Rows07168_07424 : List CellEndpoint := screenB541500Rows07168_07296++screenB541500Rows07296_07424
theorem screenB541500Block07168_07424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary07424 screenB541500Rows07168_07424 :=
  screenB541500Block07168_07296.append screenB541500Block07296_07424

def screenB541500Rows07424_07488 : List CellEndpoint := screenB541500Rows07424_07456++screenB541500Rows07456_07488
theorem screenB541500Block07424_07488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07424 screenB541500Boundary07488 screenB541500Rows07424_07488 :=
  screenB541500Block07424_07456.append screenB541500Block07456_07488

def screenB541500Rows07488_07552 : List CellEndpoint := screenB541500Rows07488_07520++screenB541500Rows07520_07552
theorem screenB541500Block07488_07552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07488 screenB541500Boundary07552 screenB541500Rows07488_07552 :=
  screenB541500Block07488_07520.append screenB541500Block07520_07552

def screenB541500Rows07424_07552 : List CellEndpoint := screenB541500Rows07424_07488++screenB541500Rows07488_07552
theorem screenB541500Block07424_07552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07424 screenB541500Boundary07552 screenB541500Rows07424_07552 :=
  screenB541500Block07424_07488.append screenB541500Block07488_07552

def screenB541500Rows07552_07616 : List CellEndpoint := screenB541500Rows07552_07584++screenB541500Rows07584_07616
theorem screenB541500Block07552_07616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07552 screenB541500Boundary07616 screenB541500Rows07552_07616 :=
  screenB541500Block07552_07584.append screenB541500Block07584_07616

def screenB541500Rows07616_07680 : List CellEndpoint := screenB541500Rows07616_07648++screenB541500Rows07648_07680
theorem screenB541500Block07616_07680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07616 screenB541500Boundary07680 screenB541500Rows07616_07680 :=
  screenB541500Block07616_07648.append screenB541500Block07648_07680

def screenB541500Rows07552_07680 : List CellEndpoint := screenB541500Rows07552_07616++screenB541500Rows07616_07680
theorem screenB541500Block07552_07680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07552 screenB541500Boundary07680 screenB541500Rows07552_07680 :=
  screenB541500Block07552_07616.append screenB541500Block07616_07680

def screenB541500Rows07424_07680 : List CellEndpoint := screenB541500Rows07424_07552++screenB541500Rows07552_07680
theorem screenB541500Block07424_07680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07424 screenB541500Boundary07680 screenB541500Rows07424_07680 :=
  screenB541500Block07424_07552.append screenB541500Block07552_07680

def screenB541500Rows07168_07680 : List CellEndpoint := screenB541500Rows07168_07424++screenB541500Rows07424_07680
theorem screenB541500Block07168_07680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary07680 screenB541500Rows07168_07680 :=
  screenB541500Block07168_07424.append screenB541500Block07424_07680

def screenB541500Rows07680_07744 : List CellEndpoint := screenB541500Rows07680_07712++screenB541500Rows07712_07744
theorem screenB541500Block07680_07744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07680 screenB541500Boundary07744 screenB541500Rows07680_07744 :=
  screenB541500Block07680_07712.append screenB541500Block07712_07744

def screenB541500Rows07744_07808 : List CellEndpoint := screenB541500Rows07744_07776++screenB541500Rows07776_07808
theorem screenB541500Block07744_07808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07744 screenB541500Boundary07808 screenB541500Rows07744_07808 :=
  screenB541500Block07744_07776.append screenB541500Block07776_07808

def screenB541500Rows07680_07808 : List CellEndpoint := screenB541500Rows07680_07744++screenB541500Rows07744_07808
theorem screenB541500Block07680_07808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07680 screenB541500Boundary07808 screenB541500Rows07680_07808 :=
  screenB541500Block07680_07744.append screenB541500Block07744_07808

def screenB541500Rows07808_07872 : List CellEndpoint := screenB541500Rows07808_07840++screenB541500Rows07840_07872
theorem screenB541500Block07808_07872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07808 screenB541500Boundary07872 screenB541500Rows07808_07872 :=
  screenB541500Block07808_07840.append screenB541500Block07840_07872

def screenB541500Rows07872_07936 : List CellEndpoint := screenB541500Rows07872_07904++screenB541500Rows07904_07936
theorem screenB541500Block07872_07936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07872 screenB541500Boundary07936 screenB541500Rows07872_07936 :=
  screenB541500Block07872_07904.append screenB541500Block07904_07936

def screenB541500Rows07808_07936 : List CellEndpoint := screenB541500Rows07808_07872++screenB541500Rows07872_07936
theorem screenB541500Block07808_07936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07808 screenB541500Boundary07936 screenB541500Rows07808_07936 :=
  screenB541500Block07808_07872.append screenB541500Block07872_07936

def screenB541500Rows07680_07936 : List CellEndpoint := screenB541500Rows07680_07808++screenB541500Rows07808_07936
theorem screenB541500Block07680_07936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07680 screenB541500Boundary07936 screenB541500Rows07680_07936 :=
  screenB541500Block07680_07808.append screenB541500Block07808_07936

def screenB541500Rows07936_08000 : List CellEndpoint := screenB541500Rows07936_07968++screenB541500Rows07968_08000
theorem screenB541500Block07936_08000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07936 screenB541500Boundary08000 screenB541500Rows07936_08000 :=
  screenB541500Block07936_07968.append screenB541500Block07968_08000

def screenB541500Rows08000_08064 : List CellEndpoint := screenB541500Rows08000_08032++screenB541500Rows08032_08064
theorem screenB541500Block08000_08064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08000 screenB541500Boundary08064 screenB541500Rows08000_08064 :=
  screenB541500Block08000_08032.append screenB541500Block08032_08064

def screenB541500Rows07936_08064 : List CellEndpoint := screenB541500Rows07936_08000++screenB541500Rows08000_08064
theorem screenB541500Block07936_08064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07936 screenB541500Boundary08064 screenB541500Rows07936_08064 :=
  screenB541500Block07936_08000.append screenB541500Block08000_08064

def screenB541500Rows08064_08128 : List CellEndpoint := screenB541500Rows08064_08096++screenB541500Rows08096_08128
theorem screenB541500Block08064_08128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08064 screenB541500Boundary08128 screenB541500Rows08064_08128 :=
  screenB541500Block08064_08096.append screenB541500Block08096_08128

def screenB541500Rows08128_08192 : List CellEndpoint := screenB541500Rows08128_08160++screenB541500Rows08160_08192
theorem screenB541500Block08128_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08128 screenB541500Boundary08192 screenB541500Rows08128_08192 :=
  screenB541500Block08128_08160.append screenB541500Block08160_08192

def screenB541500Rows08064_08192 : List CellEndpoint := screenB541500Rows08064_08128++screenB541500Rows08128_08192
theorem screenB541500Block08064_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08064 screenB541500Boundary08192 screenB541500Rows08064_08192 :=
  screenB541500Block08064_08128.append screenB541500Block08128_08192

def screenB541500Rows07936_08192 : List CellEndpoint := screenB541500Rows07936_08064++screenB541500Rows08064_08192
theorem screenB541500Block07936_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07936 screenB541500Boundary08192 screenB541500Rows07936_08192 :=
  screenB541500Block07936_08064.append screenB541500Block08064_08192

def screenB541500Rows07680_08192 : List CellEndpoint := screenB541500Rows07680_07936++screenB541500Rows07936_08192
theorem screenB541500Block07680_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07680 screenB541500Boundary08192 screenB541500Rows07680_08192 :=
  screenB541500Block07680_07936.append screenB541500Block07936_08192

def screenB541500Rows07168_08192 : List CellEndpoint := screenB541500Rows07168_07680++screenB541500Rows07680_08192
theorem screenB541500Block07168_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07168 screenB541500Boundary08192 screenB541500Rows07168_08192 :=
  screenB541500Block07168_07680.append screenB541500Block07680_08192

end V8.RealModel.ScreenGrid
