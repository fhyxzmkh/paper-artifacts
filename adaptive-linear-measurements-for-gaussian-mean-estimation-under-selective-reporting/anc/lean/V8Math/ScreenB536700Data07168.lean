import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows07168_07200 : List CellEndpoint := [
  ⟨3903324,4161659⟩,
  ⟨3903256,4161595⟩,
  ⟨3903188,4161532⟩,
  ⟨3903121,4161468⟩,
  ⟨3903053,4161404⟩,
  ⟨3902985,4161341⟩,
  ⟨3902918,4161277⟩,
  ⟨3902850,4161213⟩,
  ⟨3902782,4161150⟩,
  ⟨3902715,4161086⟩,
  ⟨3902647,4161023⟩,
  ⟨3902580,4160959⟩,
  ⟨3902512,4160895⟩,
  ⟨3902444,4160832⟩,
  ⟨3902377,4160768⟩,
  ⟨3902309,4160705⟩,
  ⟨3902242,4160641⟩,
  ⟨3902174,4160577⟩,
  ⟨3902107,4160514⟩,
  ⟨3902039,4160450⟩,
  ⟨3901972,4160387⟩,
  ⟨3901904,4160323⟩,
  ⟨3901837,4160260⟩,
  ⟨3901769,4160196⟩,
  ⟨3901702,4160133⟩,
  ⟨3901634,4160069⟩,
  ⟨3901567,4160006⟩,
  ⟨3901499,4159942⟩,
  ⟨3901432,4159879⟩,
  ⟨3901364,4159815⟩,
  ⟨3901297,4159752⟩,
  ⟨3901229,4159688⟩
]

theorem screenB536700Block07168_07200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary07200 screenB536700Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7168 screenB536700Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07200_07232 : List CellEndpoint := [
  ⟨3901162,4159625⟩,
  ⟨3901094,4159561⟩,
  ⟨3901027,4159498⟩,
  ⟨3900960,4159434⟩,
  ⟨3900892,4159371⟩,
  ⟨3900825,4159308⟩,
  ⟨3900758,4159244⟩,
  ⟨3900690,4159181⟩,
  ⟨3900623,4159117⟩,
  ⟨3900555,4159054⟩,
  ⟨3900488,4158991⟩,
  ⟨3900421,4158927⟩,
  ⟨3900353,4158864⟩,
  ⟨3900286,4158801⟩,
  ⟨3900219,4158737⟩,
  ⟨3900151,4158674⟩,
  ⟨3900084,4158611⟩,
  ⟨3900017,4158547⟩,
  ⟨3899950,4158484⟩,
  ⟨3899882,4158421⟩,
  ⟨3899815,4158357⟩,
  ⟨3899748,4158294⟩,
  ⟨3899681,4158231⟩,
  ⟨3899613,4158168⟩,
  ⟨3899546,4158104⟩,
  ⟨3899479,4158041⟩,
  ⟨3899412,4157978⟩,
  ⟨3899344,4157915⟩,
  ⟨3899277,4157851⟩,
  ⟨3899210,4157788⟩,
  ⟨3899143,4157725⟩,
  ⟨3899076,4157662⟩
]

theorem screenB536700Block07200_07232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07200 screenB536700Boundary07232 screenB536700Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7200 screenB536700Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07232_07264 : List CellEndpoint := [
  ⟨3899009,4157598⟩,
  ⟨3898941,4157535⟩,
  ⟨3898874,4157472⟩,
  ⟨3898807,4157409⟩,
  ⟨3898740,4157346⟩,
  ⟨3898673,4157283⟩,
  ⟨3898606,4157219⟩,
  ⟨3898539,4157156⟩,
  ⟨3898471,4157093⟩,
  ⟨3898404,4157030⟩,
  ⟨3898337,4156967⟩,
  ⟨3898270,4156904⟩,
  ⟨3898203,4156841⟩,
  ⟨3898136,4156778⟩,
  ⟨3898069,4156714⟩,
  ⟨3898002,4156651⟩,
  ⟨3897935,4156588⟩,
  ⟨3897868,4156525⟩,
  ⟨3897801,4156462⟩,
  ⟨3897734,4156399⟩,
  ⟨3897667,4156336⟩,
  ⟨3897600,4156273⟩,
  ⟨3897533,4156210⟩,
  ⟨3897466,4156147⟩,
  ⟨3897399,4156084⟩,
  ⟨3897332,4156021⟩,
  ⟨3897265,4155958⟩,
  ⟨3897198,4155895⟩,
  ⟨3897131,4155832⟩,
  ⟨3897064,4155769⟩,
  ⟨3896997,4155706⟩,
  ⟨3896930,4155643⟩
]

theorem screenB536700Block07232_07264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07232 screenB536700Boundary07264 screenB536700Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7232 screenB536700Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07264_07296 : List CellEndpoint := [
  ⟨3896863,4155580⟩,
  ⟨3896796,4155517⟩,
  ⟨3896730,4155454⟩,
  ⟨3896663,4155391⟩,
  ⟨3896596,4155328⟩,
  ⟨3896529,4155266⟩,
  ⟨3896462,4155203⟩,
  ⟨3896395,4155140⟩,
  ⟨3896328,4155077⟩,
  ⟨3896262,4155014⟩,
  ⟨3896195,4154951⟩,
  ⟨3896128,4154888⟩,
  ⟨3896061,4154825⟩,
  ⟨3895994,4154763⟩,
  ⟨3895927,4154700⟩,
  ⟨3895861,4154637⟩,
  ⟨3895794,4154574⟩,
  ⟨3895727,4154511⟩,
  ⟨3895660,4154448⟩,
  ⟨3895594,4154386⟩,
  ⟨3895527,4154323⟩,
  ⟨3895460,4154260⟩,
  ⟨3895393,4154197⟩,
  ⟨3895327,4154135⟩,
  ⟨3895260,4154072⟩,
  ⟨3895193,4154009⟩,
  ⟨3895126,4153946⟩,
  ⟨3895060,4153884⟩,
  ⟨3894993,4153821⟩,
  ⟨3894926,4153758⟩,
  ⟨3894860,4153695⟩,
  ⟨3894793,4153633⟩
]

theorem screenB536700Block07264_07296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07264 screenB536700Boundary07296 screenB536700Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7264 screenB536700Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07296_07328 : List CellEndpoint := [
  ⟨3894726,4153570⟩,
  ⟨3894660,4153507⟩,
  ⟨3894593,4153445⟩,
  ⟨3894526,4153382⟩,
  ⟨3894460,4153319⟩,
  ⟨3894393,4153257⟩,
  ⟨3894327,4153194⟩,
  ⟨3894260,4153131⟩,
  ⟨3894193,4153069⟩,
  ⟨3894127,4153006⟩,
  ⟨3894060,4152943⟩,
  ⟨3893994,4152881⟩,
  ⟨3893927,4152818⟩,
  ⟨3893861,4152756⟩,
  ⟨3893794,4152693⟩,
  ⟨3893728,4152630⟩,
  ⟨3893661,4152568⟩,
  ⟨3893594,4152505⟩,
  ⟨3893528,4152443⟩,
  ⟨3893461,4152380⟩,
  ⟨3893395,4152318⟩,
  ⟨3893328,4152255⟩,
  ⟨3893262,4152192⟩,
  ⟨3893196,4152130⟩,
  ⟨3893129,4152067⟩,
  ⟨3893063,4152005⟩,
  ⟨3892996,4151942⟩,
  ⟨3892930,4151880⟩,
  ⟨3892863,4151817⟩,
  ⟨3892797,4151755⟩,
  ⟨3892730,4151693⟩,
  ⟨3892664,4151630⟩
]

theorem screenB536700Block07296_07328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07296 screenB536700Boundary07328 screenB536700Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7296 screenB536700Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07328_07360 : List CellEndpoint := [
  ⟨3892598,4151568⟩,
  ⟨3892531,4151505⟩,
  ⟨3892465,4151443⟩,
  ⟨3892398,4151380⟩,
  ⟨3892332,4151318⟩,
  ⟨3892266,4151255⟩,
  ⟨3892199,4151193⟩,
  ⟨3892133,4151131⟩,
  ⟨3892067,4151068⟩,
  ⟨3892000,4151006⟩,
  ⟨3891934,4150943⟩,
  ⟨3891868,4150881⟩,
  ⟨3891801,4150819⟩,
  ⟨3891735,4150756⟩,
  ⟨3891669,4150694⟩,
  ⟨3891603,4150632⟩,
  ⟨3891536,4150569⟩,
  ⟨3891470,4150507⟩,
  ⟨3891404,4150445⟩,
  ⟨3891337,4150382⟩,
  ⟨3891271,4150320⟩,
  ⟨3891205,4150258⟩,
  ⟨3891139,4150196⟩,
  ⟨3891072,4150133⟩,
  ⟨3891006,4150071⟩,
  ⟨3890940,4150009⟩,
  ⟨3890874,4149946⟩,
  ⟨3890808,4149884⟩,
  ⟨3890741,4149822⟩,
  ⟨3890675,4149760⟩,
  ⟨3890609,4149698⟩,
  ⟨3890543,4149635⟩
]

theorem screenB536700Block07328_07360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07328 screenB536700Boundary07360 screenB536700Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7328 screenB536700Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07360_07392 : List CellEndpoint := [
  ⟨3890477,4149573⟩,
  ⟨3890411,4149511⟩,
  ⟨3890344,4149449⟩,
  ⟨3890278,4149387⟩,
  ⟨3890212,4149324⟩,
  ⟨3890146,4149262⟩,
  ⟨3890080,4149200⟩,
  ⟨3890014,4149138⟩,
  ⟨3889948,4149076⟩,
  ⟨3889882,4149014⟩,
  ⟨3889816,4148951⟩,
  ⟨3889750,4148889⟩,
  ⟨3889683,4148827⟩,
  ⟨3889617,4148765⟩,
  ⟨3889551,4148703⟩,
  ⟨3889485,4148641⟩,
  ⟨3889419,4148579⟩,
  ⟨3889353,4148517⟩,
  ⟨3889287,4148455⟩,
  ⟨3889221,4148393⟩,
  ⟨3889155,4148331⟩,
  ⟨3889089,4148268⟩,
  ⟨3889023,4148206⟩,
  ⟨3888957,4148144⟩,
  ⟨3888891,4148082⟩,
  ⟨3888825,4148020⟩,
  ⟨3888759,4147958⟩,
  ⟨3888694,4147896⟩,
  ⟨3888628,4147834⟩,
  ⟨3888562,4147772⟩,
  ⟨3888496,4147710⟩,
  ⟨3888430,4147648⟩
]

theorem screenB536700Block07360_07392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07360 screenB536700Boundary07392 screenB536700Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7360 screenB536700Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07392_07424 : List CellEndpoint := [
  ⟨3888364,4147586⟩,
  ⟨3888298,4147524⟩,
  ⟨3888232,4147462⟩,
  ⟨3888166,4147401⟩,
  ⟨3888100,4147339⟩,
  ⟨3888035,4147277⟩,
  ⟨3887969,4147215⟩,
  ⟨3887903,4147153⟩,
  ⟨3887837,4147091⟩,
  ⟨3887771,4147029⟩,
  ⟨3887705,4146967⟩,
  ⟨3887639,4146905⟩,
  ⟨3887574,4146843⟩,
  ⟨3887508,4146782⟩,
  ⟨3887442,4146720⟩,
  ⟨3887376,4146658⟩,
  ⟨3887310,4146596⟩,
  ⟨3887245,4146534⟩,
  ⟨3887179,4146472⟩,
  ⟨3887113,4146410⟩,
  ⟨3887047,4146349⟩,
  ⟨3886982,4146287⟩,
  ⟨3886916,4146225⟩,
  ⟨3886850,4146163⟩,
  ⟨3886784,4146101⟩,
  ⟨3886719,4146040⟩,
  ⟨3886653,4145978⟩,
  ⟨3886587,4145916⟩,
  ⟨3886522,4145854⟩,
  ⟨3886456,4145793⟩,
  ⟨3886390,4145731⟩,
  ⟨3886325,4145669⟩
]

theorem screenB536700Block07392_07424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07392 screenB536700Boundary07424 screenB536700Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7392 screenB536700Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07424_07456 : List CellEndpoint := [
  ⟨3886259,4145607⟩,
  ⟨3886193,4145546⟩,
  ⟨3886128,4145484⟩,
  ⟨3886062,4145422⟩,
  ⟨3885996,4145361⟩,
  ⟨3885931,4145299⟩,
  ⟨3885865,4145237⟩,
  ⟨3885800,4145176⟩,
  ⟨3885734,4145114⟩,
  ⟨3885668,4145052⟩,
  ⟨3885603,4144991⟩,
  ⟨3885537,4144929⟩,
  ⟨3885472,4144867⟩,
  ⟨3885406,4144806⟩,
  ⟨3885341,4144744⟩,
  ⟨3885275,4144682⟩,
  ⟨3885210,4144621⟩,
  ⟨3885144,4144559⟩,
  ⟨3885078,4144498⟩,
  ⟨3885013,4144436⟩,
  ⟨3884947,4144374⟩,
  ⟨3884882,4144313⟩,
  ⟨3884816,4144251⟩,
  ⟨3884751,4144190⟩,
  ⟨3884685,4144128⟩,
  ⟨3884620,4144067⟩,
  ⟨3884555,4144005⟩,
  ⟨3884489,4143944⟩,
  ⟨3884424,4143882⟩,
  ⟨3884358,4143821⟩,
  ⟨3884293,4143759⟩,
  ⟨3884227,4143698⟩
]

theorem screenB536700Block07424_07456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07424 screenB536700Boundary07456 screenB536700Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7424 screenB536700Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07456_07488 : List CellEndpoint := [
  ⟨3884162,4143636⟩,
  ⟨3884097,4143575⟩,
  ⟨3884031,4143513⟩,
  ⟨3883966,4143452⟩,
  ⟨3883900,4143390⟩,
  ⟨3883835,4143329⟩,
  ⟨3883770,4143267⟩,
  ⟨3883704,4143206⟩,
  ⟨3883639,4143144⟩,
  ⟨3883573,4143083⟩,
  ⟨3883508,4143022⟩,
  ⟨3883443,4142960⟩,
  ⟨3883377,4142899⟩,
  ⟨3883312,4142837⟩,
  ⟨3883247,4142776⟩,
  ⟨3883182,4142715⟩,
  ⟨3883116,4142653⟩,
  ⟨3883051,4142592⟩,
  ⟨3882986,4142531⟩,
  ⟨3882920,4142469⟩,
  ⟨3882855,4142408⟩,
  ⟨3882790,4142347⟩,
  ⟨3882725,4142285⟩,
  ⟨3882659,4142224⟩,
  ⟨3882594,4142163⟩,
  ⟨3882529,4142101⟩,
  ⟨3882464,4142040⟩,
  ⟨3882398,4141979⟩,
  ⟨3882333,4141917⟩,
  ⟨3882268,4141856⟩,
  ⟨3882203,4141795⟩,
  ⟨3882138,4141734⟩
]

theorem screenB536700Block07456_07488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07456 screenB536700Boundary07488 screenB536700Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7456 screenB536700Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07488_07520 : List CellEndpoint := [
  ⟨3882072,4141672⟩,
  ⟨3882007,4141611⟩,
  ⟨3881942,4141550⟩,
  ⟨3881877,4141489⟩,
  ⟨3881812,4141427⟩,
  ⟨3881747,4141366⟩,
  ⟨3881682,4141305⟩,
  ⟨3881616,4141244⟩,
  ⟨3881551,4141183⟩,
  ⟨3881486,4141121⟩,
  ⟨3881421,4141060⟩,
  ⟨3881356,4140999⟩,
  ⟨3881291,4140938⟩,
  ⟨3881226,4140877⟩,
  ⟨3881161,4140816⟩,
  ⟨3881096,4140754⟩,
  ⟨3881031,4140693⟩,
  ⟨3880966,4140632⟩,
  ⟨3880901,4140571⟩,
  ⟨3880836,4140510⟩,
  ⟨3880771,4140449⟩,
  ⟨3880706,4140388⟩,
  ⟨3880641,4140327⟩,
  ⟨3880576,4140266⟩,
  ⟨3880511,4140205⟩,
  ⟨3880446,4140143⟩,
  ⟨3880381,4140082⟩,
  ⟨3880316,4140021⟩,
  ⟨3880251,4139960⟩,
  ⟨3880186,4139899⟩,
  ⟨3880121,4139838⟩,
  ⟨3880056,4139777⟩
]

theorem screenB536700Block07488_07520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07488 screenB536700Boundary07520 screenB536700Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7488 screenB536700Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07520_07552 : List CellEndpoint := [
  ⟨3879991,4139716⟩,
  ⟨3879926,4139655⟩,
  ⟨3879861,4139594⟩,
  ⟨3879796,4139533⟩,
  ⟨3879731,4139472⟩,
  ⟨3879666,4139411⟩,
  ⟨3879601,4139350⟩,
  ⟨3879537,4139289⟩,
  ⟨3879472,4139228⟩,
  ⟨3879407,4139167⟩,
  ⟨3879342,4139106⟩,
  ⟨3879277,4139045⟩,
  ⟨3879212,4138985⟩,
  ⟨3879147,4138924⟩,
  ⟨3879083,4138863⟩,
  ⟨3879018,4138802⟩,
  ⟨3878953,4138741⟩,
  ⟨3878888,4138680⟩,
  ⟨3878823,4138619⟩,
  ⟨3878758,4138558⟩,
  ⟨3878694,4138497⟩,
  ⟨3878629,4138437⟩,
  ⟨3878564,4138376⟩,
  ⟨3878499,4138315⟩,
  ⟨3878435,4138254⟩,
  ⟨3878370,4138193⟩,
  ⟨3878305,4138132⟩,
  ⟨3878240,4138071⟩,
  ⟨3878176,4138011⟩,
  ⟨3878111,4137950⟩,
  ⟨3878046,4137889⟩,
  ⟨3877982,4137828⟩
]

theorem screenB536700Block07520_07552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07520 screenB536700Boundary07552 screenB536700Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7520 screenB536700Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07552_07584 : List CellEndpoint := [
  ⟨3877917,4137767⟩,
  ⟨3877852,4137707⟩,
  ⟨3877787,4137646⟩,
  ⟨3877723,4137585⟩,
  ⟨3877658,4137524⟩,
  ⟨3877593,4137464⟩,
  ⟨3877529,4137403⟩,
  ⟨3877464,4137342⟩,
  ⟨3877400,4137281⟩,
  ⟨3877335,4137221⟩,
  ⟨3877270,4137160⟩,
  ⟨3877206,4137099⟩,
  ⟨3877141,4137039⟩,
  ⟨3877076,4136978⟩,
  ⟨3877012,4136917⟩,
  ⟨3876947,4136857⟩,
  ⟨3876883,4136796⟩,
  ⟨3876818,4136735⟩,
  ⟨3876754,4136675⟩,
  ⟨3876689,4136614⟩,
  ⟨3876624,4136553⟩,
  ⟨3876560,4136493⟩,
  ⟨3876495,4136432⟩,
  ⟨3876431,4136371⟩,
  ⟨3876366,4136311⟩,
  ⟨3876302,4136250⟩,
  ⟨3876237,4136190⟩,
  ⟨3876173,4136129⟩,
  ⟨3876108,4136068⟩,
  ⟨3876044,4136008⟩,
  ⟨3875979,4135947⟩,
  ⟨3875915,4135887⟩
]

theorem screenB536700Block07552_07584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07552 screenB536700Boundary07584 screenB536700Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7552 screenB536700Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07584_07616 : List CellEndpoint := [
  ⟨3875850,4135826⟩,
  ⟨3875786,4135766⟩,
  ⟨3875721,4135705⟩,
  ⟨3875657,4135645⟩,
  ⟨3875593,4135584⟩,
  ⟨3875528,4135524⟩,
  ⟨3875464,4135463⟩,
  ⟨3875399,4135402⟩,
  ⟨3875335,4135342⟩,
  ⟨3875270,4135282⟩,
  ⟨3875206,4135221⟩,
  ⟨3875142,4135161⟩,
  ⟨3875077,4135100⟩,
  ⟨3875013,4135040⟩,
  ⟨3874949,4134979⟩,
  ⟨3874884,4134919⟩,
  ⟨3874820,4134858⟩,
  ⟨3874756,4134798⟩,
  ⟨3874691,4134737⟩,
  ⟨3874627,4134677⟩,
  ⟨3874563,4134617⟩,
  ⟨3874498,4134556⟩,
  ⟨3874434,4134496⟩,
  ⟨3874370,4134435⟩,
  ⟨3874305,4134375⟩,
  ⟨3874241,4134315⟩,
  ⟨3874177,4134254⟩,
  ⟨3874113,4134194⟩,
  ⟨3874048,4134134⟩,
  ⟨3873984,4134073⟩,
  ⟨3873920,4134013⟩,
  ⟨3873856,4133953⟩
]

theorem screenB536700Block07584_07616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07584 screenB536700Boundary07616 screenB536700Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7584 screenB536700Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07616_07648 : List CellEndpoint := [
  ⟨3873791,4133892⟩,
  ⟨3873727,4133832⟩,
  ⟨3873663,4133772⟩,
  ⟨3873599,4133711⟩,
  ⟨3873535,4133651⟩,
  ⟨3873470,4133591⟩,
  ⟨3873406,4133530⟩,
  ⟨3873342,4133470⟩,
  ⟨3873278,4133410⟩,
  ⟨3873214,4133350⟩,
  ⟨3873149,4133289⟩,
  ⟨3873085,4133229⟩,
  ⟨3873021,4133169⟩,
  ⟨3872957,4133109⟩,
  ⟨3872893,4133048⟩,
  ⟨3872829,4132988⟩,
  ⟨3872765,4132928⟩,
  ⟨3872701,4132868⟩,
  ⟨3872636,4132808⟩,
  ⟨3872572,4132747⟩,
  ⟨3872508,4132687⟩,
  ⟨3872444,4132627⟩,
  ⟨3872380,4132567⟩,
  ⟨3872316,4132507⟩,
  ⟨3872252,4132447⟩,
  ⟨3872188,4132386⟩,
  ⟨3872124,4132326⟩,
  ⟨3872060,4132266⟩,
  ⟨3871996,4132206⟩,
  ⟨3871932,4132146⟩,
  ⟨3871868,4132086⟩,
  ⟨3871804,4132026⟩
]

theorem screenB536700Block07616_07648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07616 screenB536700Boundary07648 screenB536700Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7616 screenB536700Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07648_07680 : List CellEndpoint := [
  ⟨3871740,4131966⟩,
  ⟨3871676,4131905⟩,
  ⟨3871612,4131845⟩,
  ⟨3871548,4131785⟩,
  ⟨3871484,4131725⟩,
  ⟨3871420,4131665⟩,
  ⟨3871356,4131605⟩,
  ⟨3871292,4131545⟩,
  ⟨3871228,4131485⟩,
  ⟨3871164,4131425⟩,
  ⟨3871100,4131365⟩,
  ⟨3871036,4131305⟩,
  ⟨3870972,4131245⟩,
  ⟨3870908,4131185⟩,
  ⟨3870845,4131125⟩,
  ⟨3870781,4131065⟩,
  ⟨3870717,4131005⟩,
  ⟨3870653,4130945⟩,
  ⟨3870589,4130885⟩,
  ⟨3870525,4130825⟩,
  ⟨3870461,4130765⟩,
  ⟨3870397,4130705⟩,
  ⟨3870334,4130645⟩,
  ⟨3870270,4130585⟩,
  ⟨3870206,4130525⟩,
  ⟨3870142,4130465⟩,
  ⟨3870078,4130405⟩,
  ⟨3870015,4130346⟩,
  ⟨3869951,4130286⟩,
  ⟨3869887,4130226⟩,
  ⟨3869823,4130166⟩,
  ⟨3869759,4130106⟩
]

theorem screenB536700Block07648_07680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07648 screenB536700Boundary07680 screenB536700Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7648 screenB536700Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07680_07712 : List CellEndpoint := [
  ⟨3869696,4130046⟩,
  ⟨3869632,4129986⟩,
  ⟨3869568,4129926⟩,
  ⟨3869504,4129867⟩,
  ⟨3869441,4129807⟩,
  ⟨3869377,4129747⟩,
  ⟨3869313,4129687⟩,
  ⟨3869249,4129627⟩,
  ⟨3869186,4129567⟩,
  ⟨3869122,4129508⟩,
  ⟨3869058,4129448⟩,
  ⟨3868995,4129388⟩,
  ⟨3868931,4129328⟩,
  ⟨3868867,4129268⟩,
  ⟨3868804,4129209⟩,
  ⟨3868740,4129149⟩,
  ⟨3868676,4129089⟩,
  ⟨3868613,4129029⟩,
  ⟨3868549,4128970⟩,
  ⟨3868485,4128910⟩,
  ⟨3868422,4128850⟩,
  ⟨3868358,4128790⟩,
  ⟨3868294,4128731⟩,
  ⟨3868231,4128671⟩,
  ⟨3868167,4128611⟩,
  ⟨3868104,4128552⟩,
  ⟨3868040,4128492⟩,
  ⟨3867977,4128432⟩,
  ⟨3867913,4128373⟩,
  ⟨3867849,4128313⟩,
  ⟨3867786,4128253⟩,
  ⟨3867722,4128194⟩
]

theorem screenB536700Block07680_07712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07680 screenB536700Boundary07712 screenB536700Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7680 screenB536700Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07712_07744 : List CellEndpoint := [
  ⟨3867659,4128134⟩,
  ⟨3867595,4128074⟩,
  ⟨3867532,4128015⟩,
  ⟨3867468,4127955⟩,
  ⟨3867405,4127895⟩,
  ⟨3867341,4127836⟩,
  ⟨3867278,4127776⟩,
  ⟨3867214,4127717⟩,
  ⟨3867151,4127657⟩,
  ⟨3867087,4127597⟩,
  ⟨3867024,4127538⟩,
  ⟨3866960,4127478⟩,
  ⟨3866897,4127419⟩,
  ⟨3866833,4127359⟩,
  ⟨3866770,4127300⟩,
  ⟨3866706,4127240⟩,
  ⟨3866643,4127180⟩,
  ⟨3866580,4127121⟩,
  ⟨3866516,4127061⟩,
  ⟨3866453,4127002⟩,
  ⟨3866389,4126942⟩,
  ⟨3866326,4126883⟩,
  ⟨3866263,4126823⟩,
  ⟨3866199,4126764⟩,
  ⟨3866136,4126704⟩,
  ⟨3866073,4126645⟩,
  ⟨3866009,4126585⟩,
  ⟨3865946,4126526⟩,
  ⟨3865882,4126467⟩,
  ⟨3865819,4126407⟩,
  ⟨3865756,4126348⟩,
  ⟨3865692,4126288⟩
]

theorem screenB536700Block07712_07744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07712 screenB536700Boundary07744 screenB536700Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7712 screenB536700Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07744_07776 : List CellEndpoint := [
  ⟨3865629,4126229⟩,
  ⟨3865566,4126169⟩,
  ⟨3865503,4126110⟩,
  ⟨3865439,4126051⟩,
  ⟨3865376,4125991⟩,
  ⟨3865313,4125932⟩,
  ⟨3865249,4125872⟩,
  ⟨3865186,4125813⟩,
  ⟨3865123,4125754⟩,
  ⟨3865060,4125694⟩,
  ⟨3864996,4125635⟩,
  ⟨3864933,4125575⟩,
  ⟨3864870,4125516⟩,
  ⟨3864807,4125457⟩,
  ⟨3864743,4125397⟩,
  ⟨3864680,4125338⟩,
  ⟨3864617,4125279⟩,
  ⟨3864554,4125220⟩,
  ⟨3864491,4125160⟩,
  ⟨3864427,4125101⟩,
  ⟨3864364,4125042⟩,
  ⟨3864301,4124982⟩,
  ⟨3864238,4124923⟩,
  ⟨3864175,4124864⟩,
  ⟨3864112,4124805⟩,
  ⟨3864048,4124745⟩,
  ⟨3863985,4124686⟩,
  ⟨3863922,4124627⟩,
  ⟨3863859,4124568⟩,
  ⟨3863796,4124508⟩,
  ⟨3863733,4124449⟩,
  ⟨3863670,4124390⟩
]

theorem screenB536700Block07744_07776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07744 screenB536700Boundary07776 screenB536700Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7744 screenB536700Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07776_07808 : List CellEndpoint := [
  ⟨3863607,4124331⟩,
  ⟨3863544,4124271⟩,
  ⟨3863480,4124212⟩,
  ⟨3863417,4124153⟩,
  ⟨3863354,4124094⟩,
  ⟨3863291,4124035⟩,
  ⟨3863228,4123976⟩,
  ⟨3863165,4123916⟩,
  ⟨3863102,4123857⟩,
  ⟨3863039,4123798⟩,
  ⟨3862976,4123739⟩,
  ⟨3862913,4123680⟩,
  ⟨3862850,4123621⟩,
  ⟨3862787,4123562⟩,
  ⟨3862724,4123502⟩,
  ⟨3862661,4123443⟩,
  ⟨3862598,4123384⟩,
  ⟨3862535,4123325⟩,
  ⟨3862472,4123266⟩,
  ⟨3862409,4123207⟩,
  ⟨3862346,4123148⟩,
  ⟨3862283,4123089⟩,
  ⟨3862220,4123030⟩,
  ⟨3862157,4122971⟩,
  ⟨3862094,4122912⟩,
  ⟨3862032,4122853⟩,
  ⟨3861969,4122794⟩,
  ⟨3861906,4122735⟩,
  ⟨3861843,4122676⟩,
  ⟨3861780,4122617⟩,
  ⟨3861717,4122558⟩,
  ⟨3861654,4122499⟩
]

theorem screenB536700Block07776_07808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07776 screenB536700Boundary07808 screenB536700Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7776 screenB536700Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07808_07840 : List CellEndpoint := [
  ⟨3861591,4122440⟩,
  ⟨3861528,4122381⟩,
  ⟨3861466,4122322⟩,
  ⟨3861403,4122263⟩,
  ⟨3861340,4122204⟩,
  ⟨3861277,4122145⟩,
  ⟨3861214,4122086⟩,
  ⟨3861151,4122027⟩,
  ⟨3861089,4121968⟩,
  ⟨3861026,4121909⟩,
  ⟨3860963,4121850⟩,
  ⟨3860900,4121791⟩,
  ⟨3860837,4121732⟩,
  ⟨3860775,4121673⟩,
  ⟨3860712,4121614⟩,
  ⟨3860649,4121556⟩,
  ⟨3860586,4121497⟩,
  ⟨3860524,4121438⟩,
  ⟨3860461,4121379⟩,
  ⟨3860398,4121320⟩,
  ⟨3860335,4121261⟩,
  ⟨3860273,4121202⟩,
  ⟨3860210,4121144⟩,
  ⟨3860147,4121085⟩,
  ⟨3860085,4121026⟩,
  ⟨3860022,4120967⟩,
  ⟨3859959,4120908⟩,
  ⟨3859896,4120849⟩,
  ⟨3859834,4120791⟩,
  ⟨3859771,4120732⟩,
  ⟨3859708,4120673⟩,
  ⟨3859646,4120614⟩
]

theorem screenB536700Block07808_07840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07808 screenB536700Boundary07840 screenB536700Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7808 screenB536700Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07840_07872 : List CellEndpoint := [
  ⟨3859583,4120556⟩,
  ⟨3859520,4120497⟩,
  ⟨3859458,4120438⟩,
  ⟨3859395,4120379⟩,
  ⟨3859333,4120320⟩,
  ⟨3859270,4120262⟩,
  ⟨3859207,4120203⟩,
  ⟨3859145,4120144⟩,
  ⟨3859082,4120086⟩,
  ⟨3859020,4120027⟩,
  ⟨3858957,4119968⟩,
  ⟨3858894,4119909⟩,
  ⟨3858832,4119851⟩,
  ⟨3858769,4119792⟩,
  ⟨3858707,4119733⟩,
  ⟨3858644,4119675⟩,
  ⟨3858582,4119616⟩,
  ⟨3858519,4119557⟩,
  ⟨3858457,4119499⟩,
  ⟨3858394,4119440⟩,
  ⟨3858332,4119381⟩,
  ⟨3858269,4119323⟩,
  ⟨3858207,4119264⟩,
  ⟨3858144,4119206⟩,
  ⟨3858082,4119147⟩,
  ⟨3858019,4119088⟩,
  ⟨3857957,4119030⟩,
  ⟨3857894,4118971⟩,
  ⟨3857832,4118913⟩,
  ⟨3857769,4118854⟩,
  ⟨3857707,4118795⟩,
  ⟨3857644,4118737⟩
]

theorem screenB536700Block07840_07872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07840 screenB536700Boundary07872 screenB536700Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7840 screenB536700Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07872_07904 : List CellEndpoint := [
  ⟨3857582,4118678⟩,
  ⟨3857519,4118620⟩,
  ⟨3857457,4118561⟩,
  ⟨3857395,4118503⟩,
  ⟨3857332,4118444⟩,
  ⟨3857270,4118386⟩,
  ⟨3857207,4118327⟩,
  ⟨3857145,4118269⟩,
  ⟨3857083,4118210⟩,
  ⟨3857020,4118152⟩,
  ⟨3856958,4118093⟩,
  ⟨3856896,4118035⟩,
  ⟨3856833,4117976⟩,
  ⟨3856771,4117918⟩,
  ⟨3856708,4117859⟩,
  ⟨3856646,4117801⟩,
  ⟨3856584,4117742⟩,
  ⟨3856521,4117684⟩,
  ⟨3856459,4117625⟩,
  ⟨3856397,4117567⟩,
  ⟨3856335,4117509⟩,
  ⟨3856272,4117450⟩,
  ⟨3856210,4117392⟩,
  ⟨3856148,4117333⟩,
  ⟨3856085,4117275⟩,
  ⟨3856023,4117217⟩,
  ⟨3855961,4117158⟩,
  ⟨3855899,4117100⟩,
  ⟨3855836,4117041⟩,
  ⟨3855774,4116983⟩,
  ⟨3855712,4116925⟩,
  ⟨3855650,4116866⟩
]

theorem screenB536700Block07872_07904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07872 screenB536700Boundary07904 screenB536700Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7872 screenB536700Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07904_07936 : List CellEndpoint := [
  ⟨3855587,4116808⟩,
  ⟨3855525,4116750⟩,
  ⟨3855463,4116691⟩,
  ⟨3855401,4116633⟩,
  ⟨3855339,4116575⟩,
  ⟨3855276,4116516⟩,
  ⟨3855214,4116458⟩,
  ⟨3855152,4116400⟩,
  ⟨3855090,4116341⟩,
  ⟨3855028,4116283⟩,
  ⟨3854966,4116225⟩,
  ⟨3854904,4116167⟩,
  ⟨3854841,4116108⟩,
  ⟨3854779,4116050⟩,
  ⟨3854717,4115992⟩,
  ⟨3854655,4115934⟩,
  ⟨3854593,4115875⟩,
  ⟨3854531,4115817⟩,
  ⟨3854469,4115759⟩,
  ⟨3854407,4115701⟩,
  ⟨3854345,4115642⟩,
  ⟨3854282,4115584⟩,
  ⟨3854220,4115526⟩,
  ⟨3854158,4115468⟩,
  ⟨3854096,4115410⟩,
  ⟨3854034,4115351⟩,
  ⟨3853972,4115293⟩,
  ⟨3853910,4115235⟩,
  ⟨3853848,4115177⟩,
  ⟨3853786,4115119⟩,
  ⟨3853724,4115061⟩,
  ⟨3853662,4115002⟩
]

theorem screenB536700Block07904_07936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07904 screenB536700Boundary07936 screenB536700Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7904 screenB536700Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07936_07968 : List CellEndpoint := [
  ⟨3853600,4114944⟩,
  ⟨3853538,4114886⟩,
  ⟨3853476,4114828⟩,
  ⟨3853414,4114770⟩,
  ⟨3853352,4114712⟩,
  ⟨3853290,4114654⟩,
  ⟨3853228,4114596⟩,
  ⟨3853166,4114538⟩,
  ⟨3853104,4114480⟩,
  ⟨3853042,4114421⟩,
  ⟨3852981,4114363⟩,
  ⟨3852919,4114305⟩,
  ⟨3852857,4114247⟩,
  ⟨3852795,4114189⟩,
  ⟨3852733,4114131⟩,
  ⟨3852671,4114073⟩,
  ⟨3852609,4114015⟩,
  ⟨3852547,4113957⟩,
  ⟨3852485,4113899⟩,
  ⟨3852423,4113841⟩,
  ⟨3852362,4113783⟩,
  ⟨3852300,4113725⟩,
  ⟨3852238,4113667⟩,
  ⟨3852176,4113609⟩,
  ⟨3852114,4113551⟩,
  ⟨3852052,4113493⟩,
  ⟨3851990,4113435⟩,
  ⟨3851929,4113377⟩,
  ⟨3851867,4113319⟩,
  ⟨3851805,4113261⟩,
  ⟨3851743,4113203⟩,
  ⟨3851681,4113145⟩
]

theorem screenB536700Block07936_07968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07936 screenB536700Boundary07968 screenB536700Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7936 screenB536700Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07968_08000 : List CellEndpoint := [
  ⟨3851620,4113088⟩,
  ⟨3851558,4113030⟩,
  ⟨3851496,4112972⟩,
  ⟨3851434,4112914⟩,
  ⟨3851373,4112856⟩,
  ⟨3851311,4112798⟩,
  ⟨3851249,4112740⟩,
  ⟨3851187,4112682⟩,
  ⟨3851126,4112624⟩,
  ⟨3851064,4112566⟩,
  ⟨3851002,4112509⟩,
  ⟨3850940,4112451⟩,
  ⟨3850879,4112393⟩,
  ⟨3850817,4112335⟩,
  ⟨3850755,4112277⟩,
  ⟨3850693,4112219⟩,
  ⟨3850632,4112162⟩,
  ⟨3850570,4112104⟩,
  ⟨3850508,4112046⟩,
  ⟨3850447,4111988⟩,
  ⟨3850385,4111930⟩,
  ⟨3850323,4111873⟩,
  ⟨3850262,4111815⟩,
  ⟨3850200,4111757⟩,
  ⟨3850139,4111699⟩,
  ⟨3850077,4111642⟩,
  ⟨3850015,4111584⟩,
  ⟨3849954,4111526⟩,
  ⟨3849892,4111468⟩,
  ⟨3849830,4111411⟩,
  ⟨3849769,4111353⟩,
  ⟨3849707,4111295⟩
]

theorem screenB536700Block07968_08000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07968 screenB536700Boundary08000 screenB536700Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7968 screenB536700Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08000_08032 : List CellEndpoint := [
  ⟨3849646,4111237⟩,
  ⟨3849584,4111180⟩,
  ⟨3849523,4111122⟩,
  ⟨3849461,4111064⟩,
  ⟨3849399,4111007⟩,
  ⟨3849338,4110949⟩,
  ⟨3849276,4110891⟩,
  ⟨3849215,4110834⟩,
  ⟨3849153,4110776⟩,
  ⟨3849092,4110718⟩,
  ⟨3849030,4110661⟩,
  ⟨3848969,4110603⟩,
  ⟨3848907,4110545⟩,
  ⟨3848846,4110488⟩,
  ⟨3848784,4110430⟩,
  ⟨3848723,4110372⟩,
  ⟨3848661,4110315⟩,
  ⟨3848600,4110257⟩,
  ⟨3848538,4110200⟩,
  ⟨3848477,4110142⟩,
  ⟨3848415,4110084⟩,
  ⟨3848354,4110027⟩,
  ⟨3848293,4109969⟩,
  ⟨3848231,4109912⟩,
  ⟨3848170,4109854⟩,
  ⟨3848108,4109797⟩,
  ⟨3848047,4109739⟩,
  ⟨3847985,4109681⟩,
  ⟨3847924,4109624⟩,
  ⟨3847863,4109566⟩,
  ⟨3847801,4109509⟩,
  ⟨3847740,4109451⟩
]

theorem screenB536700Block08000_08032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08000 screenB536700Boundary08032 screenB536700Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8000 screenB536700Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08032_08064 : List CellEndpoint := [
  ⟨3847679,4109394⟩,
  ⟨3847617,4109336⟩,
  ⟨3847556,4109279⟩,
  ⟨3847495,4109221⟩,
  ⟨3847433,4109164⟩,
  ⟨3847372,4109106⟩,
  ⟨3847311,4109049⟩,
  ⟨3847249,4108991⟩,
  ⟨3847188,4108934⟩,
  ⟨3847127,4108877⟩,
  ⟨3847065,4108819⟩,
  ⟨3847004,4108762⟩,
  ⟨3846943,4108704⟩,
  ⟨3846881,4108647⟩,
  ⟨3846820,4108589⟩,
  ⟨3846759,4108532⟩,
  ⟨3846698,4108475⟩,
  ⟨3846636,4108417⟩,
  ⟨3846575,4108360⟩,
  ⟨3846514,4108302⟩,
  ⟨3846453,4108245⟩,
  ⟨3846391,4108188⟩,
  ⟨3846330,4108130⟩,
  ⟨3846269,4108073⟩,
  ⟨3846208,4108016⟩,
  ⟨3846147,4107958⟩,
  ⟨3846085,4107901⟩,
  ⟨3846024,4107844⟩,
  ⟨3845963,4107786⟩,
  ⟨3845902,4107729⟩,
  ⟨3845841,4107672⟩,
  ⟨3845779,4107614⟩
]

theorem screenB536700Block08032_08064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08032 screenB536700Boundary08064 screenB536700Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8032 screenB536700Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08064_08096 : List CellEndpoint := [
  ⟨3845718,4107557⟩,
  ⟨3845657,4107500⟩,
  ⟨3845596,4107442⟩,
  ⟨3845535,4107385⟩,
  ⟨3845474,4107328⟩,
  ⟨3845413,4107271⟩,
  ⟨3845352,4107213⟩,
  ⟨3845290,4107156⟩,
  ⟨3845229,4107099⟩,
  ⟨3845168,4107041⟩,
  ⟨3845107,4106984⟩,
  ⟨3845046,4106927⟩,
  ⟨3844985,4106870⟩,
  ⟨3844924,4106813⟩,
  ⟨3844863,4106755⟩,
  ⟨3844802,4106698⟩,
  ⟨3844741,4106641⟩,
  ⟨3844680,4106584⟩,
  ⟨3844619,4106527⟩,
  ⟨3844557,4106469⟩,
  ⟨3844496,4106412⟩,
  ⟨3844435,4106355⟩,
  ⟨3844374,4106298⟩,
  ⟨3844313,4106241⟩,
  ⟨3844252,4106184⟩,
  ⟨3844191,4106126⟩,
  ⟨3844130,4106069⟩,
  ⟨3844069,4106012⟩,
  ⟨3844008,4105955⟩,
  ⟨3843947,4105898⟩,
  ⟨3843886,4105841⟩,
  ⟨3843825,4105784⟩
]

theorem screenB536700Block08064_08096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08064 screenB536700Boundary08096 screenB536700Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8064 screenB536700Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08096_08128 : List CellEndpoint := [
  ⟨3843764,4105727⟩,
  ⟨3843703,4105669⟩,
  ⟨3843643,4105612⟩,
  ⟨3843582,4105555⟩,
  ⟨3843521,4105498⟩,
  ⟨3843460,4105441⟩,
  ⟨3843399,4105384⟩,
  ⟨3843338,4105327⟩,
  ⟨3843277,4105270⟩,
  ⟨3843216,4105213⟩,
  ⟨3843155,4105156⟩,
  ⟨3843094,4105099⟩,
  ⟨3843033,4105042⟩,
  ⟨3842973,4104985⟩,
  ⟨3842912,4104928⟩,
  ⟨3842851,4104871⟩,
  ⟨3842790,4104814⟩,
  ⟨3842729,4104757⟩,
  ⟨3842668,4104700⟩,
  ⟨3842607,4104643⟩,
  ⟨3842547,4104586⟩,
  ⟨3842486,4104529⟩,
  ⟨3842425,4104472⟩,
  ⟨3842364,4104415⟩,
  ⟨3842303,4104358⟩,
  ⟨3842242,4104301⟩,
  ⟨3842182,4104244⟩,
  ⟨3842121,4104187⟩,
  ⟨3842060,4104130⟩,
  ⟨3841999,4104073⟩,
  ⟨3841939,4104016⟩,
  ⟨3841878,4103960⟩
]

theorem screenB536700Block08096_08128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08096 screenB536700Boundary08128 screenB536700Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8096 screenB536700Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08128_08160 : List CellEndpoint := [
  ⟨3841817,4103903⟩,
  ⟨3841756,4103846⟩,
  ⟨3841696,4103789⟩,
  ⟨3841635,4103732⟩,
  ⟨3841574,4103675⟩,
  ⟨3841513,4103618⟩,
  ⟨3841453,4103561⟩,
  ⟨3841392,4103505⟩,
  ⟨3841331,4103448⟩,
  ⟨3841271,4103391⟩,
  ⟨3841210,4103334⟩,
  ⟨3841149,4103277⟩,
  ⟨3841089,4103220⟩,
  ⟨3841028,4103164⟩,
  ⟨3840967,4103107⟩,
  ⟨3840907,4103050⟩,
  ⟨3840846,4102993⟩,
  ⟨3840785,4102936⟩,
  ⟨3840725,4102880⟩,
  ⟨3840664,4102823⟩,
  ⟨3840603,4102766⟩,
  ⟨3840543,4102709⟩,
  ⟨3840482,4102652⟩,
  ⟨3840422,4102596⟩,
  ⟨3840361,4102539⟩,
  ⟨3840300,4102482⟩,
  ⟨3840240,4102425⟩,
  ⟨3840179,4102369⟩,
  ⟨3840119,4102312⟩,
  ⟨3840058,4102255⟩,
  ⟨3839998,4102199⟩,
  ⟨3839937,4102142⟩
]

theorem screenB536700Block08128_08160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08128 screenB536700Boundary08160 screenB536700Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8128 screenB536700Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows08160_08192 : List CellEndpoint := [
  ⟨3839876,4102085⟩,
  ⟨3839816,4102028⟩,
  ⟨3839755,4101972⟩,
  ⟨3839695,4101915⟩,
  ⟨3839634,4101858⟩,
  ⟨3839574,4101802⟩,
  ⟨3839513,4101745⟩,
  ⟨3839453,4101688⟩,
  ⟨3839392,4101632⟩,
  ⟨3839332,4101575⟩,
  ⟨3839271,4101518⟩,
  ⟨3839211,4101462⟩,
  ⟨3839150,4101405⟩,
  ⟨3839090,4101349⟩,
  ⟨3839030,4101292⟩,
  ⟨3838969,4101235⟩,
  ⟨3838909,4101179⟩,
  ⟨3838848,4101122⟩,
  ⟨3838788,4101066⟩,
  ⟨3838727,4101009⟩,
  ⟨3838667,4100952⟩,
  ⟨3838607,4100896⟩,
  ⟨3838546,4100839⟩,
  ⟨3838486,4100783⟩,
  ⟨3838425,4100726⟩,
  ⟨3838365,4100670⟩,
  ⟨3838305,4100613⟩,
  ⟨3838244,4100557⟩,
  ⟨3838184,4100500⟩,
  ⟨3838123,4100444⟩,
  ⟨3838063,4100387⟩,
  ⟨3838003,4100331⟩
]

theorem screenB536700Block08160_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08160 screenB536700Boundary08192 screenB536700Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 8160 screenB536700Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07168_07232 : List CellEndpoint := screenB536700Rows07168_07200++screenB536700Rows07200_07232
theorem screenB536700Block07168_07232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary07232 screenB536700Rows07168_07232 :=
  screenB536700Block07168_07200.append screenB536700Block07200_07232

def screenB536700Rows07232_07296 : List CellEndpoint := screenB536700Rows07232_07264++screenB536700Rows07264_07296
theorem screenB536700Block07232_07296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07232 screenB536700Boundary07296 screenB536700Rows07232_07296 :=
  screenB536700Block07232_07264.append screenB536700Block07264_07296

def screenB536700Rows07168_07296 : List CellEndpoint := screenB536700Rows07168_07232++screenB536700Rows07232_07296
theorem screenB536700Block07168_07296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary07296 screenB536700Rows07168_07296 :=
  screenB536700Block07168_07232.append screenB536700Block07232_07296

def screenB536700Rows07296_07360 : List CellEndpoint := screenB536700Rows07296_07328++screenB536700Rows07328_07360
theorem screenB536700Block07296_07360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07296 screenB536700Boundary07360 screenB536700Rows07296_07360 :=
  screenB536700Block07296_07328.append screenB536700Block07328_07360

def screenB536700Rows07360_07424 : List CellEndpoint := screenB536700Rows07360_07392++screenB536700Rows07392_07424
theorem screenB536700Block07360_07424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07360 screenB536700Boundary07424 screenB536700Rows07360_07424 :=
  screenB536700Block07360_07392.append screenB536700Block07392_07424

def screenB536700Rows07296_07424 : List CellEndpoint := screenB536700Rows07296_07360++screenB536700Rows07360_07424
theorem screenB536700Block07296_07424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07296 screenB536700Boundary07424 screenB536700Rows07296_07424 :=
  screenB536700Block07296_07360.append screenB536700Block07360_07424

def screenB536700Rows07168_07424 : List CellEndpoint := screenB536700Rows07168_07296++screenB536700Rows07296_07424
theorem screenB536700Block07168_07424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary07424 screenB536700Rows07168_07424 :=
  screenB536700Block07168_07296.append screenB536700Block07296_07424

def screenB536700Rows07424_07488 : List CellEndpoint := screenB536700Rows07424_07456++screenB536700Rows07456_07488
theorem screenB536700Block07424_07488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07424 screenB536700Boundary07488 screenB536700Rows07424_07488 :=
  screenB536700Block07424_07456.append screenB536700Block07456_07488

def screenB536700Rows07488_07552 : List CellEndpoint := screenB536700Rows07488_07520++screenB536700Rows07520_07552
theorem screenB536700Block07488_07552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07488 screenB536700Boundary07552 screenB536700Rows07488_07552 :=
  screenB536700Block07488_07520.append screenB536700Block07520_07552

def screenB536700Rows07424_07552 : List CellEndpoint := screenB536700Rows07424_07488++screenB536700Rows07488_07552
theorem screenB536700Block07424_07552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07424 screenB536700Boundary07552 screenB536700Rows07424_07552 :=
  screenB536700Block07424_07488.append screenB536700Block07488_07552

def screenB536700Rows07552_07616 : List CellEndpoint := screenB536700Rows07552_07584++screenB536700Rows07584_07616
theorem screenB536700Block07552_07616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07552 screenB536700Boundary07616 screenB536700Rows07552_07616 :=
  screenB536700Block07552_07584.append screenB536700Block07584_07616

def screenB536700Rows07616_07680 : List CellEndpoint := screenB536700Rows07616_07648++screenB536700Rows07648_07680
theorem screenB536700Block07616_07680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07616 screenB536700Boundary07680 screenB536700Rows07616_07680 :=
  screenB536700Block07616_07648.append screenB536700Block07648_07680

def screenB536700Rows07552_07680 : List CellEndpoint := screenB536700Rows07552_07616++screenB536700Rows07616_07680
theorem screenB536700Block07552_07680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07552 screenB536700Boundary07680 screenB536700Rows07552_07680 :=
  screenB536700Block07552_07616.append screenB536700Block07616_07680

def screenB536700Rows07424_07680 : List CellEndpoint := screenB536700Rows07424_07552++screenB536700Rows07552_07680
theorem screenB536700Block07424_07680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07424 screenB536700Boundary07680 screenB536700Rows07424_07680 :=
  screenB536700Block07424_07552.append screenB536700Block07552_07680

def screenB536700Rows07168_07680 : List CellEndpoint := screenB536700Rows07168_07424++screenB536700Rows07424_07680
theorem screenB536700Block07168_07680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary07680 screenB536700Rows07168_07680 :=
  screenB536700Block07168_07424.append screenB536700Block07424_07680

def screenB536700Rows07680_07744 : List CellEndpoint := screenB536700Rows07680_07712++screenB536700Rows07712_07744
theorem screenB536700Block07680_07744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07680 screenB536700Boundary07744 screenB536700Rows07680_07744 :=
  screenB536700Block07680_07712.append screenB536700Block07712_07744

def screenB536700Rows07744_07808 : List CellEndpoint := screenB536700Rows07744_07776++screenB536700Rows07776_07808
theorem screenB536700Block07744_07808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07744 screenB536700Boundary07808 screenB536700Rows07744_07808 :=
  screenB536700Block07744_07776.append screenB536700Block07776_07808

def screenB536700Rows07680_07808 : List CellEndpoint := screenB536700Rows07680_07744++screenB536700Rows07744_07808
theorem screenB536700Block07680_07808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07680 screenB536700Boundary07808 screenB536700Rows07680_07808 :=
  screenB536700Block07680_07744.append screenB536700Block07744_07808

def screenB536700Rows07808_07872 : List CellEndpoint := screenB536700Rows07808_07840++screenB536700Rows07840_07872
theorem screenB536700Block07808_07872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07808 screenB536700Boundary07872 screenB536700Rows07808_07872 :=
  screenB536700Block07808_07840.append screenB536700Block07840_07872

def screenB536700Rows07872_07936 : List CellEndpoint := screenB536700Rows07872_07904++screenB536700Rows07904_07936
theorem screenB536700Block07872_07936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07872 screenB536700Boundary07936 screenB536700Rows07872_07936 :=
  screenB536700Block07872_07904.append screenB536700Block07904_07936

def screenB536700Rows07808_07936 : List CellEndpoint := screenB536700Rows07808_07872++screenB536700Rows07872_07936
theorem screenB536700Block07808_07936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07808 screenB536700Boundary07936 screenB536700Rows07808_07936 :=
  screenB536700Block07808_07872.append screenB536700Block07872_07936

def screenB536700Rows07680_07936 : List CellEndpoint := screenB536700Rows07680_07808++screenB536700Rows07808_07936
theorem screenB536700Block07680_07936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07680 screenB536700Boundary07936 screenB536700Rows07680_07936 :=
  screenB536700Block07680_07808.append screenB536700Block07808_07936

def screenB536700Rows07936_08000 : List CellEndpoint := screenB536700Rows07936_07968++screenB536700Rows07968_08000
theorem screenB536700Block07936_08000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07936 screenB536700Boundary08000 screenB536700Rows07936_08000 :=
  screenB536700Block07936_07968.append screenB536700Block07968_08000

def screenB536700Rows08000_08064 : List CellEndpoint := screenB536700Rows08000_08032++screenB536700Rows08032_08064
theorem screenB536700Block08000_08064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08000 screenB536700Boundary08064 screenB536700Rows08000_08064 :=
  screenB536700Block08000_08032.append screenB536700Block08032_08064

def screenB536700Rows07936_08064 : List CellEndpoint := screenB536700Rows07936_08000++screenB536700Rows08000_08064
theorem screenB536700Block07936_08064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07936 screenB536700Boundary08064 screenB536700Rows07936_08064 :=
  screenB536700Block07936_08000.append screenB536700Block08000_08064

def screenB536700Rows08064_08128 : List CellEndpoint := screenB536700Rows08064_08096++screenB536700Rows08096_08128
theorem screenB536700Block08064_08128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08064 screenB536700Boundary08128 screenB536700Rows08064_08128 :=
  screenB536700Block08064_08096.append screenB536700Block08096_08128

def screenB536700Rows08128_08192 : List CellEndpoint := screenB536700Rows08128_08160++screenB536700Rows08160_08192
theorem screenB536700Block08128_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08128 screenB536700Boundary08192 screenB536700Rows08128_08192 :=
  screenB536700Block08128_08160.append screenB536700Block08160_08192

def screenB536700Rows08064_08192 : List CellEndpoint := screenB536700Rows08064_08128++screenB536700Rows08128_08192
theorem screenB536700Block08064_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08064 screenB536700Boundary08192 screenB536700Rows08064_08192 :=
  screenB536700Block08064_08128.append screenB536700Block08128_08192

def screenB536700Rows07936_08192 : List CellEndpoint := screenB536700Rows07936_08064++screenB536700Rows08064_08192
theorem screenB536700Block07936_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07936 screenB536700Boundary08192 screenB536700Rows07936_08192 :=
  screenB536700Block07936_08064.append screenB536700Block08064_08192

def screenB536700Rows07680_08192 : List CellEndpoint := screenB536700Rows07680_07936++screenB536700Rows07936_08192
theorem screenB536700Block07680_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07680 screenB536700Boundary08192 screenB536700Rows07680_08192 :=
  screenB536700Block07680_07936.append screenB536700Block07936_08192

def screenB536700Rows07168_08192 : List CellEndpoint := screenB536700Rows07168_07680++screenB536700Rows07680_08192
theorem screenB536700Block07168_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07168 screenB536700Boundary08192 screenB536700Rows07168_08192 :=
  screenB536700Block07168_07680.append screenB536700Block07680_08192

end V8.RealModel.ScreenGrid
