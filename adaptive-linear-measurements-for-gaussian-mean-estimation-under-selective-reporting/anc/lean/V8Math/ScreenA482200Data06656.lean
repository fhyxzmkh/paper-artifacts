import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows06656_06688 : List CellEndpoint := [
  ⟨3910649,4168472⟩,
  ⟨3910576,4168404⟩,
  ⟨3910503,4168335⟩,
  ⟨3910431,4168267⟩,
  ⟨3910358,4168198⟩,
  ⟨3910285,4168130⟩,
  ⟨3910213,4168061⟩,
  ⟨3910140,4167993⟩,
  ⟨3910068,4167925⟩,
  ⟨3909995,4167856⟩,
  ⟨3909923,4167788⟩,
  ⟨3909850,4167719⟩,
  ⟨3909778,4167651⟩,
  ⟨3909705,4167583⟩,
  ⟨3909632,4167514⟩,
  ⟨3909560,4167446⟩,
  ⟨3909487,4167377⟩,
  ⟨3909415,4167309⟩,
  ⟨3909343,4167241⟩,
  ⟨3909270,4167172⟩,
  ⟨3909198,4167104⟩,
  ⟨3909125,4167036⟩,
  ⟨3909053,4166967⟩,
  ⟨3908980,4166899⟩,
  ⟨3908908,4166831⟩,
  ⟨3908835,4166763⟩,
  ⟨3908763,4166694⟩,
  ⟨3908691,4166626⟩,
  ⟨3908618,4166558⟩,
  ⟨3908546,4166490⟩,
  ⟨3908474,4166421⟩,
  ⟨3908401,4166353⟩
]

theorem screenA482200Block06656_06688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06656 screenA482200Boundary06688 screenA482200Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6656 screenA482200Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06688_06720 : List CellEndpoint := [
  ⟨3908329,4166285⟩,
  ⟨3908256,4166217⟩,
  ⟨3908184,4166149⟩,
  ⟨3908112,4166080⟩,
  ⟨3908039,4166012⟩,
  ⟨3907967,4165944⟩,
  ⟨3907895,4165876⟩,
  ⟨3907823,4165808⟩,
  ⟨3907750,4165740⟩,
  ⟨3907678,4165671⟩,
  ⟨3907606,4165603⟩,
  ⟨3907534,4165535⟩,
  ⟨3907461,4165467⟩,
  ⟨3907389,4165399⟩,
  ⟨3907317,4165331⟩,
  ⟨3907245,4165263⟩,
  ⟨3907172,4165195⟩,
  ⟨3907100,4165127⟩,
  ⟨3907028,4165059⟩,
  ⟨3906956,4164991⟩,
  ⟨3906884,4164923⟩,
  ⟨3906812,4164855⟩,
  ⟨3906740,4164787⟩,
  ⟨3906667,4164719⟩,
  ⟨3906595,4164651⟩,
  ⟨3906523,4164583⟩,
  ⟨3906451,4164515⟩,
  ⟨3906379,4164447⟩,
  ⟨3906307,4164379⟩,
  ⟨3906235,4164311⟩,
  ⟨3906163,4164243⟩,
  ⟨3906091,4164175⟩
]

theorem screenA482200Block06688_06720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06688 screenA482200Boundary06720 screenA482200Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6688 screenA482200Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06720_06752 : List CellEndpoint := [
  ⟨3906019,4164107⟩,
  ⟨3905947,4164039⟩,
  ⟨3905875,4163971⟩,
  ⟨3905803,4163903⟩,
  ⟨3905731,4163835⟩,
  ⟨3905659,4163768⟩,
  ⟨3905587,4163700⟩,
  ⟨3905515,4163632⟩,
  ⟨3905443,4163564⟩,
  ⟨3905371,4163496⟩,
  ⟨3905299,4163428⟩,
  ⟨3905227,4163361⟩,
  ⟨3905155,4163293⟩,
  ⟨3905083,4163225⟩,
  ⟨3905011,4163157⟩,
  ⟨3904939,4163089⟩,
  ⟨3904867,4163022⟩,
  ⟨3904795,4162954⟩,
  ⟨3904723,4162886⟩,
  ⟨3904652,4162818⟩,
  ⟨3904580,4162751⟩,
  ⟨3904508,4162683⟩,
  ⟨3904436,4162615⟩,
  ⟨3904364,4162547⟩,
  ⟨3904292,4162480⟩,
  ⟨3904221,4162412⟩,
  ⟨3904149,4162344⟩,
  ⟨3904077,4162277⟩,
  ⟨3904005,4162209⟩,
  ⟨3903933,4162141⟩,
  ⟨3903862,4162074⟩,
  ⟨3903790,4162006⟩
]

theorem screenA482200Block06720_06752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06720 screenA482200Boundary06752 screenA482200Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6720 screenA482200Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06752_06784 : List CellEndpoint := [
  ⟨3903718,4161938⟩,
  ⟨3903646,4161871⟩,
  ⟨3903575,4161803⟩,
  ⟨3903503,4161736⟩,
  ⟨3903431,4161668⟩,
  ⟨3903360,4161600⟩,
  ⟨3903288,4161533⟩,
  ⟨3903216,4161465⟩,
  ⟨3903145,4161398⟩,
  ⟨3903073,4161330⟩,
  ⟨3903001,4161263⟩,
  ⟨3902930,4161195⟩,
  ⟨3902858,4161128⟩,
  ⟨3902786,4161060⟩,
  ⟨3902715,4160993⟩,
  ⟨3902643,4160925⟩,
  ⟨3902572,4160858⟩,
  ⟨3902500,4160790⟩,
  ⟨3902428,4160723⟩,
  ⟨3902357,4160655⟩,
  ⟨3902285,4160588⟩,
  ⟨3902214,4160520⟩,
  ⟨3902142,4160453⟩,
  ⟨3902071,4160385⟩,
  ⟨3901999,4160318⟩,
  ⟨3901928,4160251⟩,
  ⟨3901856,4160183⟩,
  ⟨3901785,4160116⟩,
  ⟨3901713,4160048⟩,
  ⟨3901642,4159981⟩,
  ⟨3901570,4159914⟩,
  ⟨3901499,4159846⟩
]

theorem screenA482200Block06752_06784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06752 screenA482200Boundary06784 screenA482200Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6752 screenA482200Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06784_06816 : List CellEndpoint := [
  ⟨3901427,4159779⟩,
  ⟨3901356,4159712⟩,
  ⟨3901285,4159644⟩,
  ⟨3901213,4159577⟩,
  ⟨3901142,4159510⟩,
  ⟨3901070,4159442⟩,
  ⟨3900999,4159375⟩,
  ⟨3900928,4159308⟩,
  ⟨3900856,4159241⟩,
  ⟨3900785,4159173⟩,
  ⟨3900713,4159106⟩,
  ⟨3900642,4159039⟩,
  ⟨3900571,4158972⟩,
  ⟨3900499,4158904⟩,
  ⟨3900428,4158837⟩,
  ⟨3900357,4158770⟩,
  ⟨3900285,4158703⟩,
  ⟨3900214,4158636⟩,
  ⟨3900143,4158568⟩,
  ⟨3900072,4158501⟩,
  ⟨3900000,4158434⟩,
  ⟨3899929,4158367⟩,
  ⟨3899858,4158300⟩,
  ⟨3899787,4158233⟩,
  ⟨3899715,4158166⟩,
  ⟨3899644,4158098⟩,
  ⟨3899573,4158031⟩,
  ⟨3899502,4157964⟩,
  ⟨3899431,4157897⟩,
  ⟨3899359,4157830⟩,
  ⟨3899288,4157763⟩,
  ⟨3899217,4157696⟩
]

theorem screenA482200Block06784_06816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06784 screenA482200Boundary06816 screenA482200Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6784 screenA482200Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06816_06848 : List CellEndpoint := [
  ⟨3899146,4157629⟩,
  ⟨3899075,4157562⟩,
  ⟨3899004,4157495⟩,
  ⟨3898932,4157428⟩,
  ⟨3898861,4157361⟩,
  ⟨3898790,4157294⟩,
  ⟨3898719,4157227⟩,
  ⟨3898648,4157160⟩,
  ⟨3898577,4157093⟩,
  ⟨3898506,4157026⟩,
  ⟨3898435,4156959⟩,
  ⟨3898364,4156892⟩,
  ⟨3898293,4156825⟩,
  ⟨3898222,4156758⟩,
  ⟨3898151,4156691⟩,
  ⟨3898080,4156624⟩,
  ⟨3898009,4156557⟩,
  ⟨3897938,4156490⟩,
  ⟨3897867,4156423⟩,
  ⟨3897796,4156356⟩,
  ⟨3897725,4156290⟩,
  ⟨3897654,4156223⟩,
  ⟨3897583,4156156⟩,
  ⟨3897512,4156089⟩,
  ⟨3897441,4156022⟩,
  ⟨3897370,4155955⟩,
  ⟨3897299,4155888⟩,
  ⟨3897228,4155822⟩,
  ⟨3897157,4155755⟩,
  ⟨3897086,4155688⟩,
  ⟨3897016,4155621⟩,
  ⟨3896945,4155554⟩
]

theorem screenA482200Block06816_06848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06816 screenA482200Boundary06848 screenA482200Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6816 screenA482200Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06848_06880 : List CellEndpoint := [
  ⟨3896874,4155488⟩,
  ⟨3896803,4155421⟩,
  ⟨3896732,4155354⟩,
  ⟨3896661,4155287⟩,
  ⟨3896590,4155221⟩,
  ⟨3896520,4155154⟩,
  ⟨3896449,4155087⟩,
  ⟨3896378,4155020⟩,
  ⟨3896307,4154954⟩,
  ⟨3896236,4154887⟩,
  ⟨3896166,4154820⟩,
  ⟨3896095,4154754⟩,
  ⟨3896024,4154687⟩,
  ⟨3895953,4154620⟩,
  ⟨3895883,4154554⟩,
  ⟨3895812,4154487⟩,
  ⟨3895741,4154420⟩,
  ⟨3895671,4154354⟩,
  ⟨3895600,4154287⟩,
  ⟨3895529,4154221⟩,
  ⟨3895458,4154154⟩,
  ⟨3895388,4154087⟩,
  ⟨3895317,4154021⟩,
  ⟨3895247,4153954⟩,
  ⟨3895176,4153888⟩,
  ⟨3895105,4153821⟩,
  ⟨3895035,4153755⟩,
  ⟨3894964,4153688⟩,
  ⟨3894893,4153622⟩,
  ⟨3894823,4153555⟩,
  ⟨3894752,4153489⟩,
  ⟨3894682,4153422⟩
]

theorem screenA482200Block06848_06880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06848 screenA482200Boundary06880 screenA482200Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6848 screenA482200Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06880_06912 : List CellEndpoint := [
  ⟨3894611,4153356⟩,
  ⟨3894541,4153289⟩,
  ⟨3894470,4153223⟩,
  ⟨3894399,4153156⟩,
  ⟨3894329,4153090⟩,
  ⟨3894258,4153023⟩,
  ⟨3894188,4152957⟩,
  ⟨3894117,4152890⟩,
  ⟨3894047,4152824⟩,
  ⟨3893976,4152757⟩,
  ⟨3893906,4152691⟩,
  ⟨3893835,4152625⟩,
  ⟨3893765,4152558⟩,
  ⟨3893694,4152492⟩,
  ⟨3893624,4152425⟩,
  ⟨3893554,4152359⟩,
  ⟨3893483,4152293⟩,
  ⟨3893413,4152226⟩,
  ⟨3893342,4152160⟩,
  ⟨3893272,4152094⟩,
  ⟨3893202,4152027⟩,
  ⟨3893131,4151961⟩,
  ⟨3893061,4151895⟩,
  ⟨3892990,4151829⟩,
  ⟨3892920,4151762⟩,
  ⟨3892850,4151696⟩,
  ⟨3892779,4151630⟩,
  ⟨3892709,4151563⟩,
  ⟨3892639,4151497⟩,
  ⟨3892568,4151431⟩,
  ⟨3892498,4151365⟩,
  ⟨3892428,4151298⟩
]

theorem screenA482200Block06880_06912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06880 screenA482200Boundary06912 screenA482200Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6880 screenA482200Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06912_06944 : List CellEndpoint := [
  ⟨3892358,4151232⟩,
  ⟨3892287,4151166⟩,
  ⟨3892217,4151100⟩,
  ⟨3892147,4151034⟩,
  ⟨3892076,4150967⟩,
  ⟨3892006,4150901⟩,
  ⟨3891936,4150835⟩,
  ⟨3891866,4150769⟩,
  ⟨3891796,4150703⟩,
  ⟨3891725,4150637⟩,
  ⟨3891655,4150571⟩,
  ⟨3891585,4150504⟩,
  ⟨3891515,4150438⟩,
  ⟨3891445,4150372⟩,
  ⟨3891374,4150306⟩,
  ⟨3891304,4150240⟩,
  ⟨3891234,4150174⟩,
  ⟨3891164,4150108⟩,
  ⟨3891094,4150042⟩,
  ⟨3891024,4149976⟩,
  ⟨3890954,4149910⟩,
  ⟨3890884,4149844⟩,
  ⟨3890813,4149778⟩,
  ⟨3890743,4149712⟩,
  ⟨3890673,4149646⟩,
  ⟨3890603,4149580⟩,
  ⟨3890533,4149514⟩,
  ⟨3890463,4149448⟩,
  ⟨3890393,4149382⟩,
  ⟨3890323,4149316⟩,
  ⟨3890253,4149250⟩,
  ⟨3890183,4149184⟩
]

theorem screenA482200Block06912_06944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06912 screenA482200Boundary06944 screenA482200Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6912 screenA482200Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06944_06976 : List CellEndpoint := [
  ⟨3890113,4149118⟩,
  ⟨3890043,4149052⟩,
  ⟨3889973,4148986⟩,
  ⟨3889903,4148920⟩,
  ⟨3889833,4148854⟩,
  ⟨3889763,4148788⟩,
  ⟨3889693,4148722⟩,
  ⟨3889623,4148656⟩,
  ⟨3889553,4148591⟩,
  ⟨3889483,4148525⟩,
  ⟨3889413,4148459⟩,
  ⟨3889344,4148393⟩,
  ⟨3889274,4148327⟩,
  ⟨3889204,4148261⟩,
  ⟨3889134,4148196⟩,
  ⟨3889064,4148130⟩,
  ⟨3888994,4148064⟩,
  ⟨3888924,4147998⟩,
  ⟨3888854,4147932⟩,
  ⟨3888785,4147867⟩,
  ⟨3888715,4147801⟩,
  ⟨3888645,4147735⟩,
  ⟨3888575,4147669⟩,
  ⟨3888505,4147603⟩,
  ⟨3888436,4147538⟩,
  ⟨3888366,4147472⟩,
  ⟨3888296,4147406⟩,
  ⟨3888226,4147341⟩,
  ⟨3888157,4147275⟩,
  ⟨3888087,4147209⟩,
  ⟨3888017,4147143⟩,
  ⟨3887947,4147078⟩
]

theorem screenA482200Block06944_06976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06944 screenA482200Boundary06976 screenA482200Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6944 screenA482200Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06976_07008 : List CellEndpoint := [
  ⟨3887878,4147012⟩,
  ⟨3887808,4146946⟩,
  ⟨3887738,4146881⟩,
  ⟨3887668,4146815⟩,
  ⟨3887599,4146750⟩,
  ⟨3887529,4146684⟩,
  ⟨3887459,4146618⟩,
  ⟨3887390,4146553⟩,
  ⟨3887320,4146487⟩,
  ⟨3887250,4146421⟩,
  ⟨3887181,4146356⟩,
  ⟨3887111,4146290⟩,
  ⟨3887042,4146225⟩,
  ⟨3886972,4146159⟩,
  ⟨3886902,4146094⟩,
  ⟨3886833,4146028⟩,
  ⟨3886763,4145963⟩,
  ⟨3886694,4145897⟩,
  ⟨3886624,4145831⟩,
  ⟨3886555,4145766⟩,
  ⟨3886485,4145700⟩,
  ⟨3886416,4145635⟩,
  ⟨3886346,4145570⟩,
  ⟨3886276,4145504⟩,
  ⟨3886207,4145439⟩,
  ⟨3886137,4145373⟩,
  ⟨3886068,4145308⟩,
  ⟨3885998,4145242⟩,
  ⟨3885929,4145177⟩,
  ⟨3885860,4145111⟩,
  ⟨3885790,4145046⟩,
  ⟨3885721,4144981⟩
]

theorem screenA482200Block06976_07008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06976 screenA482200Boundary07008 screenA482200Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6976 screenA482200Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07008_07040 : List CellEndpoint := [
  ⟨3885651,4144915⟩,
  ⟨3885582,4144850⟩,
  ⟨3885512,4144784⟩,
  ⟨3885443,4144719⟩,
  ⟨3885374,4144654⟩,
  ⟨3885304,4144588⟩,
  ⟨3885235,4144523⟩,
  ⟨3885165,4144458⟩,
  ⟨3885096,4144392⟩,
  ⟨3885027,4144327⟩,
  ⟨3884957,4144262⟩,
  ⟨3884888,4144196⟩,
  ⟨3884819,4144131⟩,
  ⟨3884749,4144066⟩,
  ⟨3884680,4144000⟩,
  ⟨3884611,4143935⟩,
  ⟨3884541,4143870⟩,
  ⟨3884472,4143805⟩,
  ⟨3884403,4143739⟩,
  ⟨3884333,4143674⟩,
  ⟨3884264,4143609⟩,
  ⟨3884195,4143544⟩,
  ⟨3884126,4143478⟩,
  ⟨3884056,4143413⟩,
  ⟨3883987,4143348⟩,
  ⟨3883918,4143283⟩,
  ⟨3883849,4143218⟩,
  ⟨3883779,4143152⟩,
  ⟨3883710,4143087⟩,
  ⟨3883641,4143022⟩,
  ⟨3883572,4142957⟩,
  ⟨3883503,4142892⟩
]

theorem screenA482200Block07008_07040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07008 screenA482200Boundary07040 screenA482200Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7008 screenA482200Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07040_07072 : List CellEndpoint := [
  ⟨3883434,4142827⟩,
  ⟨3883364,4142762⟩,
  ⟨3883295,4142696⟩,
  ⟨3883226,4142631⟩,
  ⟨3883157,4142566⟩,
  ⟨3883088,4142501⟩,
  ⟨3883019,4142436⟩,
  ⟨3882950,4142371⟩,
  ⟨3882881,4142306⟩,
  ⟨3882811,4142241⟩,
  ⟨3882742,4142176⟩,
  ⟨3882673,4142111⟩,
  ⟨3882604,4142046⟩,
  ⟨3882535,4141981⟩,
  ⟨3882466,4141916⟩,
  ⟨3882397,4141851⟩,
  ⟨3882328,4141786⟩,
  ⟨3882259,4141721⟩,
  ⟨3882190,4141656⟩,
  ⟨3882121,4141591⟩,
  ⟨3882052,4141526⟩,
  ⟨3881983,4141461⟩,
  ⟨3881914,4141396⟩,
  ⟨3881845,4141331⟩,
  ⟨3881776,4141266⟩,
  ⟨3881707,4141201⟩,
  ⟨3881638,4141136⟩,
  ⟨3881569,4141071⟩,
  ⟨3881500,4141006⟩,
  ⟨3881431,4140941⟩,
  ⟨3881362,4140877⟩,
  ⟨3881294,4140812⟩
]

theorem screenA482200Block07040_07072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07040 screenA482200Boundary07072 screenA482200Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7040 screenA482200Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07072_07104 : List CellEndpoint := [
  ⟨3881225,4140747⟩,
  ⟨3881156,4140682⟩,
  ⟨3881087,4140617⟩,
  ⟨3881018,4140552⟩,
  ⟨3880949,4140487⟩,
  ⟨3880880,4140423⟩,
  ⟨3880812,4140358⟩,
  ⟨3880743,4140293⟩,
  ⟨3880674,4140228⟩,
  ⟨3880605,4140163⟩,
  ⟨3880536,4140099⟩,
  ⟨3880467,4140034⟩,
  ⟨3880399,4139969⟩,
  ⟨3880330,4139904⟩,
  ⟨3880261,4139840⟩,
  ⟨3880192,4139775⟩,
  ⟨3880124,4139710⟩,
  ⟨3880055,4139645⟩,
  ⟨3879986,4139581⟩,
  ⟨3879917,4139516⟩,
  ⟨3879849,4139451⟩,
  ⟨3879780,4139386⟩,
  ⟨3879711,4139322⟩,
  ⟨3879643,4139257⟩,
  ⟨3879574,4139192⟩,
  ⟨3879505,4139128⟩,
  ⟨3879436,4139063⟩,
  ⟨3879368,4138998⟩,
  ⟨3879299,4138934⟩,
  ⟨3879231,4138869⟩,
  ⟨3879162,4138805⟩,
  ⟨3879093,4138740⟩
]

theorem screenA482200Block07072_07104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07072 screenA482200Boundary07104 screenA482200Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7072 screenA482200Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07104_07136 : List CellEndpoint := [
  ⟨3879025,4138675⟩,
  ⟨3878956,4138611⟩,
  ⟨3878887,4138546⟩,
  ⟨3878819,4138482⟩,
  ⟨3878750,4138417⟩,
  ⟨3878682,4138352⟩,
  ⟨3878613,4138288⟩,
  ⟨3878545,4138223⟩,
  ⟨3878476,4138159⟩,
  ⟨3878407,4138094⟩,
  ⟨3878339,4138030⟩,
  ⟨3878270,4137965⟩,
  ⟨3878202,4137901⟩,
  ⟨3878133,4137836⟩,
  ⟨3878065,4137772⟩,
  ⟨3877996,4137707⟩,
  ⟨3877928,4137643⟩,
  ⟨3877859,4137578⟩,
  ⟨3877791,4137514⟩,
  ⟨3877722,4137449⟩,
  ⟨3877654,4137385⟩,
  ⟨3877586,4137321⟩,
  ⟨3877517,4137256⟩,
  ⟨3877449,4137192⟩,
  ⟨3877380,4137127⟩,
  ⟨3877312,4137063⟩,
  ⟨3877243,4136998⟩,
  ⟨3877175,4136934⟩,
  ⟨3877107,4136870⟩,
  ⟨3877038,4136805⟩,
  ⟨3876970,4136741⟩,
  ⟨3876902,4136677⟩
]

theorem screenA482200Block07104_07136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07104 screenA482200Boundary07136 screenA482200Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7104 screenA482200Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07136_07168 : List CellEndpoint := [
  ⟨3876833,4136612⟩,
  ⟨3876765,4136548⟩,
  ⟨3876697,4136484⟩,
  ⟨3876628,4136419⟩,
  ⟨3876560,4136355⟩,
  ⟨3876492,4136291⟩,
  ⟨3876423,4136226⟩,
  ⟨3876355,4136162⟩,
  ⟨3876287,4136098⟩,
  ⟨3876218,4136034⟩,
  ⟨3876150,4135969⟩,
  ⟨3876082,4135905⟩,
  ⟨3876014,4135841⟩,
  ⟨3875945,4135777⟩,
  ⟨3875877,4135712⟩,
  ⟨3875809,4135648⟩,
  ⟨3875741,4135584⟩,
  ⟨3875672,4135520⟩,
  ⟨3875604,4135455⟩,
  ⟨3875536,4135391⟩,
  ⟨3875468,4135327⟩,
  ⟨3875400,4135263⟩,
  ⟨3875332,4135199⟩,
  ⟨3875263,4135135⟩,
  ⟨3875195,4135070⟩,
  ⟨3875127,4135006⟩,
  ⟨3875059,4134942⟩,
  ⟨3874991,4134878⟩,
  ⟨3874923,4134814⟩,
  ⟨3874855,4134750⟩,
  ⟨3874786,4134686⟩,
  ⟨3874718,4134622⟩
]

theorem screenA482200Block07136_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07136 screenA482200Boundary07168 screenA482200Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7136 screenA482200Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06656_06720 : List CellEndpoint := screenA482200Rows06656_06688++screenA482200Rows06688_06720
theorem screenA482200Block06656_06720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06656 screenA482200Boundary06720 screenA482200Rows06656_06720 :=
  screenA482200Block06656_06688.append screenA482200Block06688_06720

def screenA482200Rows06720_06784 : List CellEndpoint := screenA482200Rows06720_06752++screenA482200Rows06752_06784
theorem screenA482200Block06720_06784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06720 screenA482200Boundary06784 screenA482200Rows06720_06784 :=
  screenA482200Block06720_06752.append screenA482200Block06752_06784

def screenA482200Rows06656_06784 : List CellEndpoint := screenA482200Rows06656_06720++screenA482200Rows06720_06784
theorem screenA482200Block06656_06784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06656 screenA482200Boundary06784 screenA482200Rows06656_06784 :=
  screenA482200Block06656_06720.append screenA482200Block06720_06784

def screenA482200Rows06784_06848 : List CellEndpoint := screenA482200Rows06784_06816++screenA482200Rows06816_06848
theorem screenA482200Block06784_06848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06784 screenA482200Boundary06848 screenA482200Rows06784_06848 :=
  screenA482200Block06784_06816.append screenA482200Block06816_06848

def screenA482200Rows06848_06912 : List CellEndpoint := screenA482200Rows06848_06880++screenA482200Rows06880_06912
theorem screenA482200Block06848_06912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06848 screenA482200Boundary06912 screenA482200Rows06848_06912 :=
  screenA482200Block06848_06880.append screenA482200Block06880_06912

def screenA482200Rows06784_06912 : List CellEndpoint := screenA482200Rows06784_06848++screenA482200Rows06848_06912
theorem screenA482200Block06784_06912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06784 screenA482200Boundary06912 screenA482200Rows06784_06912 :=
  screenA482200Block06784_06848.append screenA482200Block06848_06912

def screenA482200Rows06656_06912 : List CellEndpoint := screenA482200Rows06656_06784++screenA482200Rows06784_06912
theorem screenA482200Block06656_06912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06656 screenA482200Boundary06912 screenA482200Rows06656_06912 :=
  screenA482200Block06656_06784.append screenA482200Block06784_06912

def screenA482200Rows06912_06976 : List CellEndpoint := screenA482200Rows06912_06944++screenA482200Rows06944_06976
theorem screenA482200Block06912_06976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06912 screenA482200Boundary06976 screenA482200Rows06912_06976 :=
  screenA482200Block06912_06944.append screenA482200Block06944_06976

def screenA482200Rows06976_07040 : List CellEndpoint := screenA482200Rows06976_07008++screenA482200Rows07008_07040
theorem screenA482200Block06976_07040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06976 screenA482200Boundary07040 screenA482200Rows06976_07040 :=
  screenA482200Block06976_07008.append screenA482200Block07008_07040

def screenA482200Rows06912_07040 : List CellEndpoint := screenA482200Rows06912_06976++screenA482200Rows06976_07040
theorem screenA482200Block06912_07040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06912 screenA482200Boundary07040 screenA482200Rows06912_07040 :=
  screenA482200Block06912_06976.append screenA482200Block06976_07040

def screenA482200Rows07040_07104 : List CellEndpoint := screenA482200Rows07040_07072++screenA482200Rows07072_07104
theorem screenA482200Block07040_07104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07040 screenA482200Boundary07104 screenA482200Rows07040_07104 :=
  screenA482200Block07040_07072.append screenA482200Block07072_07104

def screenA482200Rows07104_07168 : List CellEndpoint := screenA482200Rows07104_07136++screenA482200Rows07136_07168
theorem screenA482200Block07104_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07104 screenA482200Boundary07168 screenA482200Rows07104_07168 :=
  screenA482200Block07104_07136.append screenA482200Block07136_07168

def screenA482200Rows07040_07168 : List CellEndpoint := screenA482200Rows07040_07104++screenA482200Rows07104_07168
theorem screenA482200Block07040_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07040 screenA482200Boundary07168 screenA482200Rows07040_07168 :=
  screenA482200Block07040_07104.append screenA482200Block07104_07168

def screenA482200Rows06912_07168 : List CellEndpoint := screenA482200Rows06912_07040++screenA482200Rows07040_07168
theorem screenA482200Block06912_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06912 screenA482200Boundary07168 screenA482200Rows06912_07168 :=
  screenA482200Block06912_07040.append screenA482200Block07040_07168

def screenA482200Rows06656_07168 : List CellEndpoint := screenA482200Rows06656_06912++screenA482200Rows06912_07168
theorem screenA482200Block06656_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06656 screenA482200Boundary07168 screenA482200Rows06656_07168 :=
  screenA482200Block06656_06912.append screenA482200Block06912_07168

end V8.RealModel.ScreenGrid
