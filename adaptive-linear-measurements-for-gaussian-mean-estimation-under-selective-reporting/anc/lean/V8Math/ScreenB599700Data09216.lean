import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows09216_09248 : List CellEndpoint := [
  ⟨3807243,4071576⟩,
  ⟨3807189,4071525⟩,
  ⟨3807134,4071474⟩,
  ⟨3807080,4071424⟩,
  ⟨3807026,4071373⟩,
  ⟨3806972,4071323⟩,
  ⟨3806918,4071272⟩,
  ⟨3806864,4071222⟩,
  ⟨3806810,4071171⟩,
  ⟨3806755,4071121⟩,
  ⟨3806701,4071070⟩,
  ⟨3806647,4071020⟩,
  ⟨3806593,4070969⟩,
  ⟨3806539,4070919⟩,
  ⟨3806485,4070868⟩,
  ⟨3806431,4070818⟩,
  ⟨3806377,4070768⟩,
  ⟨3806323,4070717⟩,
  ⟨3806269,4070667⟩,
  ⟨3806214,4070616⟩,
  ⟨3806160,4070566⟩,
  ⟨3806106,4070515⟩,
  ⟨3806052,4070465⟩,
  ⟨3805998,4070414⟩,
  ⟨3805944,4070364⟩,
  ⟨3805890,4070314⟩,
  ⟨3805836,4070263⟩,
  ⟨3805782,4070213⟩,
  ⟨3805728,4070162⟩,
  ⟨3805674,4070112⟩,
  ⟨3805620,4070062⟩,
  ⟨3805566,4070011⟩
]

theorem screenB599700Block09216_09248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary09248 screenB599700Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9216 screenB599700Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09248_09280 : List CellEndpoint := [
  ⟨3805512,4069961⟩,
  ⟨3805458,4069910⟩,
  ⟨3805404,4069860⟩,
  ⟨3805350,4069810⟩,
  ⟨3805296,4069759⟩,
  ⟨3805242,4069709⟩,
  ⟨3805188,4069659⟩,
  ⟨3805134,4069608⟩,
  ⟨3805080,4069558⟩,
  ⟨3805026,4069508⟩,
  ⟨3804972,4069457⟩,
  ⟨3804918,4069407⟩,
  ⟨3804864,4069357⟩,
  ⟨3804810,4069306⟩,
  ⟨3804756,4069256⟩,
  ⟨3804702,4069206⟩,
  ⟨3804649,4069155⟩,
  ⟨3804595,4069105⟩,
  ⟨3804541,4069055⟩,
  ⟨3804487,4069004⟩,
  ⟨3804433,4068954⟩,
  ⟨3804379,4068904⟩,
  ⟨3804325,4068854⟩,
  ⟨3804271,4068803⟩,
  ⟨3804217,4068753⟩,
  ⟨3804163,4068703⟩,
  ⟨3804109,4068652⟩,
  ⟨3804056,4068602⟩,
  ⟨3804002,4068552⟩,
  ⟨3803948,4068502⟩,
  ⟨3803894,4068451⟩,
  ⟨3803840,4068401⟩
]

theorem screenB599700Block09248_09280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09248 screenB599700Boundary09280 screenB599700Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9248 screenB599700Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09280_09312 : List CellEndpoint := [
  ⟨3803786,4068351⟩,
  ⟨3803732,4068301⟩,
  ⟨3803679,4068251⟩,
  ⟨3803625,4068200⟩,
  ⟨3803571,4068150⟩,
  ⟨3803517,4068100⟩,
  ⟨3803463,4068050⟩,
  ⟨3803409,4068000⟩,
  ⟨3803356,4067949⟩,
  ⟨3803302,4067899⟩,
  ⟨3803248,4067849⟩,
  ⟨3803194,4067799⟩,
  ⟨3803140,4067749⟩,
  ⟨3803087,4067698⟩,
  ⟨3803033,4067648⟩,
  ⟨3802979,4067598⟩,
  ⟨3802925,4067548⟩,
  ⟨3802872,4067498⟩,
  ⟨3802818,4067448⟩,
  ⟨3802764,4067398⟩,
  ⟨3802710,4067347⟩,
  ⟨3802657,4067297⟩,
  ⟨3802603,4067247⟩,
  ⟨3802549,4067197⟩,
  ⟨3802495,4067147⟩,
  ⟨3802442,4067097⟩,
  ⟨3802388,4067047⟩,
  ⟨3802334,4066997⟩,
  ⟨3802280,4066947⟩,
  ⟨3802227,4066896⟩,
  ⟨3802173,4066846⟩,
  ⟨3802119,4066796⟩
]

theorem screenB599700Block09280_09312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09280 screenB599700Boundary09312 screenB599700Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9280 screenB599700Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09312_09344 : List CellEndpoint := [
  ⟨3802066,4066746⟩,
  ⟨3802012,4066696⟩,
  ⟨3801958,4066646⟩,
  ⟨3801905,4066596⟩,
  ⟨3801851,4066546⟩,
  ⟨3801797,4066496⟩,
  ⟨3801744,4066446⟩,
  ⟨3801690,4066396⟩,
  ⟨3801636,4066346⟩,
  ⟨3801583,4066296⟩,
  ⟨3801529,4066246⟩,
  ⟨3801475,4066196⟩,
  ⟨3801422,4066146⟩,
  ⟨3801368,4066096⟩,
  ⟨3801314,4066046⟩,
  ⟨3801261,4065996⟩,
  ⟨3801207,4065946⟩,
  ⟨3801154,4065896⟩,
  ⟨3801100,4065846⟩,
  ⟨3801046,4065796⟩,
  ⟨3800993,4065746⟩,
  ⟨3800939,4065696⟩,
  ⟨3800886,4065646⟩,
  ⟨3800832,4065596⟩,
  ⟨3800778,4065546⟩,
  ⟨3800725,4065496⟩,
  ⟨3800671,4065446⟩,
  ⟨3800618,4065396⟩,
  ⟨3800564,4065346⟩,
  ⟨3800511,4065296⟩,
  ⟨3800457,4065246⟩,
  ⟨3800403,4065196⟩
]

theorem screenB599700Block09312_09344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09312 screenB599700Boundary09344 screenB599700Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9312 screenB599700Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09344_09376 : List CellEndpoint := [
  ⟨3800350,4065146⟩,
  ⟨3800296,4065096⟩,
  ⟨3800243,4065046⟩,
  ⟨3800189,4064997⟩,
  ⟨3800136,4064947⟩,
  ⟨3800082,4064897⟩,
  ⟨3800029,4064847⟩,
  ⟨3799975,4064797⟩,
  ⟨3799922,4064747⟩,
  ⟨3799868,4064697⟩,
  ⟨3799815,4064647⟩,
  ⟨3799761,4064597⟩,
  ⟨3799708,4064548⟩,
  ⟨3799654,4064498⟩,
  ⟨3799601,4064448⟩,
  ⟨3799547,4064398⟩,
  ⟨3799494,4064348⟩,
  ⟨3799440,4064298⟩,
  ⟨3799387,4064249⟩,
  ⟨3799334,4064199⟩,
  ⟨3799280,4064149⟩,
  ⟨3799227,4064099⟩,
  ⟨3799173,4064049⟩,
  ⟨3799120,4063999⟩,
  ⟨3799066,4063950⟩,
  ⟨3799013,4063900⟩,
  ⟨3798960,4063850⟩,
  ⟨3798906,4063800⟩,
  ⟨3798853,4063750⟩,
  ⟨3798799,4063701⟩,
  ⟨3798746,4063651⟩,
  ⟨3798693,4063601⟩
]

theorem screenB599700Block09344_09376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09344 screenB599700Boundary09376 screenB599700Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9344 screenB599700Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09376_09408 : List CellEndpoint := [
  ⟨3798639,4063551⟩,
  ⟨3798586,4063502⟩,
  ⟨3798532,4063452⟩,
  ⟨3798479,4063402⟩,
  ⟨3798426,4063352⟩,
  ⟨3798372,4063303⟩,
  ⟨3798319,4063253⟩,
  ⟨3798266,4063203⟩,
  ⟨3798212,4063153⟩,
  ⟨3798159,4063104⟩,
  ⟨3798105,4063054⟩,
  ⟨3798052,4063004⟩,
  ⟨3797999,4062954⟩,
  ⟨3797945,4062905⟩,
  ⟨3797892,4062855⟩,
  ⟨3797839,4062805⟩,
  ⟨3797786,4062756⟩,
  ⟨3797732,4062706⟩,
  ⟨3797679,4062656⟩,
  ⟨3797626,4062607⟩,
  ⟨3797572,4062557⟩,
  ⟨3797519,4062507⟩,
  ⟨3797466,4062458⟩,
  ⟨3797412,4062408⟩,
  ⟨3797359,4062358⟩,
  ⟨3797306,4062309⟩,
  ⟨3797253,4062259⟩,
  ⟨3797199,4062209⟩,
  ⟨3797146,4062160⟩,
  ⟨3797093,4062110⟩,
  ⟨3797040,4062060⟩,
  ⟨3796986,4062011⟩
]

theorem screenB599700Block09376_09408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09376 screenB599700Boundary09408 screenB599700Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9376 screenB599700Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09408_09440 : List CellEndpoint := [
  ⟨3796933,4061961⟩,
  ⟨3796880,4061912⟩,
  ⟨3796827,4061862⟩,
  ⟨3796773,4061812⟩,
  ⟨3796720,4061763⟩,
  ⟨3796667,4061713⟩,
  ⟨3796614,4061664⟩,
  ⟨3796561,4061614⟩,
  ⟨3796507,4061564⟩,
  ⟨3796454,4061515⟩,
  ⟨3796401,4061465⟩,
  ⟨3796348,4061416⟩,
  ⟨3796295,4061366⟩,
  ⟨3796241,4061317⟩,
  ⟨3796188,4061267⟩,
  ⟨3796135,4061218⟩,
  ⟨3796082,4061168⟩,
  ⟨3796029,4061118⟩,
  ⟨3795976,4061069⟩,
  ⟨3795923,4061019⟩,
  ⟨3795869,4060970⟩,
  ⟨3795816,4060920⟩,
  ⟨3795763,4060871⟩,
  ⟨3795710,4060821⟩,
  ⟨3795657,4060772⟩,
  ⟨3795604,4060722⟩,
  ⟨3795551,4060673⟩,
  ⟨3795498,4060623⟩,
  ⟨3795444,4060574⟩,
  ⟨3795391,4060524⟩,
  ⟨3795338,4060475⟩,
  ⟨3795285,4060425⟩
]

theorem screenB599700Block09408_09440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09408 screenB599700Boundary09440 screenB599700Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9408 screenB599700Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09440_09472 : List CellEndpoint := [
  ⟨3795232,4060376⟩,
  ⟨3795179,4060327⟩,
  ⟨3795126,4060277⟩,
  ⟨3795073,4060228⟩,
  ⟨3795020,4060178⟩,
  ⟨3794967,4060129⟩,
  ⟨3794914,4060079⟩,
  ⟨3794861,4060030⟩,
  ⟨3794808,4059980⟩,
  ⟨3794755,4059931⟩,
  ⟨3794701,4059882⟩,
  ⟨3794648,4059832⟩,
  ⟨3794595,4059783⟩,
  ⟨3794542,4059733⟩,
  ⟨3794489,4059684⟩,
  ⟨3794436,4059635⟩,
  ⟨3794383,4059585⟩,
  ⟨3794330,4059536⟩,
  ⟨3794277,4059486⟩,
  ⟨3794224,4059437⟩,
  ⟨3794171,4059388⟩,
  ⟨3794118,4059338⟩,
  ⟨3794065,4059289⟩,
  ⟨3794012,4059240⟩,
  ⟨3793959,4059190⟩,
  ⟨3793906,4059141⟩,
  ⟨3793853,4059091⟩,
  ⟨3793800,4059042⟩,
  ⟨3793747,4058993⟩,
  ⟨3793695,4058943⟩,
  ⟨3793642,4058894⟩,
  ⟨3793589,4058845⟩
]

theorem screenB599700Block09440_09472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09440 screenB599700Boundary09472 screenB599700Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9440 screenB599700Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09472_09504 : List CellEndpoint := [
  ⟨3793536,4058796⟩,
  ⟨3793483,4058746⟩,
  ⟨3793430,4058697⟩,
  ⟨3793377,4058648⟩,
  ⟨3793324,4058598⟩,
  ⟨3793271,4058549⟩,
  ⟨3793218,4058500⟩,
  ⟨3793165,4058450⟩,
  ⟨3793112,4058401⟩,
  ⟨3793059,4058352⟩,
  ⟨3793007,4058303⟩,
  ⟨3792954,4058253⟩,
  ⟨3792901,4058204⟩,
  ⟨3792848,4058155⟩,
  ⟨3792795,4058106⟩,
  ⟨3792742,4058056⟩,
  ⟨3792689,4058007⟩,
  ⟨3792636,4057958⟩,
  ⟨3792584,4057909⟩,
  ⟨3792531,4057859⟩,
  ⟨3792478,4057810⟩,
  ⟨3792425,4057761⟩,
  ⟨3792372,4057712⟩,
  ⟨3792319,4057663⟩,
  ⟨3792267,4057613⟩,
  ⟨3792214,4057564⟩,
  ⟨3792161,4057515⟩,
  ⟨3792108,4057466⟩,
  ⟨3792055,4057417⟩,
  ⟨3792003,4057367⟩,
  ⟨3791950,4057318⟩,
  ⟨3791897,4057269⟩
]

theorem screenB599700Block09472_09504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09472 screenB599700Boundary09504 screenB599700Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9472 screenB599700Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09504_09536 : List CellEndpoint := [
  ⟨3791844,4057220⟩,
  ⟨3791791,4057171⟩,
  ⟨3791739,4057122⟩,
  ⟨3791686,4057072⟩,
  ⟨3791633,4057023⟩,
  ⟨3791580,4056974⟩,
  ⟨3791528,4056925⟩,
  ⟨3791475,4056876⟩,
  ⟨3791422,4056827⟩,
  ⟨3791369,4056778⟩,
  ⟨3791317,4056728⟩,
  ⟨3791264,4056679⟩,
  ⟨3791211,4056630⟩,
  ⟨3791158,4056581⟩,
  ⟨3791106,4056532⟩,
  ⟨3791053,4056483⟩,
  ⟨3791000,4056434⟩,
  ⟨3790947,4056385⟩,
  ⟨3790895,4056336⟩,
  ⟨3790842,4056287⟩,
  ⟨3790789,4056237⟩,
  ⟨3790737,4056188⟩,
  ⟨3790684,4056139⟩,
  ⟨3790631,4056090⟩,
  ⟨3790579,4056041⟩,
  ⟨3790526,4055992⟩,
  ⟨3790473,4055943⟩,
  ⟨3790421,4055894⟩,
  ⟨3790368,4055845⟩,
  ⟨3790315,4055796⟩,
  ⟨3790263,4055747⟩,
  ⟨3790210,4055698⟩
]

theorem screenB599700Block09504_09536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09504 screenB599700Boundary09536 screenB599700Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9504 screenB599700Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09536_09568 : List CellEndpoint := [
  ⟨3790157,4055649⟩,
  ⟨3790105,4055600⟩,
  ⟨3790052,4055551⟩,
  ⟨3789999,4055502⟩,
  ⟨3789947,4055453⟩,
  ⟨3789894,4055404⟩,
  ⟨3789842,4055355⟩,
  ⟨3789789,4055306⟩,
  ⟨3789736,4055257⟩,
  ⟨3789684,4055208⟩,
  ⟨3789631,4055159⟩,
  ⟨3789579,4055110⟩,
  ⟨3789526,4055061⟩,
  ⟨3789473,4055012⟩,
  ⟨3789421,4054963⟩,
  ⟨3789368,4054914⟩,
  ⟨3789316,4054865⟩,
  ⟨3789263,4054816⟩,
  ⟨3789211,4054767⟩,
  ⟨3789158,4054718⟩,
  ⟨3789106,4054669⟩,
  ⟨3789053,4054621⟩,
  ⟨3789000,4054572⟩,
  ⟨3788948,4054523⟩,
  ⟨3788895,4054474⟩,
  ⟨3788843,4054425⟩,
  ⟨3788790,4054376⟩,
  ⟨3788738,4054327⟩,
  ⟨3788685,4054278⟩,
  ⟨3788633,4054229⟩,
  ⟨3788580,4054180⟩,
  ⟨3788528,4054132⟩
]

theorem screenB599700Block09536_09568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09536 screenB599700Boundary09568 screenB599700Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9536 screenB599700Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09568_09600 : List CellEndpoint := [
  ⟨3788475,4054083⟩,
  ⟨3788423,4054034⟩,
  ⟨3788370,4053985⟩,
  ⟨3788318,4053936⟩,
  ⟨3788265,4053887⟩,
  ⟨3788213,4053838⟩,
  ⟨3788160,4053790⟩,
  ⟨3788108,4053741⟩,
  ⟨3788055,4053692⟩,
  ⟨3788003,4053643⟩,
  ⟨3787951,4053594⟩,
  ⟨3787898,4053545⟩,
  ⟨3787846,4053497⟩,
  ⟨3787793,4053448⟩,
  ⟨3787741,4053399⟩,
  ⟨3787688,4053350⟩,
  ⟨3787636,4053301⟩,
  ⟨3787584,4053253⟩,
  ⟨3787531,4053204⟩,
  ⟨3787479,4053155⟩,
  ⟨3787426,4053106⟩,
  ⟨3787374,4053057⟩,
  ⟨3787321,4053009⟩,
  ⟨3787269,4052960⟩,
  ⟨3787217,4052911⟩,
  ⟨3787164,4052862⟩,
  ⟨3787112,4052814⟩,
  ⟨3787060,4052765⟩,
  ⟨3787007,4052716⟩,
  ⟨3786955,4052667⟩,
  ⟨3786902,4052619⟩,
  ⟨3786850,4052570⟩
]

theorem screenB599700Block09568_09600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09568 screenB599700Boundary09600 screenB599700Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9568 screenB599700Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09600_09632 : List CellEndpoint := [
  ⟨3786798,4052521⟩,
  ⟨3786745,4052472⟩,
  ⟨3786693,4052424⟩,
  ⟨3786641,4052375⟩,
  ⟨3786588,4052326⟩,
  ⟨3786536,4052278⟩,
  ⟨3786484,4052229⟩,
  ⟨3786431,4052180⟩,
  ⟨3786379,4052132⟩,
  ⟨3786327,4052083⟩,
  ⟨3786275,4052034⟩,
  ⟨3786222,4051985⟩,
  ⟨3786170,4051937⟩,
  ⟨3786118,4051888⟩,
  ⟨3786065,4051839⟩,
  ⟨3786013,4051791⟩,
  ⟨3785961,4051742⟩,
  ⟨3785909,4051694⟩,
  ⟨3785856,4051645⟩,
  ⟨3785804,4051596⟩,
  ⟨3785752,4051548⟩,
  ⟨3785700,4051499⟩,
  ⟨3785647,4051450⟩,
  ⟨3785595,4051402⟩,
  ⟨3785543,4051353⟩,
  ⟨3785491,4051304⟩,
  ⟨3785438,4051256⟩,
  ⟨3785386,4051207⟩,
  ⟨3785334,4051159⟩,
  ⟨3785282,4051110⟩,
  ⟨3785229,4051061⟩,
  ⟨3785177,4051013⟩
]

theorem screenB599700Block09600_09632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09600 screenB599700Boundary09632 screenB599700Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9600 screenB599700Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09632_09664 : List CellEndpoint := [
  ⟨3785125,4050964⟩,
  ⟨3785073,4050916⟩,
  ⟨3785021,4050867⟩,
  ⟨3784968,4050819⟩,
  ⟨3784916,4050770⟩,
  ⟨3784864,4050721⟩,
  ⟨3784812,4050673⟩,
  ⟨3784760,4050624⟩,
  ⟨3784708,4050576⟩,
  ⟨3784655,4050527⟩,
  ⟨3784603,4050479⟩,
  ⟨3784551,4050430⟩,
  ⟨3784499,4050382⟩,
  ⟨3784447,4050333⟩,
  ⟨3784395,4050285⟩,
  ⟨3784343,4050236⟩,
  ⟨3784290,4050188⟩,
  ⟨3784238,4050139⟩,
  ⟨3784186,4050091⟩,
  ⟨3784134,4050042⟩,
  ⟨3784082,4049994⟩,
  ⟨3784030,4049945⟩,
  ⟨3783978,4049897⟩,
  ⟨3783926,4049848⟩,
  ⟨3783874,4049800⟩,
  ⟨3783821,4049751⟩,
  ⟨3783769,4049703⟩,
  ⟨3783717,4049654⟩,
  ⟨3783665,4049606⟩,
  ⟨3783613,4049557⟩,
  ⟨3783561,4049509⟩,
  ⟨3783509,4049460⟩
]

theorem screenB599700Block09632_09664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09632 screenB599700Boundary09664 screenB599700Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9632 screenB599700Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09664_09696 : List CellEndpoint := [
  ⟨3783457,4049412⟩,
  ⟨3783405,4049364⟩,
  ⟨3783353,4049315⟩,
  ⟨3783301,4049267⟩,
  ⟨3783249,4049218⟩,
  ⟨3783197,4049170⟩,
  ⟨3783145,4049122⟩,
  ⟨3783093,4049073⟩,
  ⟨3783041,4049025⟩,
  ⟨3782989,4048976⟩,
  ⟨3782937,4048928⟩,
  ⟨3782885,4048880⟩,
  ⟨3782833,4048831⟩,
  ⟨3782781,4048783⟩,
  ⟨3782729,4048734⟩,
  ⟨3782677,4048686⟩,
  ⟨3782625,4048638⟩,
  ⟨3782573,4048589⟩,
  ⟨3782521,4048541⟩,
  ⟨3782469,4048493⟩,
  ⟨3782417,4048444⟩,
  ⟨3782365,4048396⟩,
  ⟨3782313,4048348⟩,
  ⟨3782261,4048299⟩,
  ⟨3782209,4048251⟩,
  ⟨3782157,4048203⟩,
  ⟨3782105,4048154⟩,
  ⟨3782053,4048106⟩,
  ⟨3782001,4048058⟩,
  ⟨3781949,4048009⟩,
  ⟨3781897,4047961⟩,
  ⟨3781845,4047913⟩
]

theorem screenB599700Block09664_09696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09664 screenB599700Boundary09696 screenB599700Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9664 screenB599700Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09696_09728 : List CellEndpoint := [
  ⟨3781793,4047864⟩,
  ⟨3781741,4047816⟩,
  ⟨3781689,4047768⟩,
  ⟨3781638,4047720⟩,
  ⟨3781586,4047671⟩,
  ⟨3781534,4047623⟩,
  ⟨3781482,4047575⟩,
  ⟨3781430,4047526⟩,
  ⟨3781378,4047478⟩,
  ⟨3781326,4047430⟩,
  ⟨3781274,4047382⟩,
  ⟨3781223,4047333⟩,
  ⟨3781171,4047285⟩,
  ⟨3781119,4047237⟩,
  ⟨3781067,4047189⟩,
  ⟨3781015,4047140⟩,
  ⟨3780963,4047092⟩,
  ⟨3780911,4047044⟩,
  ⟨3780860,4046996⟩,
  ⟨3780808,4046948⟩,
  ⟨3780756,4046899⟩,
  ⟨3780704,4046851⟩,
  ⟨3780652,4046803⟩,
  ⟨3780600,4046755⟩,
  ⟨3780549,4046707⟩,
  ⟨3780497,4046658⟩,
  ⟨3780445,4046610⟩,
  ⟨3780393,4046562⟩,
  ⟨3780341,4046514⟩,
  ⟨3780290,4046466⟩,
  ⟨3780238,4046418⟩,
  ⟨3780186,4046369⟩
]

theorem screenB599700Block09696_09728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09696 screenB599700Boundary09728 screenB599700Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9696 screenB599700Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09728_09760 : List CellEndpoint := [
  ⟨3780134,4046321⟩,
  ⟨3780082,4046273⟩,
  ⟨3780031,4046225⟩,
  ⟨3779979,4046177⟩,
  ⟨3779927,4046129⟩,
  ⟨3779875,4046081⟩,
  ⟨3779824,4046032⟩,
  ⟨3779772,4045984⟩,
  ⟨3779720,4045936⟩,
  ⟨3779668,4045888⟩,
  ⟨3779617,4045840⟩,
  ⟨3779565,4045792⟩,
  ⟨3779513,4045744⟩,
  ⟨3779462,4045696⟩,
  ⟨3779410,4045648⟩,
  ⟨3779358,4045600⟩,
  ⟨3779306,4045551⟩,
  ⟨3779255,4045503⟩,
  ⟨3779203,4045455⟩,
  ⟨3779151,4045407⟩,
  ⟨3779100,4045359⟩,
  ⟨3779048,4045311⟩,
  ⟨3778996,4045263⟩,
  ⟨3778945,4045215⟩,
  ⟨3778893,4045167⟩,
  ⟨3778841,4045119⟩,
  ⟨3778790,4045071⟩,
  ⟨3778738,4045023⟩,
  ⟨3778686,4044975⟩,
  ⟨3778635,4044927⟩,
  ⟨3778583,4044879⟩,
  ⟨3778531,4044831⟩
]

theorem screenB599700Block09728_09760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09728 screenB599700Boundary09760 screenB599700Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9728 screenB599700Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09760_09792 : List CellEndpoint := [
  ⟨3778480,4044783⟩,
  ⟨3778428,4044735⟩,
  ⟨3778376,4044687⟩,
  ⟨3778325,4044639⟩,
  ⟨3778273,4044591⟩,
  ⟨3778222,4044543⟩,
  ⟨3778170,4044495⟩,
  ⟨3778118,4044447⟩,
  ⟨3778067,4044399⟩,
  ⟨3778015,4044351⟩,
  ⟨3777964,4044303⟩,
  ⟨3777912,4044255⟩,
  ⟨3777860,4044207⟩,
  ⟨3777809,4044159⟩,
  ⟨3777757,4044111⟩,
  ⟨3777706,4044063⟩,
  ⟨3777654,4044015⟩,
  ⟨3777603,4043967⟩,
  ⟨3777551,4043919⟩,
  ⟨3777499,4043871⟩,
  ⟨3777448,4043823⟩,
  ⟨3777396,4043776⟩,
  ⟨3777345,4043728⟩,
  ⟨3777293,4043680⟩,
  ⟨3777242,4043632⟩,
  ⟨3777190,4043584⟩,
  ⟨3777139,4043536⟩,
  ⟨3777087,4043488⟩,
  ⟨3777036,4043440⟩,
  ⟨3776984,4043392⟩,
  ⟨3776933,4043344⟩,
  ⟨3776881,4043297⟩
]

theorem screenB599700Block09760_09792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09760 screenB599700Boundary09792 screenB599700Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9760 screenB599700Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09792_09824 : List CellEndpoint := [
  ⟨3776830,4043249⟩,
  ⟨3776778,4043201⟩,
  ⟨3776727,4043153⟩,
  ⟨3776675,4043105⟩,
  ⟨3776624,4043057⟩,
  ⟨3776572,4043009⟩,
  ⟨3776521,4042962⟩,
  ⟨3776469,4042914⟩,
  ⟨3776418,4042866⟩,
  ⟨3776366,4042818⟩,
  ⟨3776315,4042770⟩,
  ⟨3776263,4042722⟩,
  ⟨3776212,4042675⟩,
  ⟨3776161,4042627⟩,
  ⟨3776109,4042579⟩,
  ⟨3776058,4042531⟩,
  ⟨3776006,4042483⟩,
  ⟨3775955,4042436⟩,
  ⟨3775903,4042388⟩,
  ⟨3775852,4042340⟩,
  ⟨3775801,4042292⟩,
  ⟨3775749,4042244⟩,
  ⟨3775698,4042197⟩,
  ⟨3775646,4042149⟩,
  ⟨3775595,4042101⟩,
  ⟨3775544,4042053⟩,
  ⟨3775492,4042006⟩,
  ⟨3775441,4041958⟩,
  ⟨3775390,4041910⟩,
  ⟨3775338,4041862⟩,
  ⟨3775287,4041815⟩,
  ⟨3775235,4041767⟩
]

theorem screenB599700Block09792_09824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09792 screenB599700Boundary09824 screenB599700Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9792 screenB599700Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09824_09856 : List CellEndpoint := [
  ⟨3775184,4041719⟩,
  ⟨3775133,4041671⟩,
  ⟨3775081,4041624⟩,
  ⟨3775030,4041576⟩,
  ⟨3774979,4041528⟩,
  ⟨3774927,4041481⟩,
  ⟨3774876,4041433⟩,
  ⟨3774825,4041385⟩,
  ⟨3774773,4041337⟩,
  ⟨3774722,4041290⟩,
  ⟨3774671,4041242⟩,
  ⟨3774620,4041194⟩,
  ⟨3774568,4041147⟩,
  ⟨3774517,4041099⟩,
  ⟨3774466,4041051⟩,
  ⟨3774414,4041004⟩,
  ⟨3774363,4040956⟩,
  ⟨3774312,4040908⟩,
  ⟨3774260,4040861⟩,
  ⟨3774209,4040813⟩,
  ⟨3774158,4040765⟩,
  ⟨3774107,4040718⟩,
  ⟨3774055,4040670⟩,
  ⟨3774004,4040623⟩,
  ⟨3773953,4040575⟩,
  ⟨3773902,4040527⟩,
  ⟨3773850,4040480⟩,
  ⟨3773799,4040432⟩,
  ⟨3773748,4040384⟩,
  ⟨3773697,4040337⟩,
  ⟨3773645,4040289⟩,
  ⟨3773594,4040242⟩
]

theorem screenB599700Block09824_09856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09824 screenB599700Boundary09856 screenB599700Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9824 screenB599700Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09856_09888 : List CellEndpoint := [
  ⟨3773543,4040194⟩,
  ⟨3773492,4040146⟩,
  ⟨3773441,4040099⟩,
  ⟨3773389,4040051⟩,
  ⟨3773338,4040004⟩,
  ⟨3773287,4039956⟩,
  ⟨3773236,4039909⟩,
  ⟨3773185,4039861⟩,
  ⟨3773133,4039813⟩,
  ⟨3773082,4039766⟩,
  ⟨3773031,4039718⟩,
  ⟨3772980,4039671⟩,
  ⟨3772929,4039623⟩,
  ⟨3772877,4039576⟩,
  ⟨3772826,4039528⟩,
  ⟨3772775,4039481⟩,
  ⟨3772724,4039433⟩,
  ⟨3772673,4039386⟩,
  ⟨3772622,4039338⟩,
  ⟨3772571,4039291⟩,
  ⟨3772519,4039243⟩,
  ⟨3772468,4039196⟩,
  ⟨3772417,4039148⟩,
  ⟨3772366,4039101⟩,
  ⟨3772315,4039053⟩,
  ⟨3772264,4039006⟩,
  ⟨3772213,4038958⟩,
  ⟨3772162,4038911⟩,
  ⟨3772110,4038863⟩,
  ⟨3772059,4038816⟩,
  ⟨3772008,4038768⟩,
  ⟨3771957,4038721⟩
]

theorem screenB599700Block09856_09888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09856 screenB599700Boundary09888 screenB599700Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9856 screenB599700Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09888_09920 : List CellEndpoint := [
  ⟨3771906,4038673⟩,
  ⟨3771855,4038626⟩,
  ⟨3771804,4038578⟩,
  ⟨3771753,4038531⟩,
  ⟨3771702,4038484⟩,
  ⟨3771651,4038436⟩,
  ⟨3771600,4038389⟩,
  ⟨3771549,4038341⟩,
  ⟨3771498,4038294⟩,
  ⟨3771447,4038246⟩,
  ⟨3771396,4038199⟩,
  ⟨3771344,4038152⟩,
  ⟨3771293,4038104⟩,
  ⟨3771242,4038057⟩,
  ⟨3771191,4038009⟩,
  ⟨3771140,4037962⟩,
  ⟨3771089,4037915⟩,
  ⟨3771038,4037867⟩,
  ⟨3770987,4037820⟩,
  ⟨3770936,4037773⟩,
  ⟨3770885,4037725⟩,
  ⟨3770834,4037678⟩,
  ⟨3770783,4037630⟩,
  ⟨3770732,4037583⟩,
  ⟨3770681,4037536⟩,
  ⟨3770630,4037488⟩,
  ⟨3770579,4037441⟩,
  ⟨3770528,4037394⟩,
  ⟨3770477,4037346⟩,
  ⟨3770427,4037299⟩,
  ⟨3770376,4037252⟩,
  ⟨3770325,4037204⟩
]

theorem screenB599700Block09888_09920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09888 screenB599700Boundary09920 screenB599700Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9888 screenB599700Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09920_09952 : List CellEndpoint := [
  ⟨3770274,4037157⟩,
  ⟨3770223,4037110⟩,
  ⟨3770172,4037062⟩,
  ⟨3770121,4037015⟩,
  ⟨3770070,4036968⟩,
  ⟨3770019,4036921⟩,
  ⟨3769968,4036873⟩,
  ⟨3769917,4036826⟩,
  ⟨3769866,4036779⟩,
  ⟨3769815,4036731⟩,
  ⟨3769764,4036684⟩,
  ⟨3769714,4036637⟩,
  ⟨3769663,4036590⟩,
  ⟨3769612,4036542⟩,
  ⟨3769561,4036495⟩,
  ⟨3769510,4036448⟩,
  ⟨3769459,4036401⟩,
  ⟨3769408,4036353⟩,
  ⟨3769357,4036306⟩,
  ⟨3769307,4036259⟩,
  ⟨3769256,4036212⟩,
  ⟨3769205,4036164⟩,
  ⟨3769154,4036117⟩,
  ⟨3769103,4036070⟩,
  ⟨3769052,4036023⟩,
  ⟨3769001,4035976⟩,
  ⟨3768951,4035928⟩,
  ⟨3768900,4035881⟩,
  ⟨3768849,4035834⟩,
  ⟨3768798,4035787⟩,
  ⟨3768747,4035740⟩,
  ⟨3768697,4035692⟩
]

theorem screenB599700Block09920_09952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09920 screenB599700Boundary09952 screenB599700Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9920 screenB599700Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09952_09984 : List CellEndpoint := [
  ⟨3768646,4035645⟩,
  ⟨3768595,4035598⟩,
  ⟨3768544,4035551⟩,
  ⟨3768493,4035504⟩,
  ⟨3768443,4035456⟩,
  ⟨3768392,4035409⟩,
  ⟨3768341,4035362⟩,
  ⟨3768290,4035315⟩,
  ⟨3768239,4035268⟩,
  ⟨3768189,4035221⟩,
  ⟨3768138,4035174⟩,
  ⟨3768087,4035126⟩,
  ⟨3768036,4035079⟩,
  ⟨3767986,4035032⟩,
  ⟨3767935,4034985⟩,
  ⟨3767884,4034938⟩,
  ⟨3767833,4034891⟩,
  ⟨3767783,4034844⟩,
  ⟨3767732,4034797⟩,
  ⟨3767681,4034750⟩,
  ⟨3767631,4034702⟩,
  ⟨3767580,4034655⟩,
  ⟨3767529,4034608⟩,
  ⟨3767478,4034561⟩,
  ⟨3767428,4034514⟩,
  ⟨3767377,4034467⟩,
  ⟨3767326,4034420⟩,
  ⟨3767276,4034373⟩,
  ⟨3767225,4034326⟩,
  ⟨3767174,4034279⟩,
  ⟨3767123,4034232⟩,
  ⟨3767073,4034185⟩
]

theorem screenB599700Block09952_09984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09952 screenB599700Boundary09984 screenB599700Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9952 screenB599700Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09984_10016 : List CellEndpoint := [
  ⟨3767022,4034138⟩,
  ⟨3766971,4034091⟩,
  ⟨3766921,4034044⟩,
  ⟨3766870,4033996⟩,
  ⟨3766819,4033949⟩,
  ⟨3766769,4033902⟩,
  ⟨3766718,4033855⟩,
  ⟨3766667,4033808⟩,
  ⟨3766617,4033761⟩,
  ⟨3766566,4033714⟩,
  ⟨3766516,4033667⟩,
  ⟨3766465,4033620⟩,
  ⟨3766414,4033573⟩,
  ⟨3766364,4033526⟩,
  ⟨3766313,4033479⟩,
  ⟨3766262,4033432⟩,
  ⟨3766212,4033385⟩,
  ⟨3766161,4033338⟩,
  ⟨3766111,4033291⟩,
  ⟨3766060,4033245⟩,
  ⟨3766009,4033198⟩,
  ⟨3765959,4033151⟩,
  ⟨3765908,4033104⟩,
  ⟨3765858,4033057⟩,
  ⟨3765807,4033010⟩,
  ⟨3765756,4032963⟩,
  ⟨3765706,4032916⟩,
  ⟨3765655,4032869⟩,
  ⟨3765605,4032822⟩,
  ⟨3765554,4032775⟩,
  ⟨3765504,4032728⟩,
  ⟨3765453,4032681⟩
]

theorem screenB599700Block09984_10016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09984 screenB599700Boundary10016 screenB599700Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9984 screenB599700Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10016_10048 : List CellEndpoint := [
  ⟨3765403,4032634⟩,
  ⟨3765352,4032587⟩,
  ⟨3765301,4032541⟩,
  ⟨3765251,4032494⟩,
  ⟨3765200,4032447⟩,
  ⟨3765150,4032400⟩,
  ⟨3765099,4032353⟩,
  ⟨3765049,4032306⟩,
  ⟨3764998,4032259⟩,
  ⟨3764948,4032212⟩,
  ⟨3764897,4032165⟩,
  ⟨3764847,4032119⟩,
  ⟨3764796,4032072⟩,
  ⟨3764746,4032025⟩,
  ⟨3764695,4031978⟩,
  ⟨3764645,4031931⟩,
  ⟨3764594,4031884⟩,
  ⟨3764544,4031837⟩,
  ⟨3764493,4031791⟩,
  ⟨3764443,4031744⟩,
  ⟨3764392,4031697⟩,
  ⟨3764342,4031650⟩,
  ⟨3764292,4031603⟩,
  ⟨3764241,4031557⟩,
  ⟨3764191,4031510⟩,
  ⟨3764140,4031463⟩,
  ⟨3764090,4031416⟩,
  ⟨3764039,4031369⟩,
  ⟨3763989,4031323⟩,
  ⟨3763938,4031276⟩,
  ⟨3763888,4031229⟩,
  ⟨3763838,4031182⟩
]

theorem screenB599700Block10016_10048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10016 screenB599700Boundary10048 screenB599700Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10016 screenB599700Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10048_10080 : List CellEndpoint := [
  ⟨3763787,4031135⟩,
  ⟨3763737,4031089⟩,
  ⟨3763686,4031042⟩,
  ⟨3763636,4030995⟩,
  ⟨3763586,4030948⟩,
  ⟨3763535,4030902⟩,
  ⟨3763485,4030855⟩,
  ⟨3763434,4030808⟩,
  ⟨3763384,4030761⟩,
  ⟨3763334,4030715⟩,
  ⟨3763283,4030668⟩,
  ⟨3763233,4030621⟩,
  ⟨3763183,4030574⟩,
  ⟨3763132,4030528⟩,
  ⟨3763082,4030481⟩,
  ⟨3763032,4030434⟩,
  ⟨3762981,4030388⟩,
  ⟨3762931,4030341⟩,
  ⟨3762881,4030294⟩,
  ⟨3762830,4030247⟩,
  ⟨3762780,4030201⟩,
  ⟨3762730,4030154⟩,
  ⟨3762679,4030107⟩,
  ⟨3762629,4030061⟩,
  ⟨3762579,4030014⟩,
  ⟨3762528,4029967⟩,
  ⟨3762478,4029921⟩,
  ⟨3762428,4029874⟩,
  ⟨3762378,4029827⟩,
  ⟨3762327,4029781⟩,
  ⟨3762277,4029734⟩,
  ⟨3762227,4029687⟩
]

theorem screenB599700Block10048_10080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10048 screenB599700Boundary10080 screenB599700Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10048 screenB599700Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10080_10112 : List CellEndpoint := [
  ⟨3762176,4029641⟩,
  ⟨3762126,4029594⟩,
  ⟨3762076,4029547⟩,
  ⟨3762026,4029501⟩,
  ⟨3761975,4029454⟩,
  ⟨3761925,4029408⟩,
  ⟨3761875,4029361⟩,
  ⟨3761825,4029314⟩,
  ⟨3761774,4029268⟩,
  ⟨3761724,4029221⟩,
  ⟨3761674,4029174⟩,
  ⟨3761624,4029128⟩,
  ⟨3761574,4029081⟩,
  ⟨3761523,4029035⟩,
  ⟨3761473,4028988⟩,
  ⟨3761423,4028942⟩,
  ⟨3761373,4028895⟩,
  ⟨3761322,4028848⟩,
  ⟨3761272,4028802⟩,
  ⟨3761222,4028755⟩,
  ⟨3761172,4028709⟩,
  ⟨3761122,4028662⟩,
  ⟨3761071,4028616⟩,
  ⟨3761021,4028569⟩,
  ⟨3760971,4028522⟩,
  ⟨3760921,4028476⟩,
  ⟨3760871,4028429⟩,
  ⟨3760821,4028383⟩,
  ⟨3760770,4028336⟩,
  ⟨3760720,4028290⟩,
  ⟨3760670,4028243⟩,
  ⟨3760620,4028197⟩
]

theorem screenB599700Block10080_10112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10080 screenB599700Boundary10112 screenB599700Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10080 screenB599700Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10112_10144 : List CellEndpoint := [
  ⟨3760570,4028150⟩,
  ⟨3760520,4028104⟩,
  ⟨3760470,4028057⟩,
  ⟨3760419,4028011⟩,
  ⟨3760369,4027964⟩,
  ⟨3760319,4027918⟩,
  ⟨3760269,4027871⟩,
  ⟨3760219,4027825⟩,
  ⟨3760169,4027778⟩,
  ⟨3760119,4027732⟩,
  ⟨3760068,4027685⟩,
  ⟨3760018,4027639⟩,
  ⟨3759968,4027592⟩,
  ⟨3759918,4027546⟩,
  ⟨3759868,4027499⟩,
  ⟨3759818,4027453⟩,
  ⟨3759768,4027407⟩,
  ⟨3759718,4027360⟩,
  ⟨3759668,4027314⟩,
  ⟨3759618,4027267⟩,
  ⟨3759568,4027221⟩,
  ⟨3759517,4027174⟩,
  ⟨3759467,4027128⟩,
  ⟨3759417,4027082⟩,
  ⟨3759367,4027035⟩,
  ⟨3759317,4026989⟩,
  ⟨3759267,4026942⟩,
  ⟨3759217,4026896⟩,
  ⟨3759167,4026850⟩,
  ⟨3759117,4026803⟩,
  ⟨3759067,4026757⟩,
  ⟨3759017,4026710⟩
]

theorem screenB599700Block10112_10144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10112 screenB599700Boundary10144 screenB599700Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10112 screenB599700Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10144_10176 : List CellEndpoint := [
  ⟨3758967,4026664⟩,
  ⟨3758917,4026618⟩,
  ⟨3758867,4026571⟩,
  ⟨3758817,4026525⟩,
  ⟨3758767,4026479⟩,
  ⟨3758717,4026432⟩,
  ⟨3758667,4026386⟩,
  ⟨3758617,4026339⟩,
  ⟨3758567,4026293⟩,
  ⟨3758517,4026247⟩,
  ⟨3758467,4026200⟩,
  ⟨3758417,4026154⟩,
  ⟨3758367,4026108⟩,
  ⟨3758317,4026061⟩,
  ⟨3758267,4026015⟩,
  ⟨3758217,4025969⟩,
  ⟨3758167,4025922⟩,
  ⟨3758117,4025876⟩,
  ⟨3758067,4025830⟩,
  ⟨3758017,4025784⟩,
  ⟨3757967,4025737⟩,
  ⟨3757918,4025691⟩,
  ⟨3757868,4025645⟩,
  ⟨3757818,4025598⟩,
  ⟨3757768,4025552⟩,
  ⟨3757718,4025506⟩,
  ⟨3757668,4025460⟩,
  ⟨3757618,4025413⟩,
  ⟨3757568,4025367⟩,
  ⟨3757518,4025321⟩,
  ⟨3757468,4025274⟩,
  ⟨3757418,4025228⟩
]

theorem screenB599700Block10144_10176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10144 screenB599700Boundary10176 screenB599700Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10144 screenB599700Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10176_10208 : List CellEndpoint := [
  ⟨3757369,4025182⟩,
  ⟨3757319,4025136⟩,
  ⟨3757269,4025089⟩,
  ⟨3757219,4025043⟩,
  ⟨3757169,4024997⟩,
  ⟨3757119,4024951⟩,
  ⟨3757069,4024905⟩,
  ⟨3757019,4024858⟩,
  ⟨3756970,4024812⟩,
  ⟨3756920,4024766⟩,
  ⟨3756870,4024720⟩,
  ⟨3756820,4024673⟩,
  ⟨3756770,4024627⟩,
  ⟨3756720,4024581⟩,
  ⟨3756671,4024535⟩,
  ⟨3756621,4024489⟩,
  ⟨3756571,4024442⟩,
  ⟨3756521,4024396⟩,
  ⟨3756471,4024350⟩,
  ⟨3756422,4024304⟩,
  ⟨3756372,4024258⟩,
  ⟨3756322,4024212⟩,
  ⟨3756272,4024165⟩,
  ⟨3756222,4024119⟩,
  ⟨3756173,4024073⟩,
  ⟨3756123,4024027⟩,
  ⟨3756073,4023981⟩,
  ⟨3756023,4023935⟩,
  ⟨3755973,4023889⟩,
  ⟨3755924,4023842⟩,
  ⟨3755874,4023796⟩,
  ⟨3755824,4023750⟩
]

theorem screenB599700Block10176_10208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10176 screenB599700Boundary10208 screenB599700Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10176 screenB599700Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10208_10240 : List CellEndpoint := [
  ⟨3755774,4023704⟩,
  ⟨3755725,4023658⟩,
  ⟨3755675,4023612⟩,
  ⟨3755625,4023566⟩,
  ⟨3755575,4023520⟩,
  ⟨3755526,4023473⟩,
  ⟨3755476,4023427⟩,
  ⟨3755426,4023381⟩,
  ⟨3755377,4023335⟩,
  ⟨3755327,4023289⟩,
  ⟨3755277,4023243⟩,
  ⟨3755227,4023197⟩,
  ⟨3755178,4023151⟩,
  ⟨3755128,4023105⟩,
  ⟨3755078,4023059⟩,
  ⟨3755029,4023013⟩,
  ⟨3754979,4022967⟩,
  ⟨3754929,4022921⟩,
  ⟨3754880,4022875⟩,
  ⟨3754830,4022829⟩,
  ⟨3754780,4022782⟩,
  ⟨3754730,4022736⟩,
  ⟨3754681,4022690⟩,
  ⟨3754631,4022644⟩,
  ⟨3754581,4022598⟩,
  ⟨3754532,4022552⟩,
  ⟨3754482,4022506⟩,
  ⟨3754432,4022460⟩,
  ⟨3754383,4022414⟩,
  ⟨3754333,4022368⟩,
  ⟨3754284,4022322⟩,
  ⟨3754234,4022276⟩
]

theorem screenB599700Block10208_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10208 screenB599700Boundary10240 screenB599700Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10208 screenB599700Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09216_09280 : List CellEndpoint := screenB599700Rows09216_09248++screenB599700Rows09248_09280
theorem screenB599700Block09216_09280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary09280 screenB599700Rows09216_09280 :=
  screenB599700Block09216_09248.append screenB599700Block09248_09280

def screenB599700Rows09280_09344 : List CellEndpoint := screenB599700Rows09280_09312++screenB599700Rows09312_09344
theorem screenB599700Block09280_09344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09280 screenB599700Boundary09344 screenB599700Rows09280_09344 :=
  screenB599700Block09280_09312.append screenB599700Block09312_09344

def screenB599700Rows09216_09344 : List CellEndpoint := screenB599700Rows09216_09280++screenB599700Rows09280_09344
theorem screenB599700Block09216_09344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary09344 screenB599700Rows09216_09344 :=
  screenB599700Block09216_09280.append screenB599700Block09280_09344

def screenB599700Rows09344_09408 : List CellEndpoint := screenB599700Rows09344_09376++screenB599700Rows09376_09408
theorem screenB599700Block09344_09408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09344 screenB599700Boundary09408 screenB599700Rows09344_09408 :=
  screenB599700Block09344_09376.append screenB599700Block09376_09408

def screenB599700Rows09408_09472 : List CellEndpoint := screenB599700Rows09408_09440++screenB599700Rows09440_09472
theorem screenB599700Block09408_09472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09408 screenB599700Boundary09472 screenB599700Rows09408_09472 :=
  screenB599700Block09408_09440.append screenB599700Block09440_09472

def screenB599700Rows09344_09472 : List CellEndpoint := screenB599700Rows09344_09408++screenB599700Rows09408_09472
theorem screenB599700Block09344_09472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09344 screenB599700Boundary09472 screenB599700Rows09344_09472 :=
  screenB599700Block09344_09408.append screenB599700Block09408_09472

def screenB599700Rows09216_09472 : List CellEndpoint := screenB599700Rows09216_09344++screenB599700Rows09344_09472
theorem screenB599700Block09216_09472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary09472 screenB599700Rows09216_09472 :=
  screenB599700Block09216_09344.append screenB599700Block09344_09472

def screenB599700Rows09472_09536 : List CellEndpoint := screenB599700Rows09472_09504++screenB599700Rows09504_09536
theorem screenB599700Block09472_09536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09472 screenB599700Boundary09536 screenB599700Rows09472_09536 :=
  screenB599700Block09472_09504.append screenB599700Block09504_09536

def screenB599700Rows09536_09600 : List CellEndpoint := screenB599700Rows09536_09568++screenB599700Rows09568_09600
theorem screenB599700Block09536_09600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09536 screenB599700Boundary09600 screenB599700Rows09536_09600 :=
  screenB599700Block09536_09568.append screenB599700Block09568_09600

def screenB599700Rows09472_09600 : List CellEndpoint := screenB599700Rows09472_09536++screenB599700Rows09536_09600
theorem screenB599700Block09472_09600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09472 screenB599700Boundary09600 screenB599700Rows09472_09600 :=
  screenB599700Block09472_09536.append screenB599700Block09536_09600

def screenB599700Rows09600_09664 : List CellEndpoint := screenB599700Rows09600_09632++screenB599700Rows09632_09664
theorem screenB599700Block09600_09664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09600 screenB599700Boundary09664 screenB599700Rows09600_09664 :=
  screenB599700Block09600_09632.append screenB599700Block09632_09664

def screenB599700Rows09664_09728 : List CellEndpoint := screenB599700Rows09664_09696++screenB599700Rows09696_09728
theorem screenB599700Block09664_09728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09664 screenB599700Boundary09728 screenB599700Rows09664_09728 :=
  screenB599700Block09664_09696.append screenB599700Block09696_09728

def screenB599700Rows09600_09728 : List CellEndpoint := screenB599700Rows09600_09664++screenB599700Rows09664_09728
theorem screenB599700Block09600_09728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09600 screenB599700Boundary09728 screenB599700Rows09600_09728 :=
  screenB599700Block09600_09664.append screenB599700Block09664_09728

def screenB599700Rows09472_09728 : List CellEndpoint := screenB599700Rows09472_09600++screenB599700Rows09600_09728
theorem screenB599700Block09472_09728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09472 screenB599700Boundary09728 screenB599700Rows09472_09728 :=
  screenB599700Block09472_09600.append screenB599700Block09600_09728

def screenB599700Rows09216_09728 : List CellEndpoint := screenB599700Rows09216_09472++screenB599700Rows09472_09728
theorem screenB599700Block09216_09728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary09728 screenB599700Rows09216_09728 :=
  screenB599700Block09216_09472.append screenB599700Block09472_09728

def screenB599700Rows09728_09792 : List CellEndpoint := screenB599700Rows09728_09760++screenB599700Rows09760_09792
theorem screenB599700Block09728_09792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09728 screenB599700Boundary09792 screenB599700Rows09728_09792 :=
  screenB599700Block09728_09760.append screenB599700Block09760_09792

def screenB599700Rows09792_09856 : List CellEndpoint := screenB599700Rows09792_09824++screenB599700Rows09824_09856
theorem screenB599700Block09792_09856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09792 screenB599700Boundary09856 screenB599700Rows09792_09856 :=
  screenB599700Block09792_09824.append screenB599700Block09824_09856

def screenB599700Rows09728_09856 : List CellEndpoint := screenB599700Rows09728_09792++screenB599700Rows09792_09856
theorem screenB599700Block09728_09856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09728 screenB599700Boundary09856 screenB599700Rows09728_09856 :=
  screenB599700Block09728_09792.append screenB599700Block09792_09856

def screenB599700Rows09856_09920 : List CellEndpoint := screenB599700Rows09856_09888++screenB599700Rows09888_09920
theorem screenB599700Block09856_09920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09856 screenB599700Boundary09920 screenB599700Rows09856_09920 :=
  screenB599700Block09856_09888.append screenB599700Block09888_09920

def screenB599700Rows09920_09984 : List CellEndpoint := screenB599700Rows09920_09952++screenB599700Rows09952_09984
theorem screenB599700Block09920_09984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09920 screenB599700Boundary09984 screenB599700Rows09920_09984 :=
  screenB599700Block09920_09952.append screenB599700Block09952_09984

def screenB599700Rows09856_09984 : List CellEndpoint := screenB599700Rows09856_09920++screenB599700Rows09920_09984
theorem screenB599700Block09856_09984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09856 screenB599700Boundary09984 screenB599700Rows09856_09984 :=
  screenB599700Block09856_09920.append screenB599700Block09920_09984

def screenB599700Rows09728_09984 : List CellEndpoint := screenB599700Rows09728_09856++screenB599700Rows09856_09984
theorem screenB599700Block09728_09984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09728 screenB599700Boundary09984 screenB599700Rows09728_09984 :=
  screenB599700Block09728_09856.append screenB599700Block09856_09984

def screenB599700Rows09984_10048 : List CellEndpoint := screenB599700Rows09984_10016++screenB599700Rows10016_10048
theorem screenB599700Block09984_10048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09984 screenB599700Boundary10048 screenB599700Rows09984_10048 :=
  screenB599700Block09984_10016.append screenB599700Block10016_10048

def screenB599700Rows10048_10112 : List CellEndpoint := screenB599700Rows10048_10080++screenB599700Rows10080_10112
theorem screenB599700Block10048_10112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10048 screenB599700Boundary10112 screenB599700Rows10048_10112 :=
  screenB599700Block10048_10080.append screenB599700Block10080_10112

def screenB599700Rows09984_10112 : List CellEndpoint := screenB599700Rows09984_10048++screenB599700Rows10048_10112
theorem screenB599700Block09984_10112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09984 screenB599700Boundary10112 screenB599700Rows09984_10112 :=
  screenB599700Block09984_10048.append screenB599700Block10048_10112

def screenB599700Rows10112_10176 : List CellEndpoint := screenB599700Rows10112_10144++screenB599700Rows10144_10176
theorem screenB599700Block10112_10176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10112 screenB599700Boundary10176 screenB599700Rows10112_10176 :=
  screenB599700Block10112_10144.append screenB599700Block10144_10176

def screenB599700Rows10176_10240 : List CellEndpoint := screenB599700Rows10176_10208++screenB599700Rows10208_10240
theorem screenB599700Block10176_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10176 screenB599700Boundary10240 screenB599700Rows10176_10240 :=
  screenB599700Block10176_10208.append screenB599700Block10208_10240

def screenB599700Rows10112_10240 : List CellEndpoint := screenB599700Rows10112_10176++screenB599700Rows10176_10240
theorem screenB599700Block10112_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10112 screenB599700Boundary10240 screenB599700Rows10112_10240 :=
  screenB599700Block10112_10176.append screenB599700Block10176_10240

def screenB599700Rows09984_10240 : List CellEndpoint := screenB599700Rows09984_10112++screenB599700Rows10112_10240
theorem screenB599700Block09984_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09984 screenB599700Boundary10240 screenB599700Rows09984_10240 :=
  screenB599700Block09984_10112.append screenB599700Block10112_10240

def screenB599700Rows09728_10240 : List CellEndpoint := screenB599700Rows09728_09984++screenB599700Rows09984_10240
theorem screenB599700Block09728_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09728 screenB599700Boundary10240 screenB599700Rows09728_10240 :=
  screenB599700Block09728_09984.append screenB599700Block09984_10240

def screenB599700Rows09216_10240 : List CellEndpoint := screenB599700Rows09216_09728++screenB599700Rows09728_10240
theorem screenB599700Block09216_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09216 screenB599700Boundary10240 screenB599700Rows09216_10240 :=
  screenB599700Block09216_09728.append screenB599700Block09728_10240

end V8.RealModel.ScreenGrid
