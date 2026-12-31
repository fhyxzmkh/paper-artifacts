import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows12288_12320 : List CellEndpoint := [
  ⟨3632690,3910749⟩,
  ⟨3632647,3910710⟩,
  ⟨3632604,3910670⟩,
  ⟨3632560,3910631⟩,
  ⟨3632517,3910592⟩,
  ⟨3632474,3910552⟩,
  ⟨3632430,3910513⟩,
  ⟨3632387,3910474⟩,
  ⟨3632344,3910434⟩,
  ⟨3632301,3910395⟩,
  ⟨3632257,3910356⟩,
  ⟨3632214,3910317⟩,
  ⟨3632171,3910277⟩,
  ⟨3632128,3910238⟩,
  ⟨3632084,3910199⟩,
  ⟨3632041,3910160⟩,
  ⟨3631998,3910120⟩,
  ⟨3631955,3910081⟩,
  ⟨3631911,3910042⟩,
  ⟨3631868,3910002⟩,
  ⟨3631825,3909963⟩,
  ⟨3631782,3909924⟩,
  ⟨3631738,3909885⟩,
  ⟨3631695,3909845⟩,
  ⟨3631652,3909806⟩,
  ⟨3631609,3909767⟩,
  ⟨3631565,3909728⟩,
  ⟨3631522,3909689⟩,
  ⟨3631479,3909649⟩,
  ⟨3631436,3909610⟩,
  ⟨3631393,3909571⟩,
  ⟨3631349,3909532⟩
]

theorem screenB541500Block12288_12320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary12320 screenB541500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12288 screenB541500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12320_12352 : List CellEndpoint := [
  ⟨3631306,3909492⟩,
  ⟨3631263,3909453⟩,
  ⟨3631220,3909414⟩,
  ⟨3631177,3909375⟩,
  ⟨3631133,3909336⟩,
  ⟨3631090,3909296⟩,
  ⟨3631047,3909257⟩,
  ⟨3631004,3909218⟩,
  ⟨3630961,3909179⟩,
  ⟨3630917,3909140⟩,
  ⟨3630874,3909100⟩,
  ⟨3630831,3909061⟩,
  ⟨3630788,3909022⟩,
  ⟨3630745,3908983⟩,
  ⟨3630701,3908944⟩,
  ⟨3630658,3908904⟩,
  ⟨3630615,3908865⟩,
  ⟨3630572,3908826⟩,
  ⟨3630529,3908787⟩,
  ⟨3630486,3908748⟩,
  ⟨3630442,3908709⟩,
  ⟨3630399,3908669⟩,
  ⟨3630356,3908630⟩,
  ⟨3630313,3908591⟩,
  ⟨3630270,3908552⟩,
  ⟨3630227,3908513⟩,
  ⟨3630184,3908474⟩,
  ⟨3630140,3908435⟩,
  ⟨3630097,3908395⟩,
  ⟨3630054,3908356⟩,
  ⟨3630011,3908317⟩,
  ⟨3629968,3908278⟩
]

theorem screenB541500Block12320_12352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12320 screenB541500Boundary12352 screenB541500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12320 screenB541500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12352_12384 : List CellEndpoint := [
  ⟨3629925,3908239⟩,
  ⟨3629882,3908200⟩,
  ⟨3629839,3908161⟩,
  ⟨3629796,3908122⟩,
  ⟨3629752,3908082⟩,
  ⟨3629709,3908043⟩,
  ⟨3629666,3908004⟩,
  ⟨3629623,3907965⟩,
  ⟨3629580,3907926⟩,
  ⟨3629537,3907887⟩,
  ⟨3629494,3907848⟩,
  ⟨3629451,3907809⟩,
  ⟨3629408,3907770⟩,
  ⟨3629365,3907730⟩,
  ⟨3629321,3907691⟩,
  ⟨3629278,3907652⟩,
  ⟨3629235,3907613⟩,
  ⟨3629192,3907574⟩,
  ⟨3629149,3907535⟩,
  ⟨3629106,3907496⟩,
  ⟨3629063,3907457⟩,
  ⟨3629020,3907418⟩,
  ⟨3628977,3907379⟩,
  ⟨3628934,3907340⟩,
  ⟨3628891,3907301⟩,
  ⟨3628848,3907262⟩,
  ⟨3628805,3907223⟩,
  ⟨3628762,3907183⟩,
  ⟨3628719,3907144⟩,
  ⟨3628676,3907105⟩,
  ⟨3628632,3907066⟩,
  ⟨3628589,3907027⟩
]

theorem screenB541500Block12352_12384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12352 screenB541500Boundary12384 screenB541500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12352 screenB541500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12384_12416 : List CellEndpoint := [
  ⟨3628546,3906988⟩,
  ⟨3628503,3906949⟩,
  ⟨3628460,3906910⟩,
  ⟨3628417,3906871⟩,
  ⟨3628374,3906832⟩,
  ⟨3628331,3906793⟩,
  ⟨3628288,3906754⟩,
  ⟨3628245,3906715⟩,
  ⟨3628202,3906676⟩,
  ⟨3628159,3906637⟩,
  ⟨3628116,3906598⟩,
  ⟨3628073,3906559⟩,
  ⟨3628030,3906520⟩,
  ⟨3627987,3906481⟩,
  ⟨3627944,3906442⟩,
  ⟨3627901,3906403⟩,
  ⟨3627858,3906364⟩,
  ⟨3627815,3906325⟩,
  ⟨3627772,3906286⟩,
  ⟨3627729,3906247⟩,
  ⟨3627686,3906208⟩,
  ⟨3627643,3906169⟩,
  ⟨3627600,3906130⟩,
  ⟨3627557,3906091⟩,
  ⟨3627514,3906052⟩,
  ⟨3627471,3906013⟩,
  ⟨3627429,3905974⟩,
  ⟨3627386,3905935⟩,
  ⟨3627343,3905896⟩,
  ⟨3627300,3905857⟩,
  ⟨3627257,3905818⟩,
  ⟨3627214,3905779⟩
]

theorem screenB541500Block12384_12416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12384 screenB541500Boundary12416 screenB541500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12384 screenB541500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12416_12448 : List CellEndpoint := [
  ⟨3627171,3905740⟩,
  ⟨3627128,3905702⟩,
  ⟨3627085,3905663⟩,
  ⟨3627042,3905624⟩,
  ⟨3626999,3905585⟩,
  ⟨3626956,3905546⟩,
  ⟨3626913,3905507⟩,
  ⟨3626870,3905468⟩,
  ⟨3626827,3905429⟩,
  ⟨3626784,3905390⟩,
  ⟨3626742,3905351⟩,
  ⟨3626699,3905312⟩,
  ⟨3626656,3905273⟩,
  ⟨3626613,3905234⟩,
  ⟨3626570,3905195⟩,
  ⟨3626527,3905157⟩,
  ⟨3626484,3905118⟩,
  ⟨3626441,3905079⟩,
  ⟨3626398,3905040⟩,
  ⟨3626355,3905001⟩,
  ⟨3626313,3904962⟩,
  ⟨3626270,3904923⟩,
  ⟨3626227,3904884⟩,
  ⟨3626184,3904845⟩,
  ⟨3626141,3904807⟩,
  ⟨3626098,3904768⟩,
  ⟨3626055,3904729⟩,
  ⟨3626012,3904690⟩,
  ⟨3625970,3904651⟩,
  ⟨3625927,3904612⟩,
  ⟨3625884,3904573⟩,
  ⟨3625841,3904534⟩
]

theorem screenB541500Block12416_12448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12416 screenB541500Boundary12448 screenB541500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12416 screenB541500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12448_12480 : List CellEndpoint := [
  ⟨3625798,3904496⟩,
  ⟨3625755,3904457⟩,
  ⟨3625712,3904418⟩,
  ⟨3625670,3904379⟩,
  ⟨3625627,3904340⟩,
  ⟨3625584,3904301⟩,
  ⟨3625541,3904262⟩,
  ⟨3625498,3904224⟩,
  ⟨3625455,3904185⟩,
  ⟨3625412,3904146⟩,
  ⟨3625370,3904107⟩,
  ⟨3625327,3904068⟩,
  ⟨3625284,3904029⟩,
  ⟨3625241,3903991⟩,
  ⟨3625198,3903952⟩,
  ⟨3625156,3903913⟩,
  ⟨3625113,3903874⟩,
  ⟨3625070,3903835⟩,
  ⟨3625027,3903797⟩,
  ⟨3624984,3903758⟩,
  ⟨3624942,3903719⟩,
  ⟨3624899,3903680⟩,
  ⟨3624856,3903641⟩,
  ⟨3624813,3903603⟩,
  ⟨3624770,3903564⟩,
  ⟨3624728,3903525⟩,
  ⟨3624685,3903486⟩,
  ⟨3624642,3903447⟩,
  ⟨3624599,3903409⟩,
  ⟨3624556,3903370⟩,
  ⟨3624514,3903331⟩,
  ⟨3624471,3903292⟩
]

theorem screenB541500Block12448_12480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12448 screenB541500Boundary12480 screenB541500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12448 screenB541500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12480_12512 : List CellEndpoint := [
  ⟨3624428,3903253⟩,
  ⟨3624385,3903215⟩,
  ⟨3624343,3903176⟩,
  ⟨3624300,3903137⟩,
  ⟨3624257,3903098⟩,
  ⟨3624214,3903060⟩,
  ⟨3624172,3903021⟩,
  ⟨3624129,3902982⟩,
  ⟨3624086,3902943⟩,
  ⟨3624043,3902905⟩,
  ⟨3624001,3902866⟩,
  ⟨3623958,3902827⟩,
  ⟨3623915,3902788⟩,
  ⟨3623872,3902750⟩,
  ⟨3623830,3902711⟩,
  ⟨3623787,3902672⟩,
  ⟨3623744,3902634⟩,
  ⟨3623701,3902595⟩,
  ⟨3623659,3902556⟩,
  ⟨3623616,3902517⟩,
  ⟨3623573,3902479⟩,
  ⟨3623531,3902440⟩,
  ⟨3623488,3902401⟩,
  ⟨3623445,3902362⟩,
  ⟨3623402,3902324⟩,
  ⟨3623360,3902285⟩,
  ⟨3623317,3902246⟩,
  ⟨3623274,3902208⟩,
  ⟨3623232,3902169⟩,
  ⟨3623189,3902130⟩,
  ⟨3623146,3902092⟩,
  ⟨3623104,3902053⟩
]

theorem screenB541500Block12480_12512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12480 screenB541500Boundary12512 screenB541500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12480 screenB541500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12512_12544 : List CellEndpoint := [
  ⟨3623061,3902014⟩,
  ⟨3623018,3901976⟩,
  ⟨3622975,3901937⟩,
  ⟨3622933,3901898⟩,
  ⟨3622890,3901860⟩,
  ⟨3622847,3901821⟩,
  ⟨3622805,3901782⟩,
  ⟨3622762,3901744⟩,
  ⟨3622719,3901705⟩,
  ⟨3622677,3901666⟩,
  ⟨3622634,3901628⟩,
  ⟨3622591,3901589⟩,
  ⟨3622549,3901550⟩,
  ⟨3622506,3901512⟩,
  ⟨3622464,3901473⟩,
  ⟨3622421,3901434⟩,
  ⟨3622378,3901396⟩,
  ⟨3622336,3901357⟩,
  ⟨3622293,3901318⟩,
  ⟨3622250,3901280⟩,
  ⟨3622208,3901241⟩,
  ⟨3622165,3901203⟩,
  ⟨3622122,3901164⟩,
  ⟨3622080,3901125⟩,
  ⟨3622037,3901087⟩,
  ⟨3621995,3901048⟩,
  ⟨3621952,3901009⟩,
  ⟨3621909,3900971⟩,
  ⟨3621867,3900932⟩,
  ⟨3621824,3900894⟩,
  ⟨3621782,3900855⟩,
  ⟨3621739,3900816⟩
]

theorem screenB541500Block12512_12544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12512 screenB541500Boundary12544 screenB541500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12512 screenB541500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12544_12576 : List CellEndpoint := [
  ⟨3621696,3900778⟩,
  ⟨3621654,3900739⟩,
  ⟨3621611,3900701⟩,
  ⟨3621569,3900662⟩,
  ⟨3621526,3900623⟩,
  ⟨3621483,3900585⟩,
  ⟨3621441,3900546⟩,
  ⟨3621398,3900508⟩,
  ⟨3621356,3900469⟩,
  ⟨3621313,3900431⟩,
  ⟨3621270,3900392⟩,
  ⟨3621228,3900353⟩,
  ⟨3621185,3900315⟩,
  ⟨3621143,3900276⟩,
  ⟨3621100,3900238⟩,
  ⟨3621058,3900199⟩,
  ⟨3621015,3900161⟩,
  ⟨3620973,3900122⟩,
  ⟨3620930,3900084⟩,
  ⟨3620887,3900045⟩,
  ⟨3620845,3900006⟩,
  ⟨3620802,3899968⟩,
  ⟨3620760,3899929⟩,
  ⟨3620717,3899891⟩,
  ⟨3620675,3899852⟩,
  ⟨3620632,3899814⟩,
  ⟨3620590,3899775⟩,
  ⟨3620547,3899737⟩,
  ⟨3620505,3899698⟩,
  ⟨3620462,3899660⟩,
  ⟨3620420,3899621⟩,
  ⟨3620377,3899583⟩
]

theorem screenB541500Block12544_12576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12544 screenB541500Boundary12576 screenB541500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12544 screenB541500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12576_12608 : List CellEndpoint := [
  ⟨3620335,3899544⟩,
  ⟨3620292,3899506⟩,
  ⟨3620250,3899467⟩,
  ⟨3620207,3899429⟩,
  ⟨3620164,3899390⟩,
  ⟨3620122,3899352⟩,
  ⟨3620079,3899313⟩,
  ⟨3620037,3899275⟩,
  ⟨3619995,3899236⟩,
  ⟨3619952,3899198⟩,
  ⟨3619910,3899159⟩,
  ⟨3619867,3899121⟩,
  ⟨3619825,3899082⟩,
  ⟨3619782,3899044⟩,
  ⟨3619740,3899005⟩,
  ⟨3619697,3898967⟩,
  ⟨3619655,3898928⟩,
  ⟨3619612,3898890⟩,
  ⟨3619570,3898851⟩,
  ⟨3619527,3898813⟩,
  ⟨3619485,3898775⟩,
  ⟨3619442,3898736⟩,
  ⟨3619400,3898698⟩,
  ⟨3619357,3898659⟩,
  ⟨3619315,3898621⟩,
  ⟨3619273,3898582⟩,
  ⟨3619230,3898544⟩,
  ⟨3619188,3898505⟩,
  ⟨3619145,3898467⟩,
  ⟨3619103,3898429⟩,
  ⟨3619060,3898390⟩,
  ⟨3619018,3898352⟩
]

theorem screenB541500Block12576_12608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12576 screenB541500Boundary12608 screenB541500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12576 screenB541500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12608_12640 : List CellEndpoint := [
  ⟨3618976,3898313⟩,
  ⟨3618933,3898275⟩,
  ⟨3618891,3898236⟩,
  ⟨3618848,3898198⟩,
  ⟨3618806,3898160⟩,
  ⟨3618763,3898121⟩,
  ⟨3618721,3898083⟩,
  ⟨3618679,3898044⟩,
  ⟨3618636,3898006⟩,
  ⟨3618594,3897968⟩,
  ⟨3618551,3897929⟩,
  ⟨3618509,3897891⟩,
  ⟨3618467,3897852⟩,
  ⟨3618424,3897814⟩,
  ⟨3618382,3897776⟩,
  ⟨3618340,3897737⟩,
  ⟨3618297,3897699⟩,
  ⟨3618255,3897661⟩,
  ⟨3618212,3897622⟩,
  ⟨3618170,3897584⟩,
  ⟨3618128,3897545⟩,
  ⟨3618085,3897507⟩,
  ⟨3618043,3897469⟩,
  ⟨3618001,3897430⟩,
  ⟨3617958,3897392⟩,
  ⟨3617916,3897354⟩,
  ⟨3617873,3897315⟩,
  ⟨3617831,3897277⟩,
  ⟨3617789,3897239⟩,
  ⟨3617746,3897200⟩,
  ⟨3617704,3897162⟩,
  ⟨3617662,3897124⟩
]

theorem screenB541500Block12608_12640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12608 screenB541500Boundary12640 screenB541500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12608 screenB541500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12640_12672 : List CellEndpoint := [
  ⟨3617619,3897085⟩,
  ⟨3617577,3897047⟩,
  ⟨3617535,3897009⟩,
  ⟨3617492,3896970⟩,
  ⟨3617450,3896932⟩,
  ⟨3617408,3896894⟩,
  ⟨3617365,3896855⟩,
  ⟨3617323,3896817⟩,
  ⟨3617281,3896779⟩,
  ⟨3617238,3896740⟩,
  ⟨3617196,3896702⟩,
  ⟨3617154,3896664⟩,
  ⟨3617111,3896625⟩,
  ⟨3617069,3896587⟩,
  ⟨3617027,3896549⟩,
  ⟨3616985,3896511⟩,
  ⟨3616942,3896472⟩,
  ⟨3616900,3896434⟩,
  ⟨3616858,3896396⟩,
  ⟨3616815,3896357⟩,
  ⟨3616773,3896319⟩,
  ⟨3616731,3896281⟩,
  ⟨3616688,3896243⟩,
  ⟨3616646,3896204⟩,
  ⟨3616604,3896166⟩,
  ⟨3616562,3896128⟩,
  ⟨3616519,3896089⟩,
  ⟨3616477,3896051⟩,
  ⟨3616435,3896013⟩,
  ⟨3616393,3895975⟩,
  ⟨3616350,3895936⟩,
  ⟨3616308,3895898⟩
]

theorem screenB541500Block12640_12672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12640 screenB541500Boundary12672 screenB541500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12640 screenB541500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12672_12704 : List CellEndpoint := [
  ⟨3616266,3895860⟩,
  ⟨3616223,3895822⟩,
  ⟨3616181,3895783⟩,
  ⟨3616139,3895745⟩,
  ⟨3616097,3895707⟩,
  ⟨3616054,3895669⟩,
  ⟨3616012,3895630⟩,
  ⟨3615970,3895592⟩,
  ⟨3615928,3895554⟩,
  ⟨3615885,3895516⟩,
  ⟨3615843,3895478⟩,
  ⟨3615801,3895439⟩,
  ⟨3615759,3895401⟩,
  ⟨3615717,3895363⟩,
  ⟨3615674,3895325⟩,
  ⟨3615632,3895287⟩,
  ⟨3615590,3895248⟩,
  ⟨3615548,3895210⟩,
  ⟨3615505,3895172⟩,
  ⟨3615463,3895134⟩,
  ⟨3615421,3895096⟩,
  ⟨3615379,3895057⟩,
  ⟨3615337,3895019⟩,
  ⟨3615294,3894981⟩,
  ⟨3615252,3894943⟩,
  ⟨3615210,3894905⟩,
  ⟨3615168,3894866⟩,
  ⟨3615126,3894828⟩,
  ⟨3615083,3894790⟩,
  ⟨3615041,3894752⟩,
  ⟨3614999,3894714⟩,
  ⟨3614957,3894676⟩
]

theorem screenB541500Block12672_12704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12672 screenB541500Boundary12704 screenB541500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12672 screenB541500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12704_12736 : List CellEndpoint := [
  ⟨3614915,3894637⟩,
  ⟨3614873,3894599⟩,
  ⟨3614830,3894561⟩,
  ⟨3614788,3894523⟩,
  ⟨3614746,3894485⟩,
  ⟨3614704,3894447⟩,
  ⟨3614662,3894408⟩,
  ⟨3614620,3894370⟩,
  ⟨3614577,3894332⟩,
  ⟨3614535,3894294⟩,
  ⟨3614493,3894256⟩,
  ⟨3614451,3894218⟩,
  ⟨3614409,3894180⟩,
  ⟨3614367,3894141⟩,
  ⟨3614325,3894103⟩,
  ⟨3614282,3894065⟩,
  ⟨3614240,3894027⟩,
  ⟨3614198,3893989⟩,
  ⟨3614156,3893951⟩,
  ⟨3614114,3893913⟩,
  ⟨3614072,3893875⟩,
  ⟨3614030,3893837⟩,
  ⟨3613988,3893798⟩,
  ⟨3613945,3893760⟩,
  ⟨3613903,3893722⟩,
  ⟨3613861,3893684⟩,
  ⟨3613819,3893646⟩,
  ⟨3613777,3893608⟩,
  ⟨3613735,3893570⟩,
  ⟨3613693,3893532⟩,
  ⟨3613651,3893494⟩,
  ⟨3613609,3893456⟩
]

theorem screenB541500Block12704_12736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12704 screenB541500Boundary12736 screenB541500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12704 screenB541500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12736_12768 : List CellEndpoint := [
  ⟨3613566,3893418⟩,
  ⟨3613524,3893379⟩,
  ⟨3613482,3893341⟩,
  ⟨3613440,3893303⟩,
  ⟨3613398,3893265⟩,
  ⟨3613356,3893227⟩,
  ⟨3613314,3893189⟩,
  ⟨3613272,3893151⟩,
  ⟨3613230,3893113⟩,
  ⟨3613188,3893075⟩,
  ⟨3613146,3893037⟩,
  ⟨3613104,3892999⟩,
  ⟨3613062,3892961⟩,
  ⟨3613020,3892923⟩,
  ⟨3612978,3892885⟩,
  ⟨3612935,3892847⟩,
  ⟨3612893,3892809⟩,
  ⟨3612851,3892771⟩,
  ⟨3612809,3892733⟩,
  ⟨3612767,3892695⟩,
  ⟨3612725,3892657⟩,
  ⟨3612683,3892618⟩,
  ⟨3612641,3892580⟩,
  ⟨3612599,3892542⟩,
  ⟨3612557,3892504⟩,
  ⟨3612515,3892466⟩,
  ⟨3612473,3892428⟩,
  ⟨3612431,3892390⟩,
  ⟨3612389,3892352⟩,
  ⟨3612347,3892314⟩,
  ⟨3612305,3892276⟩,
  ⟨3612263,3892238⟩
]

theorem screenB541500Block12736_12768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12736 screenB541500Boundary12768 screenB541500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12736 screenB541500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12768_12800 : List CellEndpoint := [
  ⟨3612221,3892200⟩,
  ⟨3612179,3892162⟩,
  ⟨3612137,3892124⟩,
  ⟨3612095,3892086⟩,
  ⟨3612053,3892048⟩,
  ⟨3612011,3892010⟩,
  ⟨3611969,3891972⟩,
  ⟨3611927,3891935⟩,
  ⟨3611885,3891897⟩,
  ⟨3611843,3891859⟩,
  ⟨3611801,3891821⟩,
  ⟨3611759,3891783⟩,
  ⟨3611717,3891745⟩,
  ⟨3611675,3891707⟩,
  ⟨3611633,3891669⟩,
  ⟨3611591,3891631⟩,
  ⟨3611549,3891593⟩,
  ⟨3611507,3891555⟩,
  ⟨3611466,3891517⟩,
  ⟨3611424,3891479⟩,
  ⟨3611382,3891441⟩,
  ⟨3611340,3891403⟩,
  ⟨3611298,3891365⟩,
  ⟨3611256,3891327⟩,
  ⟨3611214,3891289⟩,
  ⟨3611172,3891251⟩,
  ⟨3611130,3891213⟩,
  ⟨3611088,3891176⟩,
  ⟨3611046,3891138⟩,
  ⟨3611004,3891100⟩,
  ⟨3610962,3891062⟩,
  ⟨3610920,3891024⟩
]

theorem screenB541500Block12768_12800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12768 screenB541500Boundary12800 screenB541500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12768 screenB541500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12800_12832 : List CellEndpoint := [
  ⟨3610878,3890986⟩,
  ⟨3610836,3890948⟩,
  ⟨3610794,3890910⟩,
  ⟨3610752,3890872⟩,
  ⟨3610711,3890834⟩,
  ⟨3610669,3890796⟩,
  ⟨3610627,3890759⟩,
  ⟨3610585,3890721⟩,
  ⟨3610543,3890683⟩,
  ⟨3610501,3890645⟩,
  ⟨3610459,3890607⟩,
  ⟨3610417,3890569⟩,
  ⟨3610375,3890531⟩,
  ⟨3610333,3890493⟩,
  ⟨3610291,3890456⟩,
  ⟨3610250,3890418⟩,
  ⟨3610208,3890380⟩,
  ⟨3610166,3890342⟩,
  ⟨3610124,3890304⟩,
  ⟨3610082,3890266⟩,
  ⟨3610040,3890228⟩,
  ⟨3609998,3890190⟩,
  ⟨3609956,3890153⟩,
  ⟨3609915,3890115⟩,
  ⟨3609873,3890077⟩,
  ⟨3609831,3890039⟩,
  ⟨3609789,3890001⟩,
  ⟨3609747,3889963⟩,
  ⟨3609705,3889926⟩,
  ⟨3609663,3889888⟩,
  ⟨3609621,3889850⟩,
  ⟨3609580,3889812⟩
]

theorem screenB541500Block12800_12832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12800 screenB541500Boundary12832 screenB541500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12800 screenB541500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12832_12864 : List CellEndpoint := [
  ⟨3609538,3889774⟩,
  ⟨3609496,3889736⟩,
  ⟨3609454,3889699⟩,
  ⟨3609412,3889661⟩,
  ⟨3609370,3889623⟩,
  ⟨3609329,3889585⟩,
  ⟨3609287,3889547⟩,
  ⟨3609245,3889510⟩,
  ⟨3609203,3889472⟩,
  ⟨3609161,3889434⟩,
  ⟨3609119,3889396⟩,
  ⟨3609078,3889358⟩,
  ⟨3609036,3889321⟩,
  ⟨3608994,3889283⟩,
  ⟨3608952,3889245⟩,
  ⟨3608910,3889207⟩,
  ⟨3608869,3889169⟩,
  ⟨3608827,3889132⟩,
  ⟨3608785,3889094⟩,
  ⟨3608743,3889056⟩,
  ⟨3608701,3889018⟩,
  ⟨3608660,3888981⟩,
  ⟨3608618,3888943⟩,
  ⟨3608576,3888905⟩,
  ⟨3608534,3888867⟩,
  ⟨3608492,3888829⟩,
  ⟨3608451,3888792⟩,
  ⟨3608409,3888754⟩,
  ⟨3608367,3888716⟩,
  ⟨3608325,3888678⟩,
  ⟨3608284,3888641⟩,
  ⟨3608242,3888603⟩
]

theorem screenB541500Block12832_12864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12832 screenB541500Boundary12864 screenB541500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12832 screenB541500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12864_12896 : List CellEndpoint := [
  ⟨3608200,3888565⟩,
  ⟨3608158,3888527⟩,
  ⟨3608117,3888490⟩,
  ⟨3608075,3888452⟩,
  ⟨3608033,3888414⟩,
  ⟨3607991,3888377⟩,
  ⟨3607950,3888339⟩,
  ⟨3607908,3888301⟩,
  ⟨3607866,3888263⟩,
  ⟨3607824,3888226⟩,
  ⟨3607783,3888188⟩,
  ⟨3607741,3888150⟩,
  ⟨3607699,3888113⟩,
  ⟨3607657,3888075⟩,
  ⟨3607616,3888037⟩,
  ⟨3607574,3887999⟩,
  ⟨3607532,3887962⟩,
  ⟨3607491,3887924⟩,
  ⟨3607449,3887886⟩,
  ⟨3607407,3887849⟩,
  ⟨3607365,3887811⟩,
  ⟨3607324,3887773⟩,
  ⟨3607282,3887736⟩,
  ⟨3607240,3887698⟩,
  ⟨3607199,3887660⟩,
  ⟨3607157,3887623⟩,
  ⟨3607115,3887585⟩,
  ⟨3607074,3887547⟩,
  ⟨3607032,3887510⟩,
  ⟨3606990,3887472⟩,
  ⟨3606949,3887434⟩,
  ⟨3606907,3887397⟩
]

theorem screenB541500Block12864_12896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12864 screenB541500Boundary12896 screenB541500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12864 screenB541500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12896_12928 : List CellEndpoint := [
  ⟨3606865,3887359⟩,
  ⟨3606824,3887321⟩,
  ⟨3606782,3887284⟩,
  ⟨3606740,3887246⟩,
  ⟨3606699,3887208⟩,
  ⟨3606657,3887171⟩,
  ⟨3606615,3887133⟩,
  ⟨3606574,3887095⟩,
  ⟨3606532,3887058⟩,
  ⟨3606490,3887020⟩,
  ⟨3606449,3886982⟩,
  ⟨3606407,3886945⟩,
  ⟨3606365,3886907⟩,
  ⟨3606324,3886870⟩,
  ⟨3606282,3886832⟩,
  ⟨3606240,3886794⟩,
  ⟨3606199,3886757⟩,
  ⟨3606157,3886719⟩,
  ⟨3606116,3886681⟩,
  ⟨3606074,3886644⟩,
  ⟨3606032,3886606⟩,
  ⟨3605991,3886569⟩,
  ⟨3605949,3886531⟩,
  ⟨3605907,3886493⟩,
  ⟨3605866,3886456⟩,
  ⟨3605824,3886418⟩,
  ⟨3605783,3886381⟩,
  ⟨3605741,3886343⟩,
  ⟨3605699,3886305⟩,
  ⟨3605658,3886268⟩,
  ⟨3605616,3886230⟩,
  ⟨3605574,3886193⟩
]

theorem screenB541500Block12896_12928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12896 screenB541500Boundary12928 screenB541500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12896 screenB541500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12928_12960 : List CellEndpoint := [
  ⟨3605533,3886155⟩,
  ⟨3605491,3886118⟩,
  ⟨3605450,3886080⟩,
  ⟨3605408,3886042⟩,
  ⟨3605367,3886005⟩,
  ⟨3605325,3885967⟩,
  ⟨3605283,3885930⟩,
  ⟨3605242,3885892⟩,
  ⟨3605200,3885855⟩,
  ⟨3605159,3885817⟩,
  ⟨3605117,3885780⟩,
  ⟨3605075,3885742⟩,
  ⟨3605034,3885704⟩,
  ⟨3604992,3885667⟩,
  ⟨3604951,3885629⟩,
  ⟨3604909,3885592⟩,
  ⟨3604868,3885554⟩,
  ⟨3604826,3885517⟩,
  ⟨3604785,3885479⟩,
  ⟨3604743,3885442⟩,
  ⟨3604701,3885404⟩,
  ⟨3604660,3885367⟩,
  ⟨3604618,3885329⟩,
  ⟨3604577,3885292⟩,
  ⟨3604535,3885254⟩,
  ⟨3604494,3885217⟩,
  ⟨3604452,3885179⟩,
  ⟨3604411,3885142⟩,
  ⟨3604369,3885104⟩,
  ⟨3604328,3885067⟩,
  ⟨3604286,3885029⟩,
  ⟨3604245,3884992⟩
]

theorem screenB541500Block12928_12960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12928 screenB541500Boundary12960 screenB541500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12928 screenB541500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12960_12992 : List CellEndpoint := [
  ⟨3604203,3884954⟩,
  ⟨3604161,3884917⟩,
  ⟨3604120,3884879⟩,
  ⟨3604078,3884842⟩,
  ⟨3604037,3884804⟩,
  ⟨3603995,3884767⟩,
  ⟨3603954,3884729⟩,
  ⟨3603912,3884692⟩,
  ⟨3603871,3884654⟩,
  ⟨3603829,3884617⟩,
  ⟨3603788,3884579⟩,
  ⟨3603746,3884542⟩,
  ⟨3603705,3884504⟩,
  ⟨3603663,3884467⟩,
  ⟨3603622,3884429⟩,
  ⟨3603580,3884392⟩,
  ⟨3603539,3884355⟩,
  ⟨3603498,3884317⟩,
  ⟨3603456,3884280⟩,
  ⟨3603415,3884242⟩,
  ⟨3603373,3884205⟩,
  ⟨3603332,3884167⟩,
  ⟨3603290,3884130⟩,
  ⟨3603249,3884092⟩,
  ⟨3603207,3884055⟩,
  ⟨3603166,3884018⟩,
  ⟨3603124,3883980⟩,
  ⟨3603083,3883943⟩,
  ⟨3603041,3883905⟩,
  ⟨3603000,3883868⟩,
  ⟨3602959,3883830⟩,
  ⟨3602917,3883793⟩
]

theorem screenB541500Block12960_12992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12960 screenB541500Boundary12992 screenB541500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12960 screenB541500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12992_13024 : List CellEndpoint := [
  ⟨3602876,3883756⟩,
  ⟨3602834,3883718⟩,
  ⟨3602793,3883681⟩,
  ⟨3602751,3883643⟩,
  ⟨3602710,3883606⟩,
  ⟨3602669,3883569⟩,
  ⟨3602627,3883531⟩,
  ⟨3602586,3883494⟩,
  ⟨3602544,3883456⟩,
  ⟨3602503,3883419⟩,
  ⟨3602461,3883382⟩,
  ⟨3602420,3883344⟩,
  ⟨3602379,3883307⟩,
  ⟨3602337,3883269⟩,
  ⟨3602296,3883232⟩,
  ⟨3602254,3883195⟩,
  ⟨3602213,3883157⟩,
  ⟨3602172,3883120⟩,
  ⟨3602130,3883083⟩,
  ⟨3602089,3883045⟩,
  ⟨3602047,3883008⟩,
  ⟨3602006,3882971⟩,
  ⟨3601965,3882933⟩,
  ⟨3601923,3882896⟩,
  ⟨3601882,3882858⟩,
  ⟨3601841,3882821⟩,
  ⟨3601799,3882784⟩,
  ⟨3601758,3882746⟩,
  ⟨3601716,3882709⟩,
  ⟨3601675,3882672⟩,
  ⟨3601634,3882634⟩,
  ⟨3601592,3882597⟩
]

theorem screenB541500Block12992_13024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12992 screenB541500Boundary13024 screenB541500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12992 screenB541500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13024_13056 : List CellEndpoint := [
  ⟨3601551,3882560⟩,
  ⟨3601510,3882522⟩,
  ⟨3601468,3882485⟩,
  ⟨3601427,3882448⟩,
  ⟨3601386,3882410⟩,
  ⟨3601344,3882373⟩,
  ⟨3601303,3882336⟩,
  ⟨3601262,3882299⟩,
  ⟨3601220,3882261⟩,
  ⟨3601179,3882224⟩,
  ⟨3601138,3882187⟩,
  ⟨3601096,3882149⟩,
  ⟨3601055,3882112⟩,
  ⟨3601014,3882075⟩,
  ⟨3600972,3882037⟩,
  ⟨3600931,3882000⟩,
  ⟨3600890,3881963⟩,
  ⟨3600848,3881926⟩,
  ⟨3600807,3881888⟩,
  ⟨3600766,3881851⟩,
  ⟨3600724,3881814⟩,
  ⟨3600683,3881776⟩,
  ⟨3600642,3881739⟩,
  ⟨3600601,3881702⟩,
  ⟨3600559,3881665⟩,
  ⟨3600518,3881627⟩,
  ⟨3600477,3881590⟩,
  ⟨3600435,3881553⟩,
  ⟨3600394,3881516⟩,
  ⟨3600353,3881478⟩,
  ⟨3600312,3881441⟩,
  ⟨3600270,3881404⟩
]

theorem screenB541500Block13024_13056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13024 screenB541500Boundary13056 screenB541500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13024 screenB541500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13056_13088 : List CellEndpoint := [
  ⟨3600229,3881367⟩,
  ⟨3600188,3881329⟩,
  ⟨3600146,3881292⟩,
  ⟨3600105,3881255⟩,
  ⟨3600064,3881218⟩,
  ⟨3600023,3881180⟩,
  ⟨3599981,3881143⟩,
  ⟨3599940,3881106⟩,
  ⟨3599899,3881069⟩,
  ⟨3599858,3881031⟩,
  ⟨3599816,3880994⟩,
  ⟨3599775,3880957⟩,
  ⟨3599734,3880920⟩,
  ⟨3599693,3880883⟩,
  ⟨3599651,3880845⟩,
  ⟨3599610,3880808⟩,
  ⟨3599569,3880771⟩,
  ⟨3599528,3880734⟩,
  ⟨3599486,3880697⟩,
  ⟨3599445,3880659⟩,
  ⟨3599404,3880622⟩,
  ⟨3599363,3880585⟩,
  ⟨3599321,3880548⟩,
  ⟨3599280,3880511⟩,
  ⟨3599239,3880473⟩,
  ⟨3599198,3880436⟩,
  ⟨3599157,3880399⟩,
  ⟨3599115,3880362⟩,
  ⟨3599074,3880325⟩,
  ⟨3599033,3880287⟩,
  ⟨3598992,3880250⟩,
  ⟨3598951,3880213⟩
]

theorem screenB541500Block13056_13088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13056 screenB541500Boundary13088 screenB541500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13056 screenB541500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13088_13120 : List CellEndpoint := [
  ⟨3598909,3880176⟩,
  ⟨3598868,3880139⟩,
  ⟨3598827,3880102⟩,
  ⟨3598786,3880064⟩,
  ⟨3598745,3880027⟩,
  ⟨3598703,3879990⟩,
  ⟨3598662,3879953⟩,
  ⟨3598621,3879916⟩,
  ⟨3598580,3879879⟩,
  ⟨3598539,3879842⟩,
  ⟨3598498,3879804⟩,
  ⟨3598456,3879767⟩,
  ⟨3598415,3879730⟩,
  ⟨3598374,3879693⟩,
  ⟨3598333,3879656⟩,
  ⟨3598292,3879619⟩,
  ⟨3598251,3879582⟩,
  ⟨3598209,3879544⟩,
  ⟨3598168,3879507⟩,
  ⟨3598127,3879470⟩,
  ⟨3598086,3879433⟩,
  ⟨3598045,3879396⟩,
  ⟨3598004,3879359⟩,
  ⟨3597963,3879322⟩,
  ⟨3597921,3879285⟩,
  ⟨3597880,3879248⟩,
  ⟨3597839,3879210⟩,
  ⟨3597798,3879173⟩,
  ⟨3597757,3879136⟩,
  ⟨3597716,3879099⟩,
  ⟨3597675,3879062⟩,
  ⟨3597633,3879025⟩
]

theorem screenB541500Block13088_13120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13088 screenB541500Boundary13120 screenB541500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13088 screenB541500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13120_13152 : List CellEndpoint := [
  ⟨3597592,3878988⟩,
  ⟨3597551,3878951⟩,
  ⟨3597510,3878914⟩,
  ⟨3597469,3878877⟩,
  ⟨3597428,3878840⟩,
  ⟨3597387,3878802⟩,
  ⟨3597346,3878765⟩,
  ⟨3597305,3878728⟩,
  ⟨3597263,3878691⟩,
  ⟨3597222,3878654⟩,
  ⟨3597181,3878617⟩,
  ⟨3597140,3878580⟩,
  ⟨3597099,3878543⟩,
  ⟨3597058,3878506⟩,
  ⟨3597017,3878469⟩,
  ⟨3596976,3878432⟩,
  ⟨3596935,3878395⟩,
  ⟨3596894,3878358⟩,
  ⟨3596853,3878321⟩,
  ⟨3596812,3878284⟩,
  ⟨3596770,3878247⟩,
  ⟨3596729,3878210⟩,
  ⟨3596688,3878173⟩,
  ⟨3596647,3878136⟩,
  ⟨3596606,3878099⟩,
  ⟨3596565,3878061⟩,
  ⟨3596524,3878024⟩,
  ⟨3596483,3877987⟩,
  ⟨3596442,3877950⟩,
  ⟨3596401,3877913⟩,
  ⟨3596360,3877876⟩,
  ⟨3596319,3877839⟩
]

theorem screenB541500Block13120_13152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13120 screenB541500Boundary13152 screenB541500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13120 screenB541500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13152_13184 : List CellEndpoint := [
  ⟨3596278,3877802⟩,
  ⟨3596237,3877765⟩,
  ⟨3596196,3877728⟩,
  ⟨3596155,3877691⟩,
  ⟨3596114,3877654⟩,
  ⟨3596073,3877617⟩,
  ⟨3596032,3877580⟩,
  ⟨3595991,3877543⟩,
  ⟨3595950,3877506⟩,
  ⟨3595909,3877469⟩,
  ⟨3595868,3877432⟩,
  ⟨3595827,3877395⟩,
  ⟨3595786,3877358⟩,
  ⟨3595744,3877322⟩,
  ⟨3595703,3877285⟩,
  ⟨3595662,3877248⟩,
  ⟨3595621,3877211⟩,
  ⟨3595580,3877174⟩,
  ⟨3595539,3877137⟩,
  ⟨3595498,3877100⟩,
  ⟨3595457,3877063⟩,
  ⟨3595417,3877026⟩,
  ⟨3595376,3876989⟩,
  ⟨3595335,3876952⟩,
  ⟨3595294,3876915⟩,
  ⟨3595253,3876878⟩,
  ⟨3595212,3876841⟩,
  ⟨3595171,3876804⟩,
  ⟨3595130,3876767⟩,
  ⟨3595089,3876730⟩,
  ⟨3595048,3876693⟩,
  ⟨3595007,3876656⟩
]

theorem screenB541500Block13152_13184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13152 screenB541500Boundary13184 screenB541500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13152 screenB541500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13184_13216 : List CellEndpoint := [
  ⟨3594966,3876619⟩,
  ⟨3594925,3876583⟩,
  ⟨3594884,3876546⟩,
  ⟨3594843,3876509⟩,
  ⟨3594802,3876472⟩,
  ⟨3594761,3876435⟩,
  ⟨3594720,3876398⟩,
  ⟨3594679,3876361⟩,
  ⟨3594638,3876324⟩,
  ⟨3594597,3876287⟩,
  ⟨3594556,3876250⟩,
  ⟨3594515,3876213⟩,
  ⟨3594474,3876177⟩,
  ⟨3594433,3876140⟩,
  ⟨3594393,3876103⟩,
  ⟨3594352,3876066⟩,
  ⟨3594311,3876029⟩,
  ⟨3594270,3875992⟩,
  ⟨3594229,3875955⟩,
  ⟨3594188,3875918⟩,
  ⟨3594147,3875881⟩,
  ⟨3594106,3875845⟩,
  ⟨3594065,3875808⟩,
  ⟨3594024,3875771⟩,
  ⟨3593983,3875734⟩,
  ⟨3593942,3875697⟩,
  ⟨3593902,3875660⟩,
  ⟨3593861,3875623⟩,
  ⟨3593820,3875586⟩,
  ⟨3593779,3875550⟩,
  ⟨3593738,3875513⟩,
  ⟨3593697,3875476⟩
]

theorem screenB541500Block13184_13216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13184 screenB541500Boundary13216 screenB541500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13184 screenB541500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13216_13248 : List CellEndpoint := [
  ⟨3593656,3875439⟩,
  ⟨3593615,3875402⟩,
  ⟨3593574,3875365⟩,
  ⟨3593534,3875329⟩,
  ⟨3593493,3875292⟩,
  ⟨3593452,3875255⟩,
  ⟨3593411,3875218⟩,
  ⟨3593370,3875181⟩,
  ⟨3593329,3875144⟩,
  ⟨3593288,3875108⟩,
  ⟨3593248,3875071⟩,
  ⟨3593207,3875034⟩,
  ⟨3593166,3874997⟩,
  ⟨3593125,3874960⟩,
  ⟨3593084,3874923⟩,
  ⟨3593043,3874887⟩,
  ⟨3593002,3874850⟩,
  ⟨3592962,3874813⟩,
  ⟨3592921,3874776⟩,
  ⟨3592880,3874739⟩,
  ⟨3592839,3874703⟩,
  ⟨3592798,3874666⟩,
  ⟨3592757,3874629⟩,
  ⟨3592717,3874592⟩,
  ⟨3592676,3874555⟩,
  ⟨3592635,3874519⟩,
  ⟨3592594,3874482⟩,
  ⟨3592553,3874445⟩,
  ⟨3592512,3874408⟩,
  ⟨3592472,3874372⟩,
  ⟨3592431,3874335⟩,
  ⟨3592390,3874298⟩
]

theorem screenB541500Block13216_13248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13216 screenB541500Boundary13248 screenB541500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13216 screenB541500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13248_13280 : List CellEndpoint := [
  ⟨3592349,3874261⟩,
  ⟨3592308,3874224⟩,
  ⟨3592268,3874188⟩,
  ⟨3592227,3874151⟩,
  ⟨3592186,3874114⟩,
  ⟨3592145,3874077⟩,
  ⟨3592104,3874041⟩,
  ⟨3592064,3874004⟩,
  ⟨3592023,3873967⟩,
  ⟨3591982,3873930⟩,
  ⟨3591941,3873894⟩,
  ⟨3591901,3873857⟩,
  ⟨3591860,3873820⟩,
  ⟨3591819,3873783⟩,
  ⟨3591778,3873747⟩,
  ⟨3591737,3873710⟩,
  ⟨3591697,3873673⟩,
  ⟨3591656,3873637⟩,
  ⟨3591615,3873600⟩,
  ⟨3591574,3873563⟩,
  ⟨3591534,3873526⟩,
  ⟨3591493,3873490⟩,
  ⟨3591452,3873453⟩,
  ⟨3591411,3873416⟩,
  ⟨3591371,3873380⟩,
  ⟨3591330,3873343⟩,
  ⟨3591289,3873306⟩,
  ⟨3591248,3873269⟩,
  ⟨3591208,3873233⟩,
  ⟨3591167,3873196⟩,
  ⟨3591126,3873159⟩,
  ⟨3591085,3873123⟩
]

theorem screenB541500Block13248_13280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13248 screenB541500Boundary13280 screenB541500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13248 screenB541500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13280_13312 : List CellEndpoint := [
  ⟨3591045,3873086⟩,
  ⟨3591004,3873049⟩,
  ⟨3590963,3873013⟩,
  ⟨3590923,3872976⟩,
  ⟨3590882,3872939⟩,
  ⟨3590841,3872902⟩,
  ⟨3590800,3872866⟩,
  ⟨3590760,3872829⟩,
  ⟨3590719,3872792⟩,
  ⟨3590678,3872756⟩,
  ⟨3590638,3872719⟩,
  ⟨3590597,3872682⟩,
  ⟨3590556,3872646⟩,
  ⟨3590515,3872609⟩,
  ⟨3590475,3872572⟩,
  ⟨3590434,3872536⟩,
  ⟨3590393,3872499⟩,
  ⟨3590353,3872463⟩,
  ⟨3590312,3872426⟩,
  ⟨3590271,3872389⟩,
  ⟨3590231,3872353⟩,
  ⟨3590190,3872316⟩,
  ⟨3590149,3872279⟩,
  ⟨3590109,3872243⟩,
  ⟨3590068,3872206⟩,
  ⟨3590027,3872169⟩,
  ⟨3589987,3872133⟩,
  ⟨3589946,3872096⟩,
  ⟨3589905,3872060⟩,
  ⟨3589865,3872023⟩,
  ⟨3589824,3871986⟩,
  ⟨3589783,3871950⟩
]

theorem screenB541500Block13280_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13280 screenB541500Boundary13312 screenB541500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13280 screenB541500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12288_12352 : List CellEndpoint := screenB541500Rows12288_12320++screenB541500Rows12320_12352
theorem screenB541500Block12288_12352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary12352 screenB541500Rows12288_12352 :=
  screenB541500Block12288_12320.append screenB541500Block12320_12352

def screenB541500Rows12352_12416 : List CellEndpoint := screenB541500Rows12352_12384++screenB541500Rows12384_12416
theorem screenB541500Block12352_12416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12352 screenB541500Boundary12416 screenB541500Rows12352_12416 :=
  screenB541500Block12352_12384.append screenB541500Block12384_12416

def screenB541500Rows12288_12416 : List CellEndpoint := screenB541500Rows12288_12352++screenB541500Rows12352_12416
theorem screenB541500Block12288_12416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary12416 screenB541500Rows12288_12416 :=
  screenB541500Block12288_12352.append screenB541500Block12352_12416

def screenB541500Rows12416_12480 : List CellEndpoint := screenB541500Rows12416_12448++screenB541500Rows12448_12480
theorem screenB541500Block12416_12480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12416 screenB541500Boundary12480 screenB541500Rows12416_12480 :=
  screenB541500Block12416_12448.append screenB541500Block12448_12480

def screenB541500Rows12480_12544 : List CellEndpoint := screenB541500Rows12480_12512++screenB541500Rows12512_12544
theorem screenB541500Block12480_12544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12480 screenB541500Boundary12544 screenB541500Rows12480_12544 :=
  screenB541500Block12480_12512.append screenB541500Block12512_12544

def screenB541500Rows12416_12544 : List CellEndpoint := screenB541500Rows12416_12480++screenB541500Rows12480_12544
theorem screenB541500Block12416_12544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12416 screenB541500Boundary12544 screenB541500Rows12416_12544 :=
  screenB541500Block12416_12480.append screenB541500Block12480_12544

def screenB541500Rows12288_12544 : List CellEndpoint := screenB541500Rows12288_12416++screenB541500Rows12416_12544
theorem screenB541500Block12288_12544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary12544 screenB541500Rows12288_12544 :=
  screenB541500Block12288_12416.append screenB541500Block12416_12544

def screenB541500Rows12544_12608 : List CellEndpoint := screenB541500Rows12544_12576++screenB541500Rows12576_12608
theorem screenB541500Block12544_12608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12544 screenB541500Boundary12608 screenB541500Rows12544_12608 :=
  screenB541500Block12544_12576.append screenB541500Block12576_12608

def screenB541500Rows12608_12672 : List CellEndpoint := screenB541500Rows12608_12640++screenB541500Rows12640_12672
theorem screenB541500Block12608_12672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12608 screenB541500Boundary12672 screenB541500Rows12608_12672 :=
  screenB541500Block12608_12640.append screenB541500Block12640_12672

def screenB541500Rows12544_12672 : List CellEndpoint := screenB541500Rows12544_12608++screenB541500Rows12608_12672
theorem screenB541500Block12544_12672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12544 screenB541500Boundary12672 screenB541500Rows12544_12672 :=
  screenB541500Block12544_12608.append screenB541500Block12608_12672

def screenB541500Rows12672_12736 : List CellEndpoint := screenB541500Rows12672_12704++screenB541500Rows12704_12736
theorem screenB541500Block12672_12736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12672 screenB541500Boundary12736 screenB541500Rows12672_12736 :=
  screenB541500Block12672_12704.append screenB541500Block12704_12736

def screenB541500Rows12736_12800 : List CellEndpoint := screenB541500Rows12736_12768++screenB541500Rows12768_12800
theorem screenB541500Block12736_12800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12736 screenB541500Boundary12800 screenB541500Rows12736_12800 :=
  screenB541500Block12736_12768.append screenB541500Block12768_12800

def screenB541500Rows12672_12800 : List CellEndpoint := screenB541500Rows12672_12736++screenB541500Rows12736_12800
theorem screenB541500Block12672_12800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12672 screenB541500Boundary12800 screenB541500Rows12672_12800 :=
  screenB541500Block12672_12736.append screenB541500Block12736_12800

def screenB541500Rows12544_12800 : List CellEndpoint := screenB541500Rows12544_12672++screenB541500Rows12672_12800
theorem screenB541500Block12544_12800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12544 screenB541500Boundary12800 screenB541500Rows12544_12800 :=
  screenB541500Block12544_12672.append screenB541500Block12672_12800

def screenB541500Rows12288_12800 : List CellEndpoint := screenB541500Rows12288_12544++screenB541500Rows12544_12800
theorem screenB541500Block12288_12800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary12800 screenB541500Rows12288_12800 :=
  screenB541500Block12288_12544.append screenB541500Block12544_12800

def screenB541500Rows12800_12864 : List CellEndpoint := screenB541500Rows12800_12832++screenB541500Rows12832_12864
theorem screenB541500Block12800_12864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12800 screenB541500Boundary12864 screenB541500Rows12800_12864 :=
  screenB541500Block12800_12832.append screenB541500Block12832_12864

def screenB541500Rows12864_12928 : List CellEndpoint := screenB541500Rows12864_12896++screenB541500Rows12896_12928
theorem screenB541500Block12864_12928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12864 screenB541500Boundary12928 screenB541500Rows12864_12928 :=
  screenB541500Block12864_12896.append screenB541500Block12896_12928

def screenB541500Rows12800_12928 : List CellEndpoint := screenB541500Rows12800_12864++screenB541500Rows12864_12928
theorem screenB541500Block12800_12928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12800 screenB541500Boundary12928 screenB541500Rows12800_12928 :=
  screenB541500Block12800_12864.append screenB541500Block12864_12928

def screenB541500Rows12928_12992 : List CellEndpoint := screenB541500Rows12928_12960++screenB541500Rows12960_12992
theorem screenB541500Block12928_12992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12928 screenB541500Boundary12992 screenB541500Rows12928_12992 :=
  screenB541500Block12928_12960.append screenB541500Block12960_12992

def screenB541500Rows12992_13056 : List CellEndpoint := screenB541500Rows12992_13024++screenB541500Rows13024_13056
theorem screenB541500Block12992_13056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12992 screenB541500Boundary13056 screenB541500Rows12992_13056 :=
  screenB541500Block12992_13024.append screenB541500Block13024_13056

def screenB541500Rows12928_13056 : List CellEndpoint := screenB541500Rows12928_12992++screenB541500Rows12992_13056
theorem screenB541500Block12928_13056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12928 screenB541500Boundary13056 screenB541500Rows12928_13056 :=
  screenB541500Block12928_12992.append screenB541500Block12992_13056

def screenB541500Rows12800_13056 : List CellEndpoint := screenB541500Rows12800_12928++screenB541500Rows12928_13056
theorem screenB541500Block12800_13056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12800 screenB541500Boundary13056 screenB541500Rows12800_13056 :=
  screenB541500Block12800_12928.append screenB541500Block12928_13056

def screenB541500Rows13056_13120 : List CellEndpoint := screenB541500Rows13056_13088++screenB541500Rows13088_13120
theorem screenB541500Block13056_13120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13056 screenB541500Boundary13120 screenB541500Rows13056_13120 :=
  screenB541500Block13056_13088.append screenB541500Block13088_13120

def screenB541500Rows13120_13184 : List CellEndpoint := screenB541500Rows13120_13152++screenB541500Rows13152_13184
theorem screenB541500Block13120_13184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13120 screenB541500Boundary13184 screenB541500Rows13120_13184 :=
  screenB541500Block13120_13152.append screenB541500Block13152_13184

def screenB541500Rows13056_13184 : List CellEndpoint := screenB541500Rows13056_13120++screenB541500Rows13120_13184
theorem screenB541500Block13056_13184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13056 screenB541500Boundary13184 screenB541500Rows13056_13184 :=
  screenB541500Block13056_13120.append screenB541500Block13120_13184

def screenB541500Rows13184_13248 : List CellEndpoint := screenB541500Rows13184_13216++screenB541500Rows13216_13248
theorem screenB541500Block13184_13248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13184 screenB541500Boundary13248 screenB541500Rows13184_13248 :=
  screenB541500Block13184_13216.append screenB541500Block13216_13248

def screenB541500Rows13248_13312 : List CellEndpoint := screenB541500Rows13248_13280++screenB541500Rows13280_13312
theorem screenB541500Block13248_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13248 screenB541500Boundary13312 screenB541500Rows13248_13312 :=
  screenB541500Block13248_13280.append screenB541500Block13280_13312

def screenB541500Rows13184_13312 : List CellEndpoint := screenB541500Rows13184_13248++screenB541500Rows13248_13312
theorem screenB541500Block13184_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13184 screenB541500Boundary13312 screenB541500Rows13184_13312 :=
  screenB541500Block13184_13248.append screenB541500Block13248_13312

def screenB541500Rows13056_13312 : List CellEndpoint := screenB541500Rows13056_13184++screenB541500Rows13184_13312
theorem screenB541500Block13056_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13056 screenB541500Boundary13312 screenB541500Rows13056_13312 :=
  screenB541500Block13056_13184.append screenB541500Block13184_13312

def screenB541500Rows12800_13312 : List CellEndpoint := screenB541500Rows12800_13056++screenB541500Rows13056_13312
theorem screenB541500Block12800_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12800 screenB541500Boundary13312 screenB541500Rows12800_13312 :=
  screenB541500Block12800_13056.append screenB541500Block13056_13312

def screenB541500Rows12288_13312 : List CellEndpoint := screenB541500Rows12288_12800++screenB541500Rows12800_13312
theorem screenB541500Block12288_13312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary13312 screenB541500Rows12288_13312 :=
  screenB541500Block12288_12800.append screenB541500Block12800_13312

end V8.RealModel.ScreenGrid
