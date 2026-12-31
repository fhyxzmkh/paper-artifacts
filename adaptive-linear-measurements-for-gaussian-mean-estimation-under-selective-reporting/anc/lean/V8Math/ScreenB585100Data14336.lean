import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows14336_14368 : List CellEndpoint := [
  ⟨3570708,3854800⟩,
  ⟨3570670,3854766⟩,
  ⟨3570632,3854732⟩,
  ⟨3570594,3854698⟩,
  ⟨3570556,3854664⟩,
  ⟨3570518,3854630⟩,
  ⟨3570480,3854596⟩,
  ⟨3570442,3854562⟩,
  ⟨3570404,3854527⟩,
  ⟨3570366,3854493⟩,
  ⟨3570328,3854459⟩,
  ⟨3570290,3854425⟩,
  ⟨3570252,3854391⟩,
  ⟨3570214,3854357⟩,
  ⟨3570176,3854323⟩,
  ⟨3570138,3854289⟩,
  ⟨3570100,3854255⟩,
  ⟨3570062,3854220⟩,
  ⟨3570024,3854186⟩,
  ⟨3569986,3854152⟩,
  ⟨3569948,3854118⟩,
  ⟨3569910,3854084⟩,
  ⟨3569872,3854050⟩,
  ⟨3569834,3854016⟩,
  ⟨3569796,3853982⟩,
  ⟨3569758,3853948⟩,
  ⟨3569720,3853914⟩,
  ⟨3569682,3853880⟩,
  ⟨3569644,3853846⟩,
  ⟨3569606,3853811⟩,
  ⟨3569568,3853777⟩,
  ⟨3569530,3853743⟩
]

theorem screenB585100Block14336_14368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary14368 screenB585100Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14336 screenB585100Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14368_14400 : List CellEndpoint := [
  ⟨3569492,3853709⟩,
  ⟨3569454,3853675⟩,
  ⟨3569416,3853641⟩,
  ⟨3569378,3853607⟩,
  ⟨3569340,3853573⟩,
  ⟨3569302,3853539⟩,
  ⟨3569264,3853505⟩,
  ⟨3569226,3853471⟩,
  ⟨3569188,3853437⟩,
  ⟨3569150,3853403⟩,
  ⟨3569112,3853369⟩,
  ⟨3569074,3853335⟩,
  ⟨3569037,3853301⟩,
  ⟨3568999,3853267⟩,
  ⟨3568961,3853233⟩,
  ⟨3568923,3853199⟩,
  ⟨3568885,3853165⟩,
  ⟨3568847,3853130⟩,
  ⟨3568809,3853096⟩,
  ⟨3568771,3853062⟩,
  ⟨3568733,3853028⟩,
  ⟨3568695,3852994⟩,
  ⟨3568657,3852960⟩,
  ⟨3568619,3852926⟩,
  ⟨3568581,3852892⟩,
  ⟨3568543,3852858⟩,
  ⟨3568506,3852824⟩,
  ⟨3568468,3852790⟩,
  ⟨3568430,3852756⟩,
  ⟨3568392,3852722⟩,
  ⟨3568354,3852688⟩,
  ⟨3568316,3852654⟩
]

theorem screenB585100Block14368_14400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14368 screenB585100Boundary14400 screenB585100Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14368 screenB585100Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14400_14432 : List CellEndpoint := [
  ⟨3568278,3852620⟩,
  ⟨3568240,3852586⟩,
  ⟨3568202,3852552⟩,
  ⟨3568164,3852518⟩,
  ⟨3568126,3852484⟩,
  ⟨3568089,3852450⟩,
  ⟨3568051,3852416⟩,
  ⟨3568013,3852382⟩,
  ⟨3567975,3852348⟩,
  ⟨3567937,3852314⟩,
  ⟨3567899,3852280⟩,
  ⟨3567861,3852246⟩,
  ⟨3567823,3852212⟩,
  ⟨3567786,3852179⟩,
  ⟨3567748,3852145⟩,
  ⟨3567710,3852111⟩,
  ⟨3567672,3852077⟩,
  ⟨3567634,3852043⟩,
  ⟨3567596,3852009⟩,
  ⟨3567558,3851975⟩,
  ⟨3567520,3851941⟩,
  ⟨3567483,3851907⟩,
  ⟨3567445,3851873⟩,
  ⟨3567407,3851839⟩,
  ⟨3567369,3851805⟩,
  ⟨3567331,3851771⟩,
  ⟨3567293,3851737⟩,
  ⟨3567255,3851703⟩,
  ⟨3567218,3851669⟩,
  ⟨3567180,3851635⟩,
  ⟨3567142,3851601⟩,
  ⟨3567104,3851567⟩
]

theorem screenB585100Block14400_14432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14400 screenB585100Boundary14432 screenB585100Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14400 screenB585100Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14432_14464 : List CellEndpoint := [
  ⟨3567066,3851533⟩,
  ⟨3567028,3851500⟩,
  ⟨3566991,3851466⟩,
  ⟨3566953,3851432⟩,
  ⟨3566915,3851398⟩,
  ⟨3566877,3851364⟩,
  ⟨3566839,3851330⟩,
  ⟨3566801,3851296⟩,
  ⟨3566764,3851262⟩,
  ⟨3566726,3851228⟩,
  ⟨3566688,3851194⟩,
  ⟨3566650,3851160⟩,
  ⟨3566612,3851126⟩,
  ⟨3566575,3851093⟩,
  ⟨3566537,3851059⟩,
  ⟨3566499,3851025⟩,
  ⟨3566461,3850991⟩,
  ⟨3566423,3850957⟩,
  ⟨3566385,3850923⟩,
  ⟨3566348,3850889⟩,
  ⟨3566310,3850855⟩,
  ⟨3566272,3850821⟩,
  ⟨3566234,3850787⟩,
  ⟨3566197,3850754⟩,
  ⟨3566159,3850720⟩,
  ⟨3566121,3850686⟩,
  ⟨3566083,3850652⟩,
  ⟨3566045,3850618⟩,
  ⟨3566008,3850584⟩,
  ⟨3565970,3850550⟩,
  ⟨3565932,3850516⟩,
  ⟨3565894,3850483⟩
]

theorem screenB585100Block14432_14464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14432 screenB585100Boundary14464 screenB585100Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14432 screenB585100Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14464_14496 : List CellEndpoint := [
  ⟨3565856,3850449⟩,
  ⟨3565819,3850415⟩,
  ⟨3565781,3850381⟩,
  ⟨3565743,3850347⟩,
  ⟨3565705,3850313⟩,
  ⟨3565668,3850279⟩,
  ⟨3565630,3850246⟩,
  ⟨3565592,3850212⟩,
  ⟨3565554,3850178⟩,
  ⟨3565517,3850144⟩,
  ⟨3565479,3850110⟩,
  ⟨3565441,3850076⟩,
  ⟨3565403,3850043⟩,
  ⟨3565366,3850009⟩,
  ⟨3565328,3849975⟩,
  ⟨3565290,3849941⟩,
  ⟨3565252,3849907⟩,
  ⟨3565215,3849873⟩,
  ⟨3565177,3849840⟩,
  ⟨3565139,3849806⟩,
  ⟨3565101,3849772⟩,
  ⟨3565064,3849738⟩,
  ⟨3565026,3849704⟩,
  ⟨3564988,3849670⟩,
  ⟨3564950,3849637⟩,
  ⟨3564913,3849603⟩,
  ⟨3564875,3849569⟩,
  ⟨3564837,3849535⟩,
  ⟨3564799,3849501⟩,
  ⟨3564762,3849468⟩,
  ⟨3564724,3849434⟩,
  ⟨3564686,3849400⟩
]

theorem screenB585100Block14464_14496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14464 screenB585100Boundary14496 screenB585100Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14464 screenB585100Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14496_14528 : List CellEndpoint := [
  ⟨3564649,3849366⟩,
  ⟨3564611,3849332⟩,
  ⟨3564573,3849299⟩,
  ⟨3564536,3849265⟩,
  ⟨3564498,3849231⟩,
  ⟨3564460,3849197⟩,
  ⟨3564422,3849163⟩,
  ⟨3564385,3849130⟩,
  ⟨3564347,3849096⟩,
  ⟨3564309,3849062⟩,
  ⟨3564272,3849028⟩,
  ⟨3564234,3848995⟩,
  ⟨3564196,3848961⟩,
  ⟨3564159,3848927⟩,
  ⟨3564121,3848893⟩,
  ⟨3564083,3848859⟩,
  ⟨3564046,3848826⟩,
  ⟨3564008,3848792⟩,
  ⟨3563970,3848758⟩,
  ⟨3563932,3848724⟩,
  ⟨3563895,3848691⟩,
  ⟨3563857,3848657⟩,
  ⟨3563819,3848623⟩,
  ⟨3563782,3848589⟩,
  ⟨3563744,3848556⟩,
  ⟨3563706,3848522⟩,
  ⟨3563669,3848488⟩,
  ⟨3563631,3848454⟩,
  ⟨3563594,3848421⟩,
  ⟨3563556,3848387⟩,
  ⟨3563518,3848353⟩,
  ⟨3563481,3848319⟩
]

theorem screenB585100Block14496_14528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14496 screenB585100Boundary14528 screenB585100Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14496 screenB585100Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14528_14560 : List CellEndpoint := [
  ⟨3563443,3848286⟩,
  ⟨3563405,3848252⟩,
  ⟨3563368,3848218⟩,
  ⟨3563330,3848185⟩,
  ⟨3563292,3848151⟩,
  ⟨3563255,3848117⟩,
  ⟨3563217,3848083⟩,
  ⟨3563179,3848050⟩,
  ⟨3563142,3848016⟩,
  ⟨3563104,3847982⟩,
  ⟨3563067,3847948⟩,
  ⟨3563029,3847915⟩,
  ⟨3562991,3847881⟩,
  ⟨3562954,3847847⟩,
  ⟨3562916,3847814⟩,
  ⟨3562879,3847780⟩,
  ⟨3562841,3847746⟩,
  ⟨3562803,3847713⟩,
  ⟨3562766,3847679⟩,
  ⟨3562728,3847645⟩,
  ⟨3562690,3847611⟩,
  ⟨3562653,3847578⟩,
  ⟨3562615,3847544⟩,
  ⟨3562578,3847510⟩,
  ⟨3562540,3847477⟩,
  ⟨3562503,3847443⟩,
  ⟨3562465,3847409⟩,
  ⟨3562427,3847376⟩,
  ⟨3562390,3847342⟩,
  ⟨3562352,3847308⟩,
  ⟨3562315,3847275⟩,
  ⟨3562277,3847241⟩
]

theorem screenB585100Block14528_14560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14528 screenB585100Boundary14560 screenB585100Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14528 screenB585100Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14560_14592 : List CellEndpoint := [
  ⟨3562239,3847207⟩,
  ⟨3562202,3847174⟩,
  ⟨3562164,3847140⟩,
  ⟨3562127,3847106⟩,
  ⟨3562089,3847073⟩,
  ⟨3562052,3847039⟩,
  ⟨3562014,3847005⟩,
  ⟨3561976,3846972⟩,
  ⟨3561939,3846938⟩,
  ⟨3561901,3846904⟩,
  ⟨3561864,3846871⟩,
  ⟨3561826,3846837⟩,
  ⟨3561789,3846803⟩,
  ⟨3561751,3846770⟩,
  ⟨3561714,3846736⟩,
  ⟨3561676,3846703⟩,
  ⟨3561638,3846669⟩,
  ⟨3561601,3846635⟩,
  ⟨3561563,3846602⟩,
  ⟨3561526,3846568⟩,
  ⟨3561488,3846534⟩,
  ⟨3561451,3846501⟩,
  ⟨3561413,3846467⟩,
  ⟨3561376,3846434⟩,
  ⟨3561338,3846400⟩,
  ⟨3561301,3846366⟩,
  ⟨3561263,3846333⟩,
  ⟨3561226,3846299⟩,
  ⟨3561188,3846265⟩,
  ⟨3561151,3846232⟩,
  ⟨3561113,3846198⟩,
  ⟨3561075,3846165⟩
]

theorem screenB585100Block14560_14592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14560 screenB585100Boundary14592 screenB585100Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14560 screenB585100Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14592_14624 : List CellEndpoint := [
  ⟨3561038,3846131⟩,
  ⟨3561000,3846097⟩,
  ⟨3560963,3846064⟩,
  ⟨3560925,3846030⟩,
  ⟨3560888,3845997⟩,
  ⟨3560850,3845963⟩,
  ⟨3560813,3845930⟩,
  ⟨3560775,3845896⟩,
  ⟨3560738,3845862⟩,
  ⟨3560700,3845829⟩,
  ⟨3560663,3845795⟩,
  ⟨3560625,3845762⟩,
  ⟨3560588,3845728⟩,
  ⟨3560550,3845694⟩,
  ⟨3560513,3845661⟩,
  ⟨3560475,3845627⟩,
  ⟨3560438,3845594⟩,
  ⟨3560401,3845560⟩,
  ⟨3560363,3845527⟩,
  ⟨3560326,3845493⟩,
  ⟨3560288,3845459⟩,
  ⟨3560251,3845426⟩,
  ⟨3560213,3845392⟩,
  ⟨3560176,3845359⟩,
  ⟨3560138,3845325⟩,
  ⟨3560101,3845292⟩,
  ⟨3560063,3845258⟩,
  ⟨3560026,3845225⟩,
  ⟨3559988,3845191⟩,
  ⟨3559951,3845158⟩,
  ⟨3559913,3845124⟩,
  ⟨3559876,3845090⟩
]

theorem screenB585100Block14592_14624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14592 screenB585100Boundary14624 screenB585100Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14592 screenB585100Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14624_14656 : List CellEndpoint := [
  ⟨3559839,3845057⟩,
  ⟨3559801,3845023⟩,
  ⟨3559764,3844990⟩,
  ⟨3559726,3844956⟩,
  ⟨3559689,3844923⟩,
  ⟨3559651,3844889⟩,
  ⟨3559614,3844856⟩,
  ⟨3559576,3844822⟩,
  ⟨3559539,3844789⟩,
  ⟨3559502,3844755⟩,
  ⟨3559464,3844722⟩,
  ⟨3559427,3844688⟩,
  ⟨3559389,3844655⟩,
  ⟨3559352,3844621⟩,
  ⟨3559314,3844588⟩,
  ⟨3559277,3844554⟩,
  ⟨3559240,3844521⟩,
  ⟨3559202,3844487⟩,
  ⟨3559165,3844454⟩,
  ⟨3559127,3844420⟩,
  ⟨3559090,3844387⟩,
  ⟨3559053,3844353⟩,
  ⟨3559015,3844320⟩,
  ⟨3558978,3844286⟩,
  ⟨3558940,3844253⟩,
  ⟨3558903,3844219⟩,
  ⟨3558865,3844186⟩,
  ⟨3558828,3844152⟩,
  ⟨3558791,3844119⟩,
  ⟨3558753,3844085⟩,
  ⟨3558716,3844052⟩,
  ⟨3558679,3844018⟩
]

theorem screenB585100Block14624_14656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14624 screenB585100Boundary14656 screenB585100Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14624 screenB585100Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14656_14688 : List CellEndpoint := [
  ⟨3558641,3843985⟩,
  ⟨3558604,3843951⟩,
  ⟨3558566,3843918⟩,
  ⟨3558529,3843884⟩,
  ⟨3558492,3843851⟩,
  ⟨3558454,3843817⟩,
  ⟨3558417,3843784⟩,
  ⟨3558379,3843751⟩,
  ⟨3558342,3843717⟩,
  ⟨3558305,3843684⟩,
  ⟨3558267,3843650⟩,
  ⟨3558230,3843617⟩,
  ⟨3558193,3843583⟩,
  ⟨3558155,3843550⟩,
  ⟨3558118,3843516⟩,
  ⟨3558081,3843483⟩,
  ⟨3558043,3843450⟩,
  ⟨3558006,3843416⟩,
  ⟨3557968,3843383⟩,
  ⟨3557931,3843349⟩,
  ⟨3557894,3843316⟩,
  ⟨3557856,3843282⟩,
  ⟨3557819,3843249⟩,
  ⟨3557782,3843216⟩,
  ⟨3557744,3843182⟩,
  ⟨3557707,3843149⟩,
  ⟨3557670,3843115⟩,
  ⟨3557632,3843082⟩,
  ⟨3557595,3843048⟩,
  ⟨3557558,3843015⟩,
  ⟨3557520,3842982⟩,
  ⟨3557483,3842948⟩
]

theorem screenB585100Block14656_14688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14656 screenB585100Boundary14688 screenB585100Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14656 screenB585100Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14688_14720 : List CellEndpoint := [
  ⟨3557446,3842915⟩,
  ⟨3557408,3842881⟩,
  ⟨3557371,3842848⟩,
  ⟨3557334,3842815⟩,
  ⟨3557296,3842781⟩,
  ⟨3557259,3842748⟩,
  ⟨3557222,3842714⟩,
  ⟨3557185,3842681⟩,
  ⟨3557147,3842648⟩,
  ⟨3557110,3842614⟩,
  ⟨3557073,3842581⟩,
  ⟨3557035,3842547⟩,
  ⟨3556998,3842514⟩,
  ⟨3556961,3842481⟩,
  ⟨3556923,3842447⟩,
  ⟨3556886,3842414⟩,
  ⟨3556849,3842381⟩,
  ⟨3556812,3842347⟩,
  ⟨3556774,3842314⟩,
  ⟨3556737,3842280⟩,
  ⟨3556700,3842247⟩,
  ⟨3556662,3842214⟩,
  ⟨3556625,3842180⟩,
  ⟨3556588,3842147⟩,
  ⟨3556551,3842114⟩,
  ⟨3556513,3842080⟩,
  ⟨3556476,3842047⟩,
  ⟨3556439,3842014⟩,
  ⟨3556401,3841980⟩,
  ⟨3556364,3841947⟩,
  ⟨3556327,3841914⟩,
  ⟨3556290,3841880⟩
]

theorem screenB585100Block14688_14720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14688 screenB585100Boundary14720 screenB585100Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14688 screenB585100Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14720_14752 : List CellEndpoint := [
  ⟨3556252,3841847⟩,
  ⟨3556215,3841813⟩,
  ⟨3556178,3841780⟩,
  ⟨3556141,3841747⟩,
  ⟨3556103,3841713⟩,
  ⟨3556066,3841680⟩,
  ⟨3556029,3841647⟩,
  ⟨3555992,3841613⟩,
  ⟨3555954,3841580⟩,
  ⟨3555917,3841547⟩,
  ⟨3555880,3841513⟩,
  ⟨3555843,3841480⟩,
  ⟨3555805,3841447⟩,
  ⟨3555768,3841414⟩,
  ⟨3555731,3841380⟩,
  ⟨3555694,3841347⟩,
  ⟨3555656,3841314⟩,
  ⟨3555619,3841280⟩,
  ⟨3555582,3841247⟩,
  ⟨3555545,3841214⟩,
  ⟨3555508,3841180⟩,
  ⟨3555470,3841147⟩,
  ⟨3555433,3841114⟩,
  ⟨3555396,3841080⟩,
  ⟨3555359,3841047⟩,
  ⟨3555321,3841014⟩,
  ⟨3555284,3840981⟩,
  ⟨3555247,3840947⟩,
  ⟨3555210,3840914⟩,
  ⟨3555173,3840881⟩,
  ⟨3555135,3840847⟩,
  ⟨3555098,3840814⟩
]

theorem screenB585100Block14720_14752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14720 screenB585100Boundary14752 screenB585100Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14720 screenB585100Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14752_14784 : List CellEndpoint := [
  ⟨3555061,3840781⟩,
  ⟨3555024,3840748⟩,
  ⟨3554987,3840714⟩,
  ⟨3554949,3840681⟩,
  ⟨3554912,3840648⟩,
  ⟨3554875,3840615⟩,
  ⟨3554838,3840581⟩,
  ⟨3554801,3840548⟩,
  ⟨3554763,3840515⟩,
  ⟨3554726,3840481⟩,
  ⟨3554689,3840448⟩,
  ⟨3554652,3840415⟩,
  ⟨3554615,3840382⟩,
  ⟨3554578,3840348⟩,
  ⟨3554540,3840315⟩,
  ⟨3554503,3840282⟩,
  ⟨3554466,3840249⟩,
  ⟨3554429,3840215⟩,
  ⟨3554392,3840182⟩,
  ⟨3554355,3840149⟩,
  ⟨3554317,3840116⟩,
  ⟨3554280,3840083⟩,
  ⟨3554243,3840049⟩,
  ⟨3554206,3840016⟩,
  ⟨3554169,3839983⟩,
  ⟨3554132,3839950⟩,
  ⟨3554095,3839916⟩,
  ⟨3554057,3839883⟩,
  ⟨3554020,3839850⟩,
  ⟨3553983,3839817⟩,
  ⟨3553946,3839783⟩,
  ⟨3553909,3839750⟩
]

theorem screenB585100Block14752_14784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14752 screenB585100Boundary14784 screenB585100Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14752 screenB585100Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14784_14816 : List CellEndpoint := [
  ⟨3553872,3839717⟩,
  ⟨3553835,3839684⟩,
  ⟨3553797,3839651⟩,
  ⟨3553760,3839617⟩,
  ⟨3553723,3839584⟩,
  ⟨3553686,3839551⟩,
  ⟨3553649,3839518⟩,
  ⟨3553612,3839485⟩,
  ⟨3553575,3839451⟩,
  ⟨3553538,3839418⟩,
  ⟨3553501,3839385⟩,
  ⟨3553463,3839352⟩,
  ⟨3553426,3839319⟩,
  ⟨3553389,3839285⟩,
  ⟨3553352,3839252⟩,
  ⟨3553315,3839219⟩,
  ⟨3553278,3839186⟩,
  ⟨3553241,3839153⟩,
  ⟨3553204,3839120⟩,
  ⟨3553167,3839086⟩,
  ⟨3553130,3839053⟩,
  ⟨3553092,3839020⟩,
  ⟨3553055,3838987⟩,
  ⟨3553018,3838954⟩,
  ⟨3552981,3838920⟩,
  ⟨3552944,3838887⟩,
  ⟨3552907,3838854⟩,
  ⟨3552870,3838821⟩,
  ⟨3552833,3838788⟩,
  ⟨3552796,3838755⟩,
  ⟨3552759,3838722⟩,
  ⟨3552722,3838688⟩
]

theorem screenB585100Block14784_14816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14784 screenB585100Boundary14816 screenB585100Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14784 screenB585100Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14816_14848 : List CellEndpoint := [
  ⟨3552684,3838655⟩,
  ⟨3552647,3838622⟩,
  ⟨3552610,3838589⟩,
  ⟨3552573,3838556⟩,
  ⟨3552536,3838523⟩,
  ⟨3552499,3838489⟩,
  ⟨3552462,3838456⟩,
  ⟨3552425,3838423⟩,
  ⟨3552388,3838390⟩,
  ⟨3552351,3838357⟩,
  ⟨3552314,3838324⟩,
  ⟨3552277,3838291⟩,
  ⟨3552240,3838258⟩,
  ⟨3552203,3838224⟩,
  ⟨3552166,3838191⟩,
  ⟨3552129,3838158⟩,
  ⟨3552092,3838125⟩,
  ⟨3552055,3838092⟩,
  ⟨3552018,3838059⟩,
  ⟨3551980,3838026⟩,
  ⟨3551943,3837993⟩,
  ⟨3551906,3837959⟩,
  ⟨3551869,3837926⟩,
  ⟨3551832,3837893⟩,
  ⟨3551795,3837860⟩,
  ⟨3551758,3837827⟩,
  ⟨3551721,3837794⟩,
  ⟨3551684,3837761⟩,
  ⟨3551647,3837728⟩,
  ⟨3551610,3837695⟩,
  ⟨3551573,3837662⟩,
  ⟨3551536,3837629⟩
]

theorem screenB585100Block14816_14848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14816 screenB585100Boundary14848 screenB585100Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14816 screenB585100Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14848_14880 : List CellEndpoint := [
  ⟨3551499,3837595⟩,
  ⟨3551462,3837562⟩,
  ⟨3551425,3837529⟩,
  ⟨3551388,3837496⟩,
  ⟨3551351,3837463⟩,
  ⟨3551314,3837430⟩,
  ⟨3551277,3837397⟩,
  ⟨3551240,3837364⟩,
  ⟨3551203,3837331⟩,
  ⟨3551166,3837298⟩,
  ⟨3551129,3837265⟩,
  ⟨3551092,3837232⟩,
  ⟨3551055,3837199⟩,
  ⟨3551018,3837165⟩,
  ⟨3550981,3837132⟩,
  ⟨3550944,3837099⟩,
  ⟨3550907,3837066⟩,
  ⟨3550870,3837033⟩,
  ⟨3550833,3837000⟩,
  ⟨3550796,3836967⟩,
  ⟨3550759,3836934⟩,
  ⟨3550722,3836901⟩,
  ⟨3550685,3836868⟩,
  ⟨3550648,3836835⟩,
  ⟨3550611,3836802⟩,
  ⟨3550574,3836769⟩,
  ⟨3550538,3836736⟩,
  ⟨3550501,3836703⟩,
  ⟨3550464,3836670⟩,
  ⟨3550427,3836637⟩,
  ⟨3550390,3836604⟩,
  ⟨3550353,3836571⟩
]

theorem screenB585100Block14848_14880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14848 screenB585100Boundary14880 screenB585100Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14848 screenB585100Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14880_14912 : List CellEndpoint := [
  ⟨3550316,3836538⟩,
  ⟨3550279,3836505⟩,
  ⟨3550242,3836472⟩,
  ⟨3550205,3836439⟩,
  ⟨3550168,3836406⟩,
  ⟨3550131,3836373⟩,
  ⟨3550094,3836340⟩,
  ⟨3550057,3836307⟩,
  ⟨3550020,3836274⟩,
  ⟨3549983,3836241⟩,
  ⟨3549946,3836207⟩,
  ⟨3549909,3836174⟩,
  ⟨3549873,3836141⟩,
  ⟨3549836,3836108⟩,
  ⟨3549799,3836075⟩,
  ⟨3549762,3836043⟩,
  ⟨3549725,3836010⟩,
  ⟨3549688,3835977⟩,
  ⟨3549651,3835944⟩,
  ⟨3549614,3835911⟩,
  ⟨3549577,3835878⟩,
  ⟨3549540,3835845⟩,
  ⟨3549503,3835812⟩,
  ⟨3549466,3835779⟩,
  ⟨3549430,3835746⟩,
  ⟨3549393,3835713⟩,
  ⟨3549356,3835680⟩,
  ⟨3549319,3835647⟩,
  ⟨3549282,3835614⟩,
  ⟨3549245,3835581⟩,
  ⟨3549208,3835548⟩,
  ⟨3549171,3835515⟩
]

theorem screenB585100Block14880_14912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14880 screenB585100Boundary14912 screenB585100Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14880 screenB585100Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14912_14944 : List CellEndpoint := [
  ⟨3549134,3835482⟩,
  ⟨3549098,3835449⟩,
  ⟨3549061,3835416⟩,
  ⟨3549024,3835383⟩,
  ⟨3548987,3835350⟩,
  ⟨3548950,3835317⟩,
  ⟨3548913,3835284⟩,
  ⟨3548876,3835251⟩,
  ⟨3548839,3835218⟩,
  ⟨3548803,3835185⟩,
  ⟨3548766,3835152⟩,
  ⟨3548729,3835119⟩,
  ⟨3548692,3835086⟩,
  ⟨3548655,3835054⟩,
  ⟨3548618,3835021⟩,
  ⟨3548581,3834988⟩,
  ⟨3548545,3834955⟩,
  ⟨3548508,3834922⟩,
  ⟨3548471,3834889⟩,
  ⟨3548434,3834856⟩,
  ⟨3548397,3834823⟩,
  ⟨3548360,3834790⟩,
  ⟨3548323,3834757⟩,
  ⟨3548287,3834724⟩,
  ⟨3548250,3834691⟩,
  ⟨3548213,3834658⟩,
  ⟨3548176,3834626⟩,
  ⟨3548139,3834593⟩,
  ⟨3548102,3834560⟩,
  ⟨3548066,3834527⟩,
  ⟨3548029,3834494⟩,
  ⟨3547992,3834461⟩
]

theorem screenB585100Block14912_14944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14912 screenB585100Boundary14944 screenB585100Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14912 screenB585100Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14944_14976 : List CellEndpoint := [
  ⟨3547955,3834428⟩,
  ⟨3547918,3834395⟩,
  ⟨3547881,3834362⟩,
  ⟨3547845,3834329⟩,
  ⟨3547808,3834297⟩,
  ⟨3547771,3834264⟩,
  ⟨3547734,3834231⟩,
  ⟨3547697,3834198⟩,
  ⟨3547661,3834165⟩,
  ⟨3547624,3834132⟩,
  ⟨3547587,3834099⟩,
  ⟨3547550,3834066⟩,
  ⟨3547513,3834033⟩,
  ⟨3547477,3834001⟩,
  ⟨3547440,3833968⟩,
  ⟨3547403,3833935⟩,
  ⟨3547366,3833902⟩,
  ⟨3547329,3833869⟩,
  ⟨3547293,3833836⟩,
  ⟨3547256,3833803⟩,
  ⟨3547219,3833771⟩,
  ⟨3547182,3833738⟩,
  ⟨3547146,3833705⟩,
  ⟨3547109,3833672⟩,
  ⟨3547072,3833639⟩,
  ⟨3547035,3833606⟩,
  ⟨3546998,3833573⟩,
  ⟨3546962,3833541⟩,
  ⟨3546925,3833508⟩,
  ⟨3546888,3833475⟩,
  ⟨3546851,3833442⟩,
  ⟨3546815,3833409⟩
]

theorem screenB585100Block14944_14976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14944 screenB585100Boundary14976 screenB585100Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14944 screenB585100Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14976_15008 : List CellEndpoint := [
  ⟨3546778,3833376⟩,
  ⟨3546741,3833344⟩,
  ⟨3546704,3833311⟩,
  ⟨3546667,3833278⟩,
  ⟨3546631,3833245⟩,
  ⟨3546594,3833212⟩,
  ⟨3546557,3833179⟩,
  ⟨3546520,3833147⟩,
  ⟨3546484,3833114⟩,
  ⟨3546447,3833081⟩,
  ⟨3546410,3833048⟩,
  ⟨3546373,3833015⟩,
  ⟨3546337,3832982⟩,
  ⟨3546300,3832950⟩,
  ⟨3546263,3832917⟩,
  ⟨3546227,3832884⟩,
  ⟨3546190,3832851⟩,
  ⟨3546153,3832818⟩,
  ⟨3546116,3832786⟩,
  ⟨3546080,3832753⟩,
  ⟨3546043,3832720⟩,
  ⟨3546006,3832687⟩,
  ⟨3545969,3832654⟩,
  ⟨3545933,3832622⟩,
  ⟨3545896,3832589⟩,
  ⟨3545859,3832556⟩,
  ⟨3545822,3832523⟩,
  ⟨3545786,3832490⟩,
  ⟨3545749,3832458⟩,
  ⟨3545712,3832425⟩,
  ⟨3545676,3832392⟩,
  ⟨3545639,3832359⟩
]

theorem screenB585100Block14976_15008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14976 screenB585100Boundary15008 screenB585100Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14976 screenB585100Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15008_15040 : List CellEndpoint := [
  ⟨3545602,3832327⟩,
  ⟨3545566,3832294⟩,
  ⟨3545529,3832261⟩,
  ⟨3545492,3832228⟩,
  ⟨3545455,3832195⟩,
  ⟨3545419,3832163⟩,
  ⟨3545382,3832130⟩,
  ⟨3545345,3832097⟩,
  ⟨3545309,3832064⟩,
  ⟨3545272,3832032⟩,
  ⟨3545235,3831999⟩,
  ⟨3545199,3831966⟩,
  ⟨3545162,3831933⟩,
  ⟨3545125,3831901⟩,
  ⟨3545089,3831868⟩,
  ⟨3545052,3831835⟩,
  ⟨3545015,3831802⟩,
  ⟨3544979,3831770⟩,
  ⟨3544942,3831737⟩,
  ⟨3544905,3831704⟩,
  ⟨3544869,3831671⟩,
  ⟨3544832,3831639⟩,
  ⟨3544795,3831606⟩,
  ⟨3544759,3831573⟩,
  ⟨3544722,3831541⟩,
  ⟨3544685,3831508⟩,
  ⟨3544649,3831475⟩,
  ⟨3544612,3831442⟩,
  ⟨3544575,3831410⟩,
  ⟨3544539,3831377⟩,
  ⟨3544502,3831344⟩,
  ⟨3544465,3831311⟩
]

theorem screenB585100Block15008_15040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15008 screenB585100Boundary15040 screenB585100Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15008 screenB585100Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15040_15072 : List CellEndpoint := [
  ⟨3544429,3831279⟩,
  ⟨3544392,3831246⟩,
  ⟨3544355,3831213⟩,
  ⟨3544319,3831181⟩,
  ⟨3544282,3831148⟩,
  ⟨3544245,3831115⟩,
  ⟨3544209,3831083⟩,
  ⟨3544172,3831050⟩,
  ⟨3544136,3831017⟩,
  ⟨3544099,3830984⟩,
  ⟨3544062,3830952⟩,
  ⟨3544026,3830919⟩,
  ⟨3543989,3830886⟩,
  ⟨3543952,3830854⟩,
  ⟨3543916,3830821⟩,
  ⟨3543879,3830788⟩,
  ⟨3543843,3830756⟩,
  ⟨3543806,3830723⟩,
  ⟨3543769,3830690⟩,
  ⟨3543733,3830658⟩,
  ⟨3543696,3830625⟩,
  ⟨3543660,3830592⟩,
  ⟨3543623,3830560⟩,
  ⟨3543586,3830527⟩,
  ⟨3543550,3830494⟩,
  ⟨3543513,3830462⟩,
  ⟨3543477,3830429⟩,
  ⟨3543440,3830396⟩,
  ⟨3543403,3830364⟩,
  ⟨3543367,3830331⟩,
  ⟨3543330,3830298⟩,
  ⟨3543294,3830266⟩
]

theorem screenB585100Block15040_15072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15040 screenB585100Boundary15072 screenB585100Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15040 screenB585100Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15072_15104 : List CellEndpoint := [
  ⟨3543257,3830233⟩,
  ⟨3543221,3830200⟩,
  ⟨3543184,3830168⟩,
  ⟨3543147,3830135⟩,
  ⟨3543111,3830102⟩,
  ⟨3543074,3830070⟩,
  ⟨3543038,3830037⟩,
  ⟨3543001,3830004⟩,
  ⟨3542965,3829972⟩,
  ⟨3542928,3829939⟩,
  ⟨3542891,3829907⟩,
  ⟨3542855,3829874⟩,
  ⟨3542818,3829841⟩,
  ⟨3542782,3829809⟩,
  ⟨3542745,3829776⟩,
  ⟨3542709,3829743⟩,
  ⟨3542672,3829711⟩,
  ⟨3542636,3829678⟩,
  ⟨3542599,3829646⟩,
  ⟨3542563,3829613⟩,
  ⟨3542526,3829580⟩,
  ⟨3542489,3829548⟩,
  ⟨3542453,3829515⟩,
  ⟨3542416,3829482⟩,
  ⟨3542380,3829450⟩,
  ⟨3542343,3829417⟩,
  ⟨3542307,3829385⟩,
  ⟨3542270,3829352⟩,
  ⟨3542234,3829319⟩,
  ⟨3542197,3829287⟩,
  ⟨3542161,3829254⟩,
  ⟨3542124,3829222⟩
]

theorem screenB585100Block15072_15104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15072 screenB585100Boundary15104 screenB585100Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15072 screenB585100Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15104_15136 : List CellEndpoint := [
  ⟨3542088,3829189⟩,
  ⟨3542051,3829156⟩,
  ⟨3542015,3829124⟩,
  ⟨3541978,3829091⟩,
  ⟨3541942,3829059⟩,
  ⟨3541905,3829026⟩,
  ⟨3541869,3828994⟩,
  ⟨3541832,3828961⟩,
  ⟨3541796,3828928⟩,
  ⟨3541759,3828896⟩,
  ⟨3541723,3828863⟩,
  ⟨3541686,3828831⟩,
  ⟨3541650,3828798⟩,
  ⟨3541613,3828766⟩,
  ⟨3541577,3828733⟩,
  ⟨3541540,3828700⟩,
  ⟨3541504,3828668⟩,
  ⟨3541467,3828635⟩,
  ⟨3541431,3828603⟩,
  ⟨3541394,3828570⟩,
  ⟨3541358,3828538⟩,
  ⟨3541321,3828505⟩,
  ⟨3541285,3828473⟩,
  ⟨3541248,3828440⟩,
  ⟨3541212,3828407⟩,
  ⟨3541175,3828375⟩,
  ⟨3541139,3828342⟩,
  ⟨3541102,3828310⟩,
  ⟨3541066,3828277⟩,
  ⟨3541029,3828245⟩,
  ⟨3540993,3828212⟩,
  ⟨3540956,3828180⟩
]

theorem screenB585100Block15104_15136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15104 screenB585100Boundary15136 screenB585100Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15104 screenB585100Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15136_15168 : List CellEndpoint := [
  ⟨3540920,3828147⟩,
  ⟨3540883,3828115⟩,
  ⟨3540847,3828082⟩,
  ⟨3540811,3828050⟩,
  ⟨3540774,3828017⟩,
  ⟨3540738,3827985⟩,
  ⟨3540701,3827952⟩,
  ⟨3540665,3827920⟩,
  ⟨3540628,3827887⟩,
  ⟨3540592,3827854⟩,
  ⟨3540555,3827822⟩,
  ⟨3540519,3827789⟩,
  ⟨3540482,3827757⟩,
  ⟨3540446,3827724⟩,
  ⟨3540410,3827692⟩,
  ⟨3540373,3827659⟩,
  ⟨3540337,3827627⟩,
  ⟨3540300,3827594⟩,
  ⟨3540264,3827562⟩,
  ⟨3540227,3827529⟩,
  ⟨3540191,3827497⟩,
  ⟨3540155,3827464⟩,
  ⟨3540118,3827432⟩,
  ⟨3540082,3827399⟩,
  ⟨3540045,3827367⟩,
  ⟨3540009,3827335⟩,
  ⟨3539972,3827302⟩,
  ⟨3539936,3827270⟩,
  ⟨3539900,3827237⟩,
  ⟨3539863,3827205⟩,
  ⟨3539827,3827172⟩,
  ⟨3539790,3827140⟩
]

theorem screenB585100Block15136_15168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15136 screenB585100Boundary15168 screenB585100Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15136 screenB585100Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15168_15200 : List CellEndpoint := [
  ⟨3539754,3827107⟩,
  ⟨3539718,3827075⟩,
  ⟨3539681,3827042⟩,
  ⟨3539645,3827010⟩,
  ⟨3539608,3826977⟩,
  ⟨3539572,3826945⟩,
  ⟨3539536,3826912⟩,
  ⟨3539499,3826880⟩,
  ⟨3539463,3826848⟩,
  ⟨3539426,3826815⟩,
  ⟨3539390,3826783⟩,
  ⟨3539354,3826750⟩,
  ⟨3539317,3826718⟩,
  ⟨3539281,3826685⟩,
  ⟨3539245,3826653⟩,
  ⟨3539208,3826620⟩,
  ⟨3539172,3826588⟩,
  ⟨3539135,3826556⟩,
  ⟨3539099,3826523⟩,
  ⟨3539063,3826491⟩,
  ⟨3539026,3826458⟩,
  ⟨3538990,3826426⟩,
  ⟨3538954,3826393⟩,
  ⟨3538917,3826361⟩,
  ⟨3538881,3826328⟩,
  ⟨3538845,3826296⟩,
  ⟨3538808,3826264⟩,
  ⟨3538772,3826231⟩,
  ⟨3538735,3826199⟩,
  ⟨3538699,3826166⟩,
  ⟨3538663,3826134⟩,
  ⟨3538626,3826102⟩
]

theorem screenB585100Block15168_15200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15168 screenB585100Boundary15200 screenB585100Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15168 screenB585100Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15200_15232 : List CellEndpoint := [
  ⟨3538590,3826069⟩,
  ⟨3538554,3826037⟩,
  ⟨3538517,3826004⟩,
  ⟨3538481,3825972⟩,
  ⟨3538445,3825940⟩,
  ⟨3538408,3825907⟩,
  ⟨3538372,3825875⟩,
  ⟨3538336,3825842⟩,
  ⟨3538299,3825810⟩,
  ⟨3538263,3825778⟩,
  ⟨3538227,3825745⟩,
  ⟨3538190,3825713⟩,
  ⟨3538154,3825680⟩,
  ⟨3538118,3825648⟩,
  ⟨3538081,3825616⟩,
  ⟨3538045,3825583⟩,
  ⟨3538009,3825551⟩,
  ⟨3537973,3825519⟩,
  ⟨3537936,3825486⟩,
  ⟨3537900,3825454⟩,
  ⟨3537864,3825421⟩,
  ⟨3537827,3825389⟩,
  ⟨3537791,3825357⟩,
  ⟨3537755,3825324⟩,
  ⟨3537718,3825292⟩,
  ⟨3537682,3825260⟩,
  ⟨3537646,3825227⟩,
  ⟨3537610,3825195⟩,
  ⟨3537573,3825162⟩,
  ⟨3537537,3825130⟩,
  ⟨3537501,3825098⟩,
  ⟨3537464,3825065⟩
]

theorem screenB585100Block15200_15232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15200 screenB585100Boundary15232 screenB585100Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15200 screenB585100Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15232_15264 : List CellEndpoint := [
  ⟨3537428,3825033⟩,
  ⟨3537392,3825001⟩,
  ⟨3537356,3824968⟩,
  ⟨3537319,3824936⟩,
  ⟨3537283,3824904⟩,
  ⟨3537247,3824871⟩,
  ⟨3537210,3824839⟩,
  ⟨3537174,3824807⟩,
  ⟨3537138,3824774⟩,
  ⟨3537102,3824742⟩,
  ⟨3537065,3824710⟩,
  ⟨3537029,3824677⟩,
  ⟨3536993,3824645⟩,
  ⟨3536957,3824613⟩,
  ⟨3536920,3824580⟩,
  ⟨3536884,3824548⟩,
  ⟨3536848,3824516⟩,
  ⟨3536812,3824483⟩,
  ⟨3536775,3824451⟩,
  ⟨3536739,3824419⟩,
  ⟨3536703,3824386⟩,
  ⟨3536667,3824354⟩,
  ⟨3536630,3824322⟩,
  ⟨3536594,3824290⟩,
  ⟨3536558,3824257⟩,
  ⟨3536522,3824225⟩,
  ⟨3536485,3824193⟩,
  ⟨3536449,3824160⟩,
  ⟨3536413,3824128⟩,
  ⟨3536377,3824096⟩,
  ⟨3536341,3824063⟩,
  ⟨3536304,3824031⟩
]

theorem screenB585100Block15232_15264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15232 screenB585100Boundary15264 screenB585100Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15232 screenB585100Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15264_15296 : List CellEndpoint := [
  ⟨3536268,3823999⟩,
  ⟨3536232,3823967⟩,
  ⟨3536196,3823934⟩,
  ⟨3536159,3823902⟩,
  ⟨3536123,3823870⟩,
  ⟨3536087,3823837⟩,
  ⟨3536051,3823805⟩,
  ⟨3536015,3823773⟩,
  ⟨3535978,3823741⟩,
  ⟨3535942,3823708⟩,
  ⟨3535906,3823676⟩,
  ⟨3535870,3823644⟩,
  ⟨3535834,3823612⟩,
  ⟨3535797,3823579⟩,
  ⟨3535761,3823547⟩,
  ⟨3535725,3823515⟩,
  ⟨3535689,3823483⟩,
  ⟨3535653,3823450⟩,
  ⟨3535616,3823418⟩,
  ⟨3535580,3823386⟩,
  ⟨3535544,3823354⟩,
  ⟨3535508,3823321⟩,
  ⟨3535472,3823289⟩,
  ⟨3535436,3823257⟩,
  ⟨3535399,3823225⟩,
  ⟨3535363,3823192⟩,
  ⟨3535327,3823160⟩,
  ⟨3535291,3823128⟩,
  ⟨3535255,3823096⟩,
  ⟨3535219,3823063⟩,
  ⟨3535182,3823031⟩,
  ⟨3535146,3822999⟩
]

theorem screenB585100Block15264_15296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15264 screenB585100Boundary15296 screenB585100Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15264 screenB585100Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15296_15328 : List CellEndpoint := [
  ⟨3535110,3822967⟩,
  ⟨3535074,3822934⟩,
  ⟨3535038,3822902⟩,
  ⟨3535002,3822870⟩,
  ⟨3534965,3822838⟩,
  ⟨3534929,3822806⟩,
  ⟨3534893,3822773⟩,
  ⟨3534857,3822741⟩,
  ⟨3534821,3822709⟩,
  ⟨3534785,3822677⟩,
  ⟨3534748,3822644⟩,
  ⟨3534712,3822612⟩,
  ⟨3534676,3822580⟩,
  ⟨3534640,3822548⟩,
  ⟨3534604,3822516⟩,
  ⟨3534568,3822483⟩,
  ⟨3534532,3822451⟩,
  ⟨3534495,3822419⟩,
  ⟨3534459,3822387⟩,
  ⟨3534423,3822355⟩,
  ⟨3534387,3822322⟩,
  ⟨3534351,3822290⟩,
  ⟨3534315,3822258⟩,
  ⟨3534279,3822226⟩,
  ⟨3534243,3822194⟩,
  ⟨3534206,3822162⟩,
  ⟨3534170,3822129⟩,
  ⟨3534134,3822097⟩,
  ⟨3534098,3822065⟩,
  ⟨3534062,3822033⟩,
  ⟨3534026,3822001⟩,
  ⟨3533990,3821968⟩
]

theorem screenB585100Block15296_15328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15296 screenB585100Boundary15328 screenB585100Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15296 screenB585100Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15328_15360 : List CellEndpoint := [
  ⟨3533954,3821936⟩,
  ⟨3533918,3821904⟩,
  ⟨3533881,3821872⟩,
  ⟨3533845,3821840⟩,
  ⟨3533809,3821808⟩,
  ⟨3533773,3821775⟩,
  ⟨3533737,3821743⟩,
  ⟨3533701,3821711⟩,
  ⟨3533665,3821679⟩,
  ⟨3533629,3821647⟩,
  ⟨3533593,3821615⟩,
  ⟨3533557,3821583⟩,
  ⟨3533520,3821550⟩,
  ⟨3533484,3821518⟩,
  ⟨3533448,3821486⟩,
  ⟨3533412,3821454⟩,
  ⟨3533376,3821422⟩,
  ⟨3533340,3821390⟩,
  ⟨3533304,3821358⟩,
  ⟨3533268,3821325⟩,
  ⟨3533232,3821293⟩,
  ⟨3533196,3821261⟩,
  ⟨3533160,3821229⟩,
  ⟨3533124,3821197⟩,
  ⟨3533088,3821165⟩,
  ⟨3533051,3821133⟩,
  ⟨3533015,3821101⟩,
  ⟨3532979,3821068⟩,
  ⟨3532943,3821036⟩,
  ⟨3532907,3821004⟩,
  ⟨3532871,3820972⟩,
  ⟨3532835,3820940⟩
]

theorem screenB585100Block15328_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15328 screenB585100Boundary15360 screenB585100Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15328 screenB585100Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14336_14400 : List CellEndpoint := screenB585100Rows14336_14368++screenB585100Rows14368_14400
theorem screenB585100Block14336_14400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary14400 screenB585100Rows14336_14400 :=
  screenB585100Block14336_14368.append screenB585100Block14368_14400

def screenB585100Rows14400_14464 : List CellEndpoint := screenB585100Rows14400_14432++screenB585100Rows14432_14464
theorem screenB585100Block14400_14464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14400 screenB585100Boundary14464 screenB585100Rows14400_14464 :=
  screenB585100Block14400_14432.append screenB585100Block14432_14464

def screenB585100Rows14336_14464 : List CellEndpoint := screenB585100Rows14336_14400++screenB585100Rows14400_14464
theorem screenB585100Block14336_14464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary14464 screenB585100Rows14336_14464 :=
  screenB585100Block14336_14400.append screenB585100Block14400_14464

def screenB585100Rows14464_14528 : List CellEndpoint := screenB585100Rows14464_14496++screenB585100Rows14496_14528
theorem screenB585100Block14464_14528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14464 screenB585100Boundary14528 screenB585100Rows14464_14528 :=
  screenB585100Block14464_14496.append screenB585100Block14496_14528

def screenB585100Rows14528_14592 : List CellEndpoint := screenB585100Rows14528_14560++screenB585100Rows14560_14592
theorem screenB585100Block14528_14592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14528 screenB585100Boundary14592 screenB585100Rows14528_14592 :=
  screenB585100Block14528_14560.append screenB585100Block14560_14592

def screenB585100Rows14464_14592 : List CellEndpoint := screenB585100Rows14464_14528++screenB585100Rows14528_14592
theorem screenB585100Block14464_14592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14464 screenB585100Boundary14592 screenB585100Rows14464_14592 :=
  screenB585100Block14464_14528.append screenB585100Block14528_14592

def screenB585100Rows14336_14592 : List CellEndpoint := screenB585100Rows14336_14464++screenB585100Rows14464_14592
theorem screenB585100Block14336_14592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary14592 screenB585100Rows14336_14592 :=
  screenB585100Block14336_14464.append screenB585100Block14464_14592

def screenB585100Rows14592_14656 : List CellEndpoint := screenB585100Rows14592_14624++screenB585100Rows14624_14656
theorem screenB585100Block14592_14656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14592 screenB585100Boundary14656 screenB585100Rows14592_14656 :=
  screenB585100Block14592_14624.append screenB585100Block14624_14656

def screenB585100Rows14656_14720 : List CellEndpoint := screenB585100Rows14656_14688++screenB585100Rows14688_14720
theorem screenB585100Block14656_14720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14656 screenB585100Boundary14720 screenB585100Rows14656_14720 :=
  screenB585100Block14656_14688.append screenB585100Block14688_14720

def screenB585100Rows14592_14720 : List CellEndpoint := screenB585100Rows14592_14656++screenB585100Rows14656_14720
theorem screenB585100Block14592_14720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14592 screenB585100Boundary14720 screenB585100Rows14592_14720 :=
  screenB585100Block14592_14656.append screenB585100Block14656_14720

def screenB585100Rows14720_14784 : List CellEndpoint := screenB585100Rows14720_14752++screenB585100Rows14752_14784
theorem screenB585100Block14720_14784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14720 screenB585100Boundary14784 screenB585100Rows14720_14784 :=
  screenB585100Block14720_14752.append screenB585100Block14752_14784

def screenB585100Rows14784_14848 : List CellEndpoint := screenB585100Rows14784_14816++screenB585100Rows14816_14848
theorem screenB585100Block14784_14848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14784 screenB585100Boundary14848 screenB585100Rows14784_14848 :=
  screenB585100Block14784_14816.append screenB585100Block14816_14848

def screenB585100Rows14720_14848 : List CellEndpoint := screenB585100Rows14720_14784++screenB585100Rows14784_14848
theorem screenB585100Block14720_14848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14720 screenB585100Boundary14848 screenB585100Rows14720_14848 :=
  screenB585100Block14720_14784.append screenB585100Block14784_14848

def screenB585100Rows14592_14848 : List CellEndpoint := screenB585100Rows14592_14720++screenB585100Rows14720_14848
theorem screenB585100Block14592_14848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14592 screenB585100Boundary14848 screenB585100Rows14592_14848 :=
  screenB585100Block14592_14720.append screenB585100Block14720_14848

def screenB585100Rows14336_14848 : List CellEndpoint := screenB585100Rows14336_14592++screenB585100Rows14592_14848
theorem screenB585100Block14336_14848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary14848 screenB585100Rows14336_14848 :=
  screenB585100Block14336_14592.append screenB585100Block14592_14848

def screenB585100Rows14848_14912 : List CellEndpoint := screenB585100Rows14848_14880++screenB585100Rows14880_14912
theorem screenB585100Block14848_14912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14848 screenB585100Boundary14912 screenB585100Rows14848_14912 :=
  screenB585100Block14848_14880.append screenB585100Block14880_14912

def screenB585100Rows14912_14976 : List CellEndpoint := screenB585100Rows14912_14944++screenB585100Rows14944_14976
theorem screenB585100Block14912_14976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14912 screenB585100Boundary14976 screenB585100Rows14912_14976 :=
  screenB585100Block14912_14944.append screenB585100Block14944_14976

def screenB585100Rows14848_14976 : List CellEndpoint := screenB585100Rows14848_14912++screenB585100Rows14912_14976
theorem screenB585100Block14848_14976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14848 screenB585100Boundary14976 screenB585100Rows14848_14976 :=
  screenB585100Block14848_14912.append screenB585100Block14912_14976

def screenB585100Rows14976_15040 : List CellEndpoint := screenB585100Rows14976_15008++screenB585100Rows15008_15040
theorem screenB585100Block14976_15040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14976 screenB585100Boundary15040 screenB585100Rows14976_15040 :=
  screenB585100Block14976_15008.append screenB585100Block15008_15040

def screenB585100Rows15040_15104 : List CellEndpoint := screenB585100Rows15040_15072++screenB585100Rows15072_15104
theorem screenB585100Block15040_15104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15040 screenB585100Boundary15104 screenB585100Rows15040_15104 :=
  screenB585100Block15040_15072.append screenB585100Block15072_15104

def screenB585100Rows14976_15104 : List CellEndpoint := screenB585100Rows14976_15040++screenB585100Rows15040_15104
theorem screenB585100Block14976_15104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14976 screenB585100Boundary15104 screenB585100Rows14976_15104 :=
  screenB585100Block14976_15040.append screenB585100Block15040_15104

def screenB585100Rows14848_15104 : List CellEndpoint := screenB585100Rows14848_14976++screenB585100Rows14976_15104
theorem screenB585100Block14848_15104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14848 screenB585100Boundary15104 screenB585100Rows14848_15104 :=
  screenB585100Block14848_14976.append screenB585100Block14976_15104

def screenB585100Rows15104_15168 : List CellEndpoint := screenB585100Rows15104_15136++screenB585100Rows15136_15168
theorem screenB585100Block15104_15168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15104 screenB585100Boundary15168 screenB585100Rows15104_15168 :=
  screenB585100Block15104_15136.append screenB585100Block15136_15168

def screenB585100Rows15168_15232 : List CellEndpoint := screenB585100Rows15168_15200++screenB585100Rows15200_15232
theorem screenB585100Block15168_15232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15168 screenB585100Boundary15232 screenB585100Rows15168_15232 :=
  screenB585100Block15168_15200.append screenB585100Block15200_15232

def screenB585100Rows15104_15232 : List CellEndpoint := screenB585100Rows15104_15168++screenB585100Rows15168_15232
theorem screenB585100Block15104_15232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15104 screenB585100Boundary15232 screenB585100Rows15104_15232 :=
  screenB585100Block15104_15168.append screenB585100Block15168_15232

def screenB585100Rows15232_15296 : List CellEndpoint := screenB585100Rows15232_15264++screenB585100Rows15264_15296
theorem screenB585100Block15232_15296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15232 screenB585100Boundary15296 screenB585100Rows15232_15296 :=
  screenB585100Block15232_15264.append screenB585100Block15264_15296

def screenB585100Rows15296_15360 : List CellEndpoint := screenB585100Rows15296_15328++screenB585100Rows15328_15360
theorem screenB585100Block15296_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15296 screenB585100Boundary15360 screenB585100Rows15296_15360 :=
  screenB585100Block15296_15328.append screenB585100Block15328_15360

def screenB585100Rows15232_15360 : List CellEndpoint := screenB585100Rows15232_15296++screenB585100Rows15296_15360
theorem screenB585100Block15232_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15232 screenB585100Boundary15360 screenB585100Rows15232_15360 :=
  screenB585100Block15232_15296.append screenB585100Block15296_15360

def screenB585100Rows15104_15360 : List CellEndpoint := screenB585100Rows15104_15232++screenB585100Rows15232_15360
theorem screenB585100Block15104_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15104 screenB585100Boundary15360 screenB585100Rows15104_15360 :=
  screenB585100Block15104_15232.append screenB585100Block15232_15360

def screenB585100Rows14848_15360 : List CellEndpoint := screenB585100Rows14848_15104++screenB585100Rows15104_15360
theorem screenB585100Block14848_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14848 screenB585100Boundary15360 screenB585100Rows14848_15360 :=
  screenB585100Block14848_15104.append screenB585100Block15104_15360

def screenB585100Rows14336_15360 : List CellEndpoint := screenB585100Rows14336_14848++screenB585100Rows14848_15360
theorem screenB585100Block14336_15360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary15360 screenB585100Rows14336_15360 :=
  screenB585100Block14336_14848.append screenB585100Block14848_15360

end V8.RealModel.ScreenGrid
