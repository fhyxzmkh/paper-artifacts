import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows14848_14880 : List CellEndpoint := [
  ⟨3104674,3428342⟩,
  ⟨3104632,3428306⟩,
  ⟨3104589,3428269⟩,
  ⟨3104547,3428233⟩,
  ⟨3104505,3428196⟩,
  ⟨3104462,3428159⟩,
  ⟨3104420,3428123⟩,
  ⟨3104378,3428086⟩,
  ⟨3104335,3428050⟩,
  ⟨3104293,3428013⟩,
  ⟨3104251,3427977⟩,
  ⟨3104209,3427940⟩,
  ⟨3104166,3427904⟩,
  ⟨3104124,3427867⟩,
  ⟨3104082,3427831⟩,
  ⟨3104039,3427794⟩,
  ⟨3103997,3427758⟩,
  ⟨3103955,3427721⟩,
  ⟨3103912,3427684⟩,
  ⟨3103870,3427648⟩,
  ⟨3103828,3427611⟩,
  ⟨3103786,3427575⟩,
  ⟨3103743,3427538⟩,
  ⟨3103701,3427502⟩,
  ⟨3103659,3427465⟩,
  ⟨3103616,3427429⟩,
  ⟨3103574,3427392⟩,
  ⟨3103532,3427356⟩,
  ⟨3103490,3427319⟩,
  ⟨3103447,3427283⟩,
  ⟨3103405,3427246⟩,
  ⟨3103363,3427210⟩
]

theorem screenA130300Block14848_14880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14848 screenA130300Boundary14880 screenA130300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14848 screenA130300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14880_14912 : List CellEndpoint := [
  ⟨3103321,3427173⟩,
  ⟨3103278,3427137⟩,
  ⟨3103236,3427100⟩,
  ⟨3103194,3427064⟩,
  ⟨3103152,3427027⟩,
  ⟨3103109,3426991⟩,
  ⟨3103067,3426954⟩,
  ⟨3103025,3426918⟩,
  ⟨3102983,3426881⟩,
  ⟨3102940,3426845⟩,
  ⟨3102898,3426808⟩,
  ⟨3102856,3426772⟩,
  ⟨3102814,3426735⟩,
  ⟨3102771,3426699⟩,
  ⟨3102729,3426663⟩,
  ⟨3102687,3426626⟩,
  ⟨3102645,3426590⟩,
  ⟨3102603,3426553⟩,
  ⟨3102560,3426517⟩,
  ⟨3102518,3426480⟩,
  ⟨3102476,3426444⟩,
  ⟨3102434,3426407⟩,
  ⟨3102392,3426371⟩,
  ⟨3102349,3426334⟩,
  ⟨3102307,3426298⟩,
  ⟨3102265,3426262⟩,
  ⟨3102223,3426225⟩,
  ⟨3102180,3426189⟩,
  ⟨3102138,3426152⟩,
  ⟨3102096,3426116⟩,
  ⟨3102054,3426079⟩,
  ⟨3102012,3426043⟩
]

theorem screenA130300Block14880_14912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14880 screenA130300Boundary14912 screenA130300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14880 screenA130300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14912_14944 : List CellEndpoint := [
  ⟨3101970,3426006⟩,
  ⟨3101927,3425970⟩,
  ⟨3101885,3425934⟩,
  ⟨3101843,3425897⟩,
  ⟨3101801,3425861⟩,
  ⟨3101759,3425824⟩,
  ⟨3101716,3425788⟩,
  ⟨3101674,3425752⟩,
  ⟨3101632,3425715⟩,
  ⟨3101590,3425679⟩,
  ⟨3101548,3425642⟩,
  ⟨3101506,3425606⟩,
  ⟨3101463,3425569⟩,
  ⟨3101421,3425533⟩,
  ⟨3101379,3425497⟩,
  ⟨3101337,3425460⟩,
  ⟨3101295,3425424⟩,
  ⟨3101252,3425387⟩,
  ⟨3101210,3425351⟩,
  ⟨3101168,3425315⟩,
  ⟨3101126,3425278⟩,
  ⟨3101084,3425242⟩,
  ⟨3101042,3425206⟩,
  ⟨3101000,3425169⟩,
  ⟨3100957,3425133⟩,
  ⟨3100915,3425096⟩,
  ⟨3100873,3425060⟩,
  ⟨3100831,3425024⟩,
  ⟨3100789,3424987⟩,
  ⟨3100747,3424951⟩,
  ⟨3100705,3424915⟩,
  ⟨3100662,3424878⟩
]

theorem screenA130300Block14912_14944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14912 screenA130300Boundary14944 screenA130300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14912 screenA130300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14944_14976 : List CellEndpoint := [
  ⟨3100620,3424842⟩,
  ⟨3100578,3424805⟩,
  ⟨3100536,3424769⟩,
  ⟨3100494,3424733⟩,
  ⟨3100452,3424696⟩,
  ⟨3100410,3424660⟩,
  ⟨3100367,3424624⟩,
  ⟨3100325,3424587⟩,
  ⟨3100283,3424551⟩,
  ⟨3100241,3424515⟩,
  ⟨3100199,3424478⟩,
  ⟨3100157,3424442⟩,
  ⟨3100115,3424406⟩,
  ⟨3100073,3424369⟩,
  ⟨3100031,3424333⟩,
  ⟨3099988,3424297⟩,
  ⟨3099946,3424260⟩,
  ⟨3099904,3424224⟩,
  ⟨3099862,3424188⟩,
  ⟨3099820,3424151⟩,
  ⟨3099778,3424115⟩,
  ⟨3099736,3424079⟩,
  ⟨3099694,3424042⟩,
  ⟨3099652,3424006⟩,
  ⟨3099610,3423970⟩,
  ⟨3099568,3423933⟩,
  ⟨3099525,3423897⟩,
  ⟨3099483,3423861⟩,
  ⟨3099441,3423825⟩,
  ⟨3099399,3423788⟩,
  ⟨3099357,3423752⟩,
  ⟨3099315,3423716⟩
]

theorem screenA130300Block14944_14976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14944 screenA130300Boundary14976 screenA130300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14944 screenA130300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14976_15008 : List CellEndpoint := [
  ⟨3099273,3423679⟩,
  ⟨3099231,3423643⟩,
  ⟨3099189,3423607⟩,
  ⟨3099147,3423570⟩,
  ⟨3099105,3423534⟩,
  ⟨3099063,3423498⟩,
  ⟨3099021,3423462⟩,
  ⟨3098979,3423425⟩,
  ⟨3098937,3423389⟩,
  ⟨3098895,3423353⟩,
  ⟨3098852,3423316⟩,
  ⟨3098810,3423280⟩,
  ⟨3098768,3423244⟩,
  ⟨3098726,3423208⟩,
  ⟨3098684,3423171⟩,
  ⟨3098642,3423135⟩,
  ⟨3098600,3423099⟩,
  ⟨3098558,3423063⟩,
  ⟨3098516,3423026⟩,
  ⟨3098474,3422990⟩,
  ⟨3098432,3422954⟩,
  ⟨3098390,3422918⟩,
  ⟨3098348,3422881⟩,
  ⟨3098306,3422845⟩,
  ⟨3098264,3422809⟩,
  ⟨3098222,3422773⟩,
  ⟨3098180,3422736⟩,
  ⟨3098138,3422700⟩,
  ⟨3098096,3422664⟩,
  ⟨3098054,3422628⟩,
  ⟨3098012,3422591⟩,
  ⟨3097970,3422555⟩
]

theorem screenA130300Block14976_15008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14976 screenA130300Boundary15008 screenA130300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 14976 screenA130300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15008_15040 : List CellEndpoint := [
  ⟨3097928,3422519⟩,
  ⟨3097886,3422483⟩,
  ⟨3097844,3422446⟩,
  ⟨3097802,3422410⟩,
  ⟨3097760,3422374⟩,
  ⟨3097718,3422338⟩,
  ⟨3097676,3422302⟩,
  ⟨3097634,3422265⟩,
  ⟨3097592,3422229⟩,
  ⟨3097550,3422193⟩,
  ⟨3097508,3422157⟩,
  ⟨3097466,3422121⟩,
  ⟨3097424,3422084⟩,
  ⟨3097382,3422048⟩,
  ⟨3097340,3422012⟩,
  ⟨3097298,3421976⟩,
  ⟨3097256,3421940⟩,
  ⟨3097214,3421903⟩,
  ⟨3097172,3421867⟩,
  ⟨3097130,3421831⟩,
  ⟨3097088,3421795⟩,
  ⟨3097046,3421759⟩,
  ⟨3097004,3421722⟩,
  ⟨3096962,3421686⟩,
  ⟨3096921,3421650⟩,
  ⟨3096879,3421614⟩,
  ⟨3096837,3421578⟩,
  ⟨3096795,3421542⟩,
  ⟨3096753,3421505⟩,
  ⟨3096711,3421469⟩,
  ⟨3096669,3421433⟩,
  ⟨3096627,3421397⟩
]

theorem screenA130300Block15008_15040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15008 screenA130300Boundary15040 screenA130300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15008 screenA130300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15040_15072 : List CellEndpoint := [
  ⟨3096585,3421361⟩,
  ⟨3096543,3421325⟩,
  ⟨3096501,3421288⟩,
  ⟨3096459,3421252⟩,
  ⟨3096417,3421216⟩,
  ⟨3096375,3421180⟩,
  ⟨3096333,3421144⟩,
  ⟨3096291,3421108⟩,
  ⟨3096250,3421071⟩,
  ⟨3096208,3421035⟩,
  ⟨3096166,3420999⟩,
  ⟨3096124,3420963⟩,
  ⟨3096082,3420927⟩,
  ⟨3096040,3420891⟩,
  ⟨3095998,3420855⟩,
  ⟨3095956,3420819⟩,
  ⟨3095914,3420782⟩,
  ⟨3095872,3420746⟩,
  ⟨3095830,3420710⟩,
  ⟨3095789,3420674⟩,
  ⟨3095747,3420638⟩,
  ⟨3095705,3420602⟩,
  ⟨3095663,3420566⟩,
  ⟨3095621,3420530⟩,
  ⟨3095579,3420493⟩,
  ⟨3095537,3420457⟩,
  ⟨3095495,3420421⟩,
  ⟨3095453,3420385⟩,
  ⟨3095412,3420349⟩,
  ⟨3095370,3420313⟩,
  ⟨3095328,3420277⟩,
  ⟨3095286,3420241⟩
]

theorem screenA130300Block15040_15072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15040 screenA130300Boundary15072 screenA130300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15040 screenA130300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15072_15104 : List CellEndpoint := [
  ⟨3095244,3420205⟩,
  ⟨3095202,3420168⟩,
  ⟨3095160,3420132⟩,
  ⟨3095118,3420096⟩,
  ⟨3095077,3420060⟩,
  ⟨3095035,3420024⟩,
  ⟨3094993,3419988⟩,
  ⟨3094951,3419952⟩,
  ⟨3094909,3419916⟩,
  ⟨3094867,3419880⟩,
  ⟨3094825,3419844⟩,
  ⟨3094784,3419808⟩,
  ⟨3094742,3419772⟩,
  ⟨3094700,3419735⟩,
  ⟨3094658,3419699⟩,
  ⟨3094616,3419663⟩,
  ⟨3094574,3419627⟩,
  ⟨3094532,3419591⟩,
  ⟨3094491,3419555⟩,
  ⟨3094449,3419519⟩,
  ⟨3094407,3419483⟩,
  ⟨3094365,3419447⟩,
  ⟨3094323,3419411⟩,
  ⟨3094281,3419375⟩,
  ⟨3094240,3419339⟩,
  ⟨3094198,3419303⟩,
  ⟨3094156,3419267⟩,
  ⟨3094114,3419231⟩,
  ⟨3094072,3419195⟩,
  ⟨3094030,3419159⟩,
  ⟨3093989,3419123⟩,
  ⟨3093947,3419087⟩
]

theorem screenA130300Block15072_15104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15072 screenA130300Boundary15104 screenA130300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15072 screenA130300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15104_15136 : List CellEndpoint := [
  ⟨3093905,3419051⟩,
  ⟨3093863,3419015⟩,
  ⟨3093821,3418979⟩,
  ⟨3093779,3418942⟩,
  ⟨3093738,3418906⟩,
  ⟨3093696,3418870⟩,
  ⟨3093654,3418834⟩,
  ⟨3093612,3418798⟩,
  ⟨3093570,3418762⟩,
  ⟨3093529,3418726⟩,
  ⟨3093487,3418690⟩,
  ⟨3093445,3418654⟩,
  ⟨3093403,3418618⟩,
  ⟨3093362,3418582⟩,
  ⟨3093320,3418546⟩,
  ⟨3093278,3418510⟩,
  ⟨3093236,3418474⟩,
  ⟨3093194,3418438⟩,
  ⟨3093153,3418402⟩,
  ⟨3093111,3418366⟩,
  ⟨3093069,3418330⟩,
  ⟨3093027,3418294⟩,
  ⟨3092986,3418258⟩,
  ⟨3092944,3418222⟩,
  ⟨3092902,3418186⟩,
  ⟨3092860,3418150⟩,
  ⟨3092818,3418114⟩,
  ⟨3092777,3418078⟩,
  ⟨3092735,3418043⟩,
  ⟨3092693,3418007⟩,
  ⟨3092651,3417971⟩,
  ⟨3092610,3417935⟩
]

theorem screenA130300Block15104_15136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15104 screenA130300Boundary15136 screenA130300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15104 screenA130300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15136_15168 : List CellEndpoint := [
  ⟨3092568,3417899⟩,
  ⟨3092526,3417863⟩,
  ⟨3092484,3417827⟩,
  ⟨3092443,3417791⟩,
  ⟨3092401,3417755⟩,
  ⟨3092359,3417719⟩,
  ⟨3092317,3417683⟩,
  ⟨3092276,3417647⟩,
  ⟨3092234,3417611⟩,
  ⟨3092192,3417575⟩,
  ⟨3092151,3417539⟩,
  ⟨3092109,3417503⟩,
  ⟨3092067,3417467⟩,
  ⟨3092025,3417431⟩,
  ⟨3091984,3417395⟩,
  ⟨3091942,3417359⟩,
  ⟨3091900,3417323⟩,
  ⟨3091858,3417288⟩,
  ⟨3091817,3417252⟩,
  ⟨3091775,3417216⟩,
  ⟨3091733,3417180⟩,
  ⟨3091692,3417144⟩,
  ⟨3091650,3417108⟩,
  ⟨3091608,3417072⟩,
  ⟨3091567,3417036⟩,
  ⟨3091525,3417000⟩,
  ⟨3091483,3416964⟩,
  ⟨3091441,3416928⟩,
  ⟨3091400,3416892⟩,
  ⟨3091358,3416857⟩,
  ⟨3091316,3416821⟩,
  ⟨3091275,3416785⟩
]

theorem screenA130300Block15136_15168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15136 screenA130300Boundary15168 screenA130300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15136 screenA130300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15168_15200 : List CellEndpoint := [
  ⟨3091233,3416749⟩,
  ⟨3091191,3416713⟩,
  ⟨3091150,3416677⟩,
  ⟨3091108,3416641⟩,
  ⟨3091066,3416605⟩,
  ⟨3091025,3416569⟩,
  ⟨3090983,3416533⟩,
  ⟨3090941,3416498⟩,
  ⟨3090900,3416462⟩,
  ⟨3090858,3416426⟩,
  ⟨3090816,3416390⟩,
  ⟨3090775,3416354⟩,
  ⟨3090733,3416318⟩,
  ⟨3090691,3416282⟩,
  ⟨3090650,3416246⟩,
  ⟨3090608,3416211⟩,
  ⟨3090566,3416175⟩,
  ⟨3090525,3416139⟩,
  ⟨3090483,3416103⟩,
  ⟨3090441,3416067⟩,
  ⟨3090400,3416031⟩,
  ⟨3090358,3415995⟩,
  ⟨3090316,3415960⟩,
  ⟨3090275,3415924⟩,
  ⟨3090233,3415888⟩,
  ⟨3090191,3415852⟩,
  ⟨3090150,3415816⟩,
  ⟨3090108,3415780⟩,
  ⟨3090067,3415744⟩,
  ⟨3090025,3415709⟩,
  ⟨3089983,3415673⟩,
  ⟨3089942,3415637⟩
]

theorem screenA130300Block15168_15200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15168 screenA130300Boundary15200 screenA130300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15168 screenA130300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15200_15232 : List CellEndpoint := [
  ⟨3089900,3415601⟩,
  ⟨3089858,3415565⟩,
  ⟨3089817,3415529⟩,
  ⟨3089775,3415494⟩,
  ⟨3089734,3415458⟩,
  ⟨3089692,3415422⟩,
  ⟨3089650,3415386⟩,
  ⟨3089609,3415350⟩,
  ⟨3089567,3415314⟩,
  ⟨3089525,3415279⟩,
  ⟨3089484,3415243⟩,
  ⟨3089442,3415207⟩,
  ⟨3089401,3415171⟩,
  ⟨3089359,3415135⟩,
  ⟨3089317,3415100⟩,
  ⟨3089276,3415064⟩,
  ⟨3089234,3415028⟩,
  ⟨3089193,3414992⟩,
  ⟨3089151,3414956⟩,
  ⟨3089109,3414921⟩,
  ⟨3089068,3414885⟩,
  ⟨3089026,3414849⟩,
  ⟨3088985,3414813⟩,
  ⟨3088943,3414777⟩,
  ⟨3088902,3414742⟩,
  ⟨3088860,3414706⟩,
  ⟨3088818,3414670⟩,
  ⟨3088777,3414634⟩,
  ⟨3088735,3414599⟩,
  ⟨3088694,3414563⟩,
  ⟨3088652,3414527⟩,
  ⟨3088611,3414491⟩
]

theorem screenA130300Block15200_15232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15200 screenA130300Boundary15232 screenA130300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15200 screenA130300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15232_15264 : List CellEndpoint := [
  ⟨3088569,3414455⟩,
  ⟨3088527,3414420⟩,
  ⟨3088486,3414384⟩,
  ⟨3088444,3414348⟩,
  ⟨3088403,3414312⟩,
  ⟨3088361,3414277⟩,
  ⟨3088320,3414241⟩,
  ⟨3088278,3414205⟩,
  ⟨3088237,3414169⟩,
  ⟨3088195,3414134⟩,
  ⟨3088154,3414098⟩,
  ⟨3088112,3414062⟩,
  ⟨3088070,3414026⟩,
  ⟨3088029,3413991⟩,
  ⟨3087987,3413955⟩,
  ⟨3087946,3413919⟩,
  ⟨3087904,3413883⟩,
  ⟨3087863,3413848⟩,
  ⟨3087821,3413812⟩,
  ⟨3087780,3413776⟩,
  ⟨3087738,3413740⟩,
  ⟨3087697,3413705⟩,
  ⟨3087655,3413669⟩,
  ⟨3087614,3413633⟩,
  ⟨3087572,3413598⟩,
  ⟨3087531,3413562⟩,
  ⟨3087489,3413526⟩,
  ⟨3087448,3413490⟩,
  ⟨3087406,3413455⟩,
  ⟨3087365,3413419⟩,
  ⟨3087323,3413383⟩,
  ⟨3087282,3413348⟩
]

theorem screenA130300Block15232_15264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15232 screenA130300Boundary15264 screenA130300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15232 screenA130300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15264_15296 : List CellEndpoint := [
  ⟨3087240,3413312⟩,
  ⟨3087199,3413276⟩,
  ⟨3087157,3413240⟩,
  ⟨3087116,3413205⟩,
  ⟨3087074,3413169⟩,
  ⟨3087033,3413133⟩,
  ⟨3086991,3413098⟩,
  ⟨3086950,3413062⟩,
  ⟨3086908,3413026⟩,
  ⟨3086867,3412991⟩,
  ⟨3086825,3412955⟩,
  ⟨3086784,3412919⟩,
  ⟨3086742,3412884⟩,
  ⟨3086701,3412848⟩,
  ⟨3086659,3412812⟩,
  ⟨3086618,3412776⟩,
  ⟨3086576,3412741⟩,
  ⟨3086535,3412705⟩,
  ⟨3086493,3412669⟩,
  ⟨3086452,3412634⟩,
  ⟨3086410,3412598⟩,
  ⟨3086369,3412562⟩,
  ⟨3086327,3412527⟩,
  ⟨3086286,3412491⟩,
  ⟨3086245,3412456⟩,
  ⟨3086203,3412420⟩,
  ⟨3086162,3412384⟩,
  ⟨3086120,3412349⟩,
  ⟨3086079,3412313⟩,
  ⟨3086037,3412277⟩,
  ⟨3085996,3412242⟩,
  ⟨3085954,3412206⟩
]

theorem screenA130300Block15264_15296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15264 screenA130300Boundary15296 screenA130300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15264 screenA130300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15296_15328 : List CellEndpoint := [
  ⟨3085913,3412170⟩,
  ⟨3085872,3412135⟩,
  ⟨3085830,3412099⟩,
  ⟨3085789,3412063⟩,
  ⟨3085747,3412028⟩,
  ⟨3085706,3411992⟩,
  ⟨3085664,3411957⟩,
  ⟨3085623,3411921⟩,
  ⟨3085582,3411885⟩,
  ⟨3085540,3411850⟩,
  ⟨3085499,3411814⟩,
  ⟨3085457,3411778⟩,
  ⟨3085416,3411743⟩,
  ⟨3085374,3411707⟩,
  ⟨3085333,3411672⟩,
  ⟨3085292,3411636⟩,
  ⟨3085250,3411600⟩,
  ⟨3085209,3411565⟩,
  ⟨3085167,3411529⟩,
  ⟨3085126,3411494⟩,
  ⟨3085085,3411458⟩,
  ⟨3085043,3411422⟩,
  ⟨3085002,3411387⟩,
  ⟨3084960,3411351⟩,
  ⟨3084919,3411316⟩,
  ⟨3084878,3411280⟩,
  ⟨3084836,3411244⟩,
  ⟨3084795,3411209⟩,
  ⟨3084753,3411173⟩,
  ⟨3084712,3411138⟩,
  ⟨3084671,3411102⟩,
  ⟨3084629,3411066⟩
]

theorem screenA130300Block15296_15328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15296 screenA130300Boundary15328 screenA130300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15296 screenA130300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15328_15360 : List CellEndpoint := [
  ⟨3084588,3411031⟩,
  ⟨3084546,3410995⟩,
  ⟨3084505,3410960⟩,
  ⟨3084464,3410924⟩,
  ⟨3084422,3410889⟩,
  ⟨3084381,3410853⟩,
  ⟨3084340,3410817⟩,
  ⟨3084298,3410782⟩,
  ⟨3084257,3410746⟩,
  ⟨3084216,3410711⟩,
  ⟨3084174,3410675⟩,
  ⟨3084133,3410640⟩,
  ⟨3084091,3410604⟩,
  ⟨3084050,3410569⟩,
  ⟨3084009,3410533⟩,
  ⟨3083967,3410497⟩,
  ⟨3083926,3410462⟩,
  ⟨3083885,3410426⟩,
  ⟨3083843,3410391⟩,
  ⟨3083802,3410355⟩,
  ⟨3083761,3410320⟩,
  ⟨3083719,3410284⟩,
  ⟨3083678,3410249⟩,
  ⟨3083637,3410213⟩,
  ⟨3083595,3410178⟩,
  ⟨3083554,3410142⟩,
  ⟨3083513,3410107⟩,
  ⟨3083471,3410071⟩,
  ⟨3083430,3410035⟩,
  ⟨3083389,3410000⟩,
  ⟨3083347,3409964⟩,
  ⟨3083306,3409929⟩
]

theorem screenA130300Block15328_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15328 screenA130300Boundary15360 screenA130300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15328 screenA130300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows14848_14912 : List CellEndpoint := screenA130300Rows14848_14880++screenA130300Rows14880_14912
theorem screenA130300Block14848_14912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14848 screenA130300Boundary14912 screenA130300Rows14848_14912 :=
  screenA130300Block14848_14880.append screenA130300Block14880_14912

def screenA130300Rows14912_14976 : List CellEndpoint := screenA130300Rows14912_14944++screenA130300Rows14944_14976
theorem screenA130300Block14912_14976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14912 screenA130300Boundary14976 screenA130300Rows14912_14976 :=
  screenA130300Block14912_14944.append screenA130300Block14944_14976

def screenA130300Rows14848_14976 : List CellEndpoint := screenA130300Rows14848_14912++screenA130300Rows14912_14976
theorem screenA130300Block14848_14976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14848 screenA130300Boundary14976 screenA130300Rows14848_14976 :=
  screenA130300Block14848_14912.append screenA130300Block14912_14976

def screenA130300Rows14976_15040 : List CellEndpoint := screenA130300Rows14976_15008++screenA130300Rows15008_15040
theorem screenA130300Block14976_15040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14976 screenA130300Boundary15040 screenA130300Rows14976_15040 :=
  screenA130300Block14976_15008.append screenA130300Block15008_15040

def screenA130300Rows15040_15104 : List CellEndpoint := screenA130300Rows15040_15072++screenA130300Rows15072_15104
theorem screenA130300Block15040_15104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15040 screenA130300Boundary15104 screenA130300Rows15040_15104 :=
  screenA130300Block15040_15072.append screenA130300Block15072_15104

def screenA130300Rows14976_15104 : List CellEndpoint := screenA130300Rows14976_15040++screenA130300Rows15040_15104
theorem screenA130300Block14976_15104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14976 screenA130300Boundary15104 screenA130300Rows14976_15104 :=
  screenA130300Block14976_15040.append screenA130300Block15040_15104

def screenA130300Rows14848_15104 : List CellEndpoint := screenA130300Rows14848_14976++screenA130300Rows14976_15104
theorem screenA130300Block14848_15104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14848 screenA130300Boundary15104 screenA130300Rows14848_15104 :=
  screenA130300Block14848_14976.append screenA130300Block14976_15104

def screenA130300Rows15104_15168 : List CellEndpoint := screenA130300Rows15104_15136++screenA130300Rows15136_15168
theorem screenA130300Block15104_15168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15104 screenA130300Boundary15168 screenA130300Rows15104_15168 :=
  screenA130300Block15104_15136.append screenA130300Block15136_15168

def screenA130300Rows15168_15232 : List CellEndpoint := screenA130300Rows15168_15200++screenA130300Rows15200_15232
theorem screenA130300Block15168_15232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15168 screenA130300Boundary15232 screenA130300Rows15168_15232 :=
  screenA130300Block15168_15200.append screenA130300Block15200_15232

def screenA130300Rows15104_15232 : List CellEndpoint := screenA130300Rows15104_15168++screenA130300Rows15168_15232
theorem screenA130300Block15104_15232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15104 screenA130300Boundary15232 screenA130300Rows15104_15232 :=
  screenA130300Block15104_15168.append screenA130300Block15168_15232

def screenA130300Rows15232_15296 : List CellEndpoint := screenA130300Rows15232_15264++screenA130300Rows15264_15296
theorem screenA130300Block15232_15296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15232 screenA130300Boundary15296 screenA130300Rows15232_15296 :=
  screenA130300Block15232_15264.append screenA130300Block15264_15296

def screenA130300Rows15296_15360 : List CellEndpoint := screenA130300Rows15296_15328++screenA130300Rows15328_15360
theorem screenA130300Block15296_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15296 screenA130300Boundary15360 screenA130300Rows15296_15360 :=
  screenA130300Block15296_15328.append screenA130300Block15328_15360

def screenA130300Rows15232_15360 : List CellEndpoint := screenA130300Rows15232_15296++screenA130300Rows15296_15360
theorem screenA130300Block15232_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15232 screenA130300Boundary15360 screenA130300Rows15232_15360 :=
  screenA130300Block15232_15296.append screenA130300Block15296_15360

def screenA130300Rows15104_15360 : List CellEndpoint := screenA130300Rows15104_15232++screenA130300Rows15232_15360
theorem screenA130300Block15104_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15104 screenA130300Boundary15360 screenA130300Rows15104_15360 :=
  screenA130300Block15104_15232.append screenA130300Block15232_15360

def screenA130300Rows14848_15360 : List CellEndpoint := screenA130300Rows14848_15104++screenA130300Rows15104_15360
theorem screenA130300Block14848_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14848 screenA130300Boundary15360 screenA130300Rows14848_15360 :=
  screenA130300Block14848_15104.append screenA130300Block15104_15360

end V8.RealModel.ScreenGrid
