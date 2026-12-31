import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows12800_12832 : List CellEndpoint := [
  ⟨3578300,3859960⟩,
  ⟨3578258,3859922⟩,
  ⟨3578216,3859884⟩,
  ⟨3578174,3859846⟩,
  ⟨3578132,3859808⟩,
  ⟨3578090,3859770⟩,
  ⟨3578048,3859731⟩,
  ⟨3578005,3859693⟩,
  ⟨3577963,3859655⟩,
  ⟨3577921,3859617⟩,
  ⟨3577879,3859579⟩,
  ⟨3577837,3859541⟩,
  ⟨3577795,3859502⟩,
  ⟨3577753,3859464⟩,
  ⟨3577711,3859426⟩,
  ⟨3577668,3859388⟩,
  ⟨3577626,3859350⟩,
  ⟨3577584,3859312⟩,
  ⟨3577542,3859274⟩,
  ⟨3577500,3859235⟩,
  ⟨3577458,3859197⟩,
  ⟨3577416,3859159⟩,
  ⟨3577374,3859121⟩,
  ⟨3577332,3859083⟩,
  ⟨3577289,3859045⟩,
  ⟨3577247,3859007⟩,
  ⟨3577205,3858969⟩,
  ⟨3577163,3858930⟩,
  ⟨3577121,3858892⟩,
  ⟨3577079,3858854⟩,
  ⟨3577037,3858816⟩,
  ⟨3576995,3858778⟩
]

theorem screenA482200Block12800_12832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12800 screenA482200Boundary12832 screenA482200Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12800 screenA482200Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12832_12864 : List CellEndpoint := [
  ⟨3576953,3858740⟩,
  ⟨3576911,3858702⟩,
  ⟨3576869,3858664⟩,
  ⟨3576827,3858626⟩,
  ⟨3576784,3858588⟩,
  ⟨3576742,3858550⟩,
  ⟨3576700,3858511⟩,
  ⟨3576658,3858473⟩,
  ⟨3576616,3858435⟩,
  ⟨3576574,3858397⟩,
  ⟨3576532,3858359⟩,
  ⟨3576490,3858321⟩,
  ⟨3576448,3858283⟩,
  ⟨3576406,3858245⟩,
  ⟨3576364,3858207⟩,
  ⟨3576322,3858169⟩,
  ⟨3576280,3858131⟩,
  ⟨3576238,3858093⟩,
  ⟨3576196,3858055⟩,
  ⟨3576154,3858017⟩,
  ⟨3576112,3857979⟩,
  ⟨3576070,3857940⟩,
  ⟨3576028,3857902⟩,
  ⟨3575986,3857864⟩,
  ⟨3575944,3857826⟩,
  ⟨3575902,3857788⟩,
  ⟨3575860,3857750⟩,
  ⟨3575818,3857712⟩,
  ⟨3575776,3857674⟩,
  ⟨3575734,3857636⟩,
  ⟨3575692,3857598⟩,
  ⟨3575650,3857560⟩
]

theorem screenA482200Block12832_12864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12832 screenA482200Boundary12864 screenA482200Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12832 screenA482200Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12864_12896 : List CellEndpoint := [
  ⟨3575608,3857522⟩,
  ⟨3575566,3857484⟩,
  ⟨3575524,3857446⟩,
  ⟨3575482,3857408⟩,
  ⟨3575440,3857370⟩,
  ⟨3575398,3857332⟩,
  ⟨3575356,3857294⟩,
  ⟨3575314,3857256⟩,
  ⟨3575272,3857218⟩,
  ⟨3575230,3857180⟩,
  ⟨3575188,3857142⟩,
  ⟨3575146,3857104⟩,
  ⟨3575104,3857066⟩,
  ⟨3575062,3857028⟩,
  ⟨3575020,3856990⟩,
  ⟨3574978,3856952⟩,
  ⟨3574936,3856914⟩,
  ⟨3574894,3856876⟩,
  ⟨3574852,3856838⟩,
  ⟨3574810,3856800⟩,
  ⟨3574768,3856762⟩,
  ⟨3574726,3856724⟩,
  ⟨3574684,3856687⟩,
  ⟨3574643,3856649⟩,
  ⟨3574601,3856611⟩,
  ⟨3574559,3856573⟩,
  ⟨3574517,3856535⟩,
  ⟨3574475,3856497⟩,
  ⟨3574433,3856459⟩,
  ⟨3574391,3856421⟩,
  ⟨3574349,3856383⟩,
  ⟨3574307,3856345⟩
]

theorem screenA482200Block12864_12896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12864 screenA482200Boundary12896 screenA482200Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12864 screenA482200Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12896_12928 : List CellEndpoint := [
  ⟨3574265,3856307⟩,
  ⟨3574223,3856269⟩,
  ⟨3574181,3856231⟩,
  ⟨3574139,3856193⟩,
  ⟨3574098,3856155⟩,
  ⟨3574056,3856117⟩,
  ⟨3574014,3856080⟩,
  ⟨3573972,3856042⟩,
  ⟨3573930,3856004⟩,
  ⟨3573888,3855966⟩,
  ⟨3573846,3855928⟩,
  ⟨3573804,3855890⟩,
  ⟨3573762,3855852⟩,
  ⟨3573721,3855814⟩,
  ⟨3573679,3855776⟩,
  ⟨3573637,3855738⟩,
  ⟨3573595,3855701⟩,
  ⟨3573553,3855663⟩,
  ⟨3573511,3855625⟩,
  ⟨3573469,3855587⟩,
  ⟨3573428,3855549⟩,
  ⟨3573386,3855511⟩,
  ⟨3573344,3855473⟩,
  ⟨3573302,3855435⟩,
  ⟨3573260,3855398⟩,
  ⟨3573218,3855360⟩,
  ⟨3573176,3855322⟩,
  ⟨3573135,3855284⟩,
  ⟨3573093,3855246⟩,
  ⟨3573051,3855208⟩,
  ⟨3573009,3855170⟩,
  ⟨3572967,3855133⟩
]

theorem screenA482200Block12896_12928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12896 screenA482200Boundary12928 screenA482200Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12896 screenA482200Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12928_12960 : List CellEndpoint := [
  ⟨3572925,3855095⟩,
  ⟨3572884,3855057⟩,
  ⟨3572842,3855019⟩,
  ⟨3572800,3854981⟩,
  ⟨3572758,3854943⟩,
  ⟨3572716,3854905⟩,
  ⟨3572674,3854868⟩,
  ⟨3572633,3854830⟩,
  ⟨3572591,3854792⟩,
  ⟨3572549,3854754⟩,
  ⟨3572507,3854716⟩,
  ⟨3572465,3854679⟩,
  ⟨3572424,3854641⟩,
  ⟨3572382,3854603⟩,
  ⟨3572340,3854565⟩,
  ⟨3572298,3854527⟩,
  ⟨3572256,3854489⟩,
  ⟨3572215,3854452⟩,
  ⟨3572173,3854414⟩,
  ⟨3572131,3854376⟩,
  ⟨3572089,3854338⟩,
  ⟨3572047,3854300⟩,
  ⟨3572006,3854263⟩,
  ⟨3571964,3854225⟩,
  ⟨3571922,3854187⟩,
  ⟨3571880,3854149⟩,
  ⟨3571839,3854112⟩,
  ⟨3571797,3854074⟩,
  ⟨3571755,3854036⟩,
  ⟨3571713,3853998⟩,
  ⟨3571672,3853960⟩,
  ⟨3571630,3853923⟩
]

theorem screenA482200Block12928_12960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12928 screenA482200Boundary12960 screenA482200Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12928 screenA482200Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12960_12992 : List CellEndpoint := [
  ⟨3571588,3853885⟩,
  ⟨3571546,3853847⟩,
  ⟨3571505,3853809⟩,
  ⟨3571463,3853772⟩,
  ⟨3571421,3853734⟩,
  ⟨3571379,3853696⟩,
  ⟨3571338,3853658⟩,
  ⟨3571296,3853621⟩,
  ⟨3571254,3853583⟩,
  ⟨3571212,3853545⟩,
  ⟨3571171,3853507⟩,
  ⟨3571129,3853470⟩,
  ⟨3571087,3853432⟩,
  ⟨3571046,3853394⟩,
  ⟨3571004,3853357⟩,
  ⟨3570962,3853319⟩,
  ⟨3570920,3853281⟩,
  ⟨3570879,3853243⟩,
  ⟨3570837,3853206⟩,
  ⟨3570795,3853168⟩,
  ⟨3570754,3853130⟩,
  ⟨3570712,3853092⟩,
  ⟨3570670,3853055⟩,
  ⟨3570628,3853017⟩,
  ⟨3570587,3852979⟩,
  ⟨3570545,3852942⟩,
  ⟨3570503,3852904⟩,
  ⟨3570462,3852866⟩,
  ⟨3570420,3852829⟩,
  ⟨3570378,3852791⟩,
  ⟨3570337,3852753⟩,
  ⟨3570295,3852716⟩
]

theorem screenA482200Block12960_12992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12960 screenA482200Boundary12992 screenA482200Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12960 screenA482200Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12992_13024 : List CellEndpoint := [
  ⟨3570253,3852678⟩,
  ⟨3570212,3852640⟩,
  ⟨3570170,3852602⟩,
  ⟨3570128,3852565⟩,
  ⟨3570087,3852527⟩,
  ⟨3570045,3852489⟩,
  ⟨3570003,3852452⟩,
  ⟨3569962,3852414⟩,
  ⟨3569920,3852376⟩,
  ⟨3569878,3852339⟩,
  ⟨3569837,3852301⟩,
  ⟨3569795,3852263⟩,
  ⟨3569753,3852226⟩,
  ⟨3569712,3852188⟩,
  ⟨3569670,3852151⟩,
  ⟨3569629,3852113⟩,
  ⟨3569587,3852075⟩,
  ⟨3569545,3852038⟩,
  ⟨3569504,3852000⟩,
  ⟨3569462,3851962⟩,
  ⟨3569420,3851925⟩,
  ⟨3569379,3851887⟩,
  ⟨3569337,3851849⟩,
  ⟨3569296,3851812⟩,
  ⟨3569254,3851774⟩,
  ⟨3569212,3851737⟩,
  ⟨3569171,3851699⟩,
  ⟨3569129,3851661⟩,
  ⟨3569088,3851624⟩,
  ⟨3569046,3851586⟩,
  ⟨3569004,3851549⟩,
  ⟨3568963,3851511⟩
]

theorem screenA482200Block12992_13024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12992 screenA482200Boundary13024 screenA482200Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12992 screenA482200Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13024_13056 : List CellEndpoint := [
  ⟨3568921,3851473⟩,
  ⟨3568880,3851436⟩,
  ⟨3568838,3851398⟩,
  ⟨3568797,3851361⟩,
  ⟨3568755,3851323⟩,
  ⟨3568713,3851285⟩,
  ⟨3568672,3851248⟩,
  ⟨3568630,3851210⟩,
  ⟨3568589,3851173⟩,
  ⟨3568547,3851135⟩,
  ⟨3568506,3851097⟩,
  ⟨3568464,3851060⟩,
  ⟨3568422,3851022⟩,
  ⟨3568381,3850985⟩,
  ⟨3568339,3850947⟩,
  ⟨3568298,3850910⟩,
  ⟨3568256,3850872⟩,
  ⟨3568215,3850835⟩,
  ⟨3568173,3850797⟩,
  ⟨3568132,3850759⟩,
  ⟨3568090,3850722⟩,
  ⟨3568049,3850684⟩,
  ⟨3568007,3850647⟩,
  ⟨3567965,3850609⟩,
  ⟨3567924,3850572⟩,
  ⟨3567882,3850534⟩,
  ⟨3567841,3850497⟩,
  ⟨3567799,3850459⟩,
  ⟨3567758,3850422⟩,
  ⟨3567716,3850384⟩,
  ⟨3567675,3850347⟩,
  ⟨3567633,3850309⟩
]

theorem screenA482200Block13024_13056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13024 screenA482200Boundary13056 screenA482200Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13024 screenA482200Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13056_13088 : List CellEndpoint := [
  ⟨3567592,3850271⟩,
  ⟨3567550,3850234⟩,
  ⟨3567509,3850196⟩,
  ⟨3567467,3850159⟩,
  ⟨3567426,3850121⟩,
  ⟨3567384,3850084⟩,
  ⟨3567343,3850046⟩,
  ⟨3567301,3850009⟩,
  ⟨3567260,3849971⟩,
  ⟨3567218,3849934⟩,
  ⟨3567177,3849896⟩,
  ⟨3567135,3849859⟩,
  ⟨3567094,3849821⟩,
  ⟨3567052,3849784⟩,
  ⟨3567011,3849746⟩,
  ⟨3566969,3849709⟩,
  ⟨3566928,3849672⟩,
  ⟨3566886,3849634⟩,
  ⟨3566845,3849597⟩,
  ⟨3566804,3849559⟩,
  ⟨3566762,3849522⟩,
  ⟨3566721,3849484⟩,
  ⟨3566679,3849447⟩,
  ⟨3566638,3849409⟩,
  ⟨3566596,3849372⟩,
  ⟨3566555,3849334⟩,
  ⟨3566513,3849297⟩,
  ⟨3566472,3849259⟩,
  ⟨3566430,3849222⟩,
  ⟨3566389,3849185⟩,
  ⟨3566348,3849147⟩,
  ⟨3566306,3849110⟩
]

theorem screenA482200Block13056_13088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13056 screenA482200Boundary13088 screenA482200Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13056 screenA482200Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13088_13120 : List CellEndpoint := [
  ⟨3566265,3849072⟩,
  ⟨3566223,3849035⟩,
  ⟨3566182,3848997⟩,
  ⟨3566140,3848960⟩,
  ⟨3566099,3848923⟩,
  ⟨3566058,3848885⟩,
  ⟨3566016,3848848⟩,
  ⟨3565975,3848810⟩,
  ⟨3565933,3848773⟩,
  ⟨3565892,3848735⟩,
  ⟨3565851,3848698⟩,
  ⟨3565809,3848661⟩,
  ⟨3565768,3848623⟩,
  ⟨3565726,3848586⟩,
  ⟨3565685,3848548⟩,
  ⟨3565644,3848511⟩,
  ⟨3565602,3848474⟩,
  ⟨3565561,3848436⟩,
  ⟨3565519,3848399⟩,
  ⟨3565478,3848361⟩,
  ⟨3565437,3848324⟩,
  ⟨3565395,3848287⟩,
  ⟨3565354,3848249⟩,
  ⟨3565312,3848212⟩,
  ⟨3565271,3848174⟩,
  ⟨3565230,3848137⟩,
  ⟨3565188,3848100⟩,
  ⟨3565147,3848062⟩,
  ⟨3565106,3848025⟩,
  ⟨3565064,3847988⟩,
  ⟨3565023,3847950⟩,
  ⟨3564982,3847913⟩
]

theorem screenA482200Block13088_13120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13088 screenA482200Boundary13120 screenA482200Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13088 screenA482200Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13120_13152 : List CellEndpoint := [
  ⟨3564940,3847876⟩,
  ⟨3564899,3847838⟩,
  ⟨3564857,3847801⟩,
  ⟨3564816,3847764⟩,
  ⟨3564775,3847726⟩,
  ⟨3564733,3847689⟩,
  ⟨3564692,3847651⟩,
  ⟨3564651,3847614⟩,
  ⟨3564609,3847577⟩,
  ⟨3564568,3847539⟩,
  ⟨3564527,3847502⟩,
  ⟨3564485,3847465⟩,
  ⟨3564444,3847427⟩,
  ⟨3564403,3847390⟩,
  ⟨3564361,3847353⟩,
  ⟨3564320,3847316⟩,
  ⟨3564279,3847278⟩,
  ⟨3564238,3847241⟩,
  ⟨3564196,3847204⟩,
  ⟨3564155,3847166⟩,
  ⟨3564114,3847129⟩,
  ⟨3564072,3847092⟩,
  ⟨3564031,3847054⟩,
  ⟨3563990,3847017⟩,
  ⟨3563948,3846980⟩,
  ⟨3563907,3846942⟩,
  ⟨3563866,3846905⟩,
  ⟨3563825,3846868⟩,
  ⟨3563783,3846831⟩,
  ⟨3563742,3846793⟩,
  ⟨3563701,3846756⟩,
  ⟨3563660,3846719⟩
]

theorem screenA482200Block13120_13152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13120 screenA482200Boundary13152 screenA482200Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13120 screenA482200Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13152_13184 : List CellEndpoint := [
  ⟨3563618,3846681⟩,
  ⟨3563577,3846644⟩,
  ⟨3563536,3846607⟩,
  ⟨3563494,3846570⟩,
  ⟨3563453,3846532⟩,
  ⟨3563412,3846495⟩,
  ⟨3563371,3846458⟩,
  ⟨3563329,3846421⟩,
  ⟨3563288,3846383⟩,
  ⟨3563247,3846346⟩,
  ⟨3563206,3846309⟩,
  ⟨3563164,3846272⟩,
  ⟨3563123,3846234⟩,
  ⟨3563082,3846197⟩,
  ⟨3563041,3846160⟩,
  ⟨3563000,3846123⟩,
  ⟨3562958,3846085⟩,
  ⟨3562917,3846048⟩,
  ⟨3562876,3846011⟩,
  ⟨3562835,3845974⟩,
  ⟨3562793,3845936⟩,
  ⟨3562752,3845899⟩,
  ⟨3562711,3845862⟩,
  ⟨3562670,3845825⟩,
  ⟨3562629,3845788⟩,
  ⟨3562587,3845750⟩,
  ⟨3562546,3845713⟩,
  ⟨3562505,3845676⟩,
  ⟨3562464,3845639⟩,
  ⟨3562423,3845602⟩,
  ⟨3562381,3845564⟩,
  ⟨3562340,3845527⟩
]

theorem screenA482200Block13152_13184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13152 screenA482200Boundary13184 screenA482200Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13152 screenA482200Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13184_13216 : List CellEndpoint := [
  ⟨3562299,3845490⟩,
  ⟨3562258,3845453⟩,
  ⟨3562217,3845416⟩,
  ⟨3562175,3845378⟩,
  ⟨3562134,3845341⟩,
  ⟨3562093,3845304⟩,
  ⟨3562052,3845267⟩,
  ⟨3562011,3845230⟩,
  ⟨3561970,3845193⟩,
  ⟨3561928,3845155⟩,
  ⟨3561887,3845118⟩,
  ⟨3561846,3845081⟩,
  ⟨3561805,3845044⟩,
  ⟨3561764,3845007⟩,
  ⟨3561723,3844969⟩,
  ⟨3561681,3844932⟩,
  ⟨3561640,3844895⟩,
  ⟨3561599,3844858⟩,
  ⟨3561558,3844821⟩,
  ⟨3561517,3844784⟩,
  ⟨3561476,3844747⟩,
  ⟨3561435,3844709⟩,
  ⟨3561393,3844672⟩,
  ⟨3561352,3844635⟩,
  ⟨3561311,3844598⟩,
  ⟨3561270,3844561⟩,
  ⟨3561229,3844524⟩,
  ⟨3561188,3844487⟩,
  ⟨3561147,3844450⟩,
  ⟨3561106,3844412⟩,
  ⟨3561064,3844375⟩,
  ⟨3561023,3844338⟩
]

theorem screenA482200Block13184_13216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13184 screenA482200Boundary13216 screenA482200Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13184 screenA482200Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13216_13248 : List CellEndpoint := [
  ⟨3560982,3844301⟩,
  ⟨3560941,3844264⟩,
  ⟨3560900,3844227⟩,
  ⟨3560859,3844190⟩,
  ⟨3560818,3844153⟩,
  ⟨3560777,3844115⟩,
  ⟨3560735,3844078⟩,
  ⟨3560694,3844041⟩,
  ⟨3560653,3844004⟩,
  ⟨3560612,3843967⟩,
  ⟨3560571,3843930⟩,
  ⟨3560530,3843893⟩,
  ⟨3560489,3843856⟩,
  ⟨3560448,3843819⟩,
  ⟨3560407,3843782⟩,
  ⟨3560366,3843745⟩,
  ⟨3560325,3843708⟩,
  ⟨3560283,3843670⟩,
  ⟨3560242,3843633⟩,
  ⟨3560201,3843596⟩,
  ⟨3560160,3843559⟩,
  ⟨3560119,3843522⟩,
  ⟨3560078,3843485⟩,
  ⟨3560037,3843448⟩,
  ⟨3559996,3843411⟩,
  ⟨3559955,3843374⟩,
  ⟨3559914,3843337⟩,
  ⟨3559873,3843300⟩,
  ⟨3559832,3843263⟩,
  ⟨3559791,3843226⟩,
  ⟨3559750,3843189⟩,
  ⟨3559709,3843152⟩
]

theorem screenA482200Block13216_13248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13216 screenA482200Boundary13248 screenA482200Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13216 screenA482200Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13248_13280 : List CellEndpoint := [
  ⟨3559668,3843115⟩,
  ⟨3559626,3843078⟩,
  ⟨3559585,3843041⟩,
  ⟨3559544,3843004⟩,
  ⟨3559503,3842967⟩,
  ⟨3559462,3842929⟩,
  ⟨3559421,3842892⟩,
  ⟨3559380,3842855⟩,
  ⟨3559339,3842818⟩,
  ⟨3559298,3842781⟩,
  ⟨3559257,3842744⟩,
  ⟨3559216,3842707⟩,
  ⟨3559175,3842670⟩,
  ⟨3559134,3842633⟩,
  ⟨3559093,3842596⟩,
  ⟨3559052,3842559⟩,
  ⟨3559011,3842522⟩,
  ⟨3558970,3842485⟩,
  ⟨3558929,3842448⟩,
  ⟨3558888,3842411⟩,
  ⟨3558847,3842374⟩,
  ⟨3558806,3842337⟩,
  ⟨3558765,3842300⟩,
  ⟨3558724,3842263⟩,
  ⟨3558683,3842226⟩,
  ⟨3558642,3842190⟩,
  ⟨3558601,3842153⟩,
  ⟨3558560,3842116⟩,
  ⟨3558519,3842079⟩,
  ⟨3558478,3842042⟩,
  ⟨3558437,3842005⟩,
  ⟨3558396,3841968⟩
]

theorem screenA482200Block13248_13280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13248 screenA482200Boundary13280 screenA482200Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13248 screenA482200Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13280_13312 : List CellEndpoint := [
  ⟨3558356,3841931⟩,
  ⟨3558315,3841894⟩,
  ⟨3558274,3841857⟩,
  ⟨3558233,3841820⟩,
  ⟨3558192,3841783⟩,
  ⟨3558151,3841746⟩,
  ⟨3558110,3841709⟩,
  ⟨3558069,3841672⟩,
  ⟨3558028,3841635⟩,
  ⟨3557987,3841598⟩,
  ⟨3557946,3841561⟩,
  ⟨3557905,3841524⟩,
  ⟨3557864,3841487⟩,
  ⟨3557823,3841451⟩,
  ⟨3557782,3841414⟩,
  ⟨3557741,3841377⟩,
  ⟨3557700,3841340⟩,
  ⟨3557660,3841303⟩,
  ⟨3557619,3841266⟩,
  ⟨3557578,3841229⟩,
  ⟨3557537,3841192⟩,
  ⟨3557496,3841155⟩,
  ⟨3557455,3841118⟩,
  ⟨3557414,3841081⟩,
  ⟨3557373,3841045⟩,
  ⟨3557332,3841008⟩,
  ⟨3557291,3840971⟩,
  ⟨3557251,3840934⟩,
  ⟨3557210,3840897⟩,
  ⟨3557169,3840860⟩,
  ⟨3557128,3840823⟩,
  ⟨3557087,3840786⟩
]

theorem screenA482200Block13280_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13280 screenA482200Boundary13312 screenA482200Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13280 screenA482200Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12800_12864 : List CellEndpoint := screenA482200Rows12800_12832++screenA482200Rows12832_12864
theorem screenA482200Block12800_12864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12800 screenA482200Boundary12864 screenA482200Rows12800_12864 :=
  screenA482200Block12800_12832.append screenA482200Block12832_12864

def screenA482200Rows12864_12928 : List CellEndpoint := screenA482200Rows12864_12896++screenA482200Rows12896_12928
theorem screenA482200Block12864_12928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12864 screenA482200Boundary12928 screenA482200Rows12864_12928 :=
  screenA482200Block12864_12896.append screenA482200Block12896_12928

def screenA482200Rows12800_12928 : List CellEndpoint := screenA482200Rows12800_12864++screenA482200Rows12864_12928
theorem screenA482200Block12800_12928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12800 screenA482200Boundary12928 screenA482200Rows12800_12928 :=
  screenA482200Block12800_12864.append screenA482200Block12864_12928

def screenA482200Rows12928_12992 : List CellEndpoint := screenA482200Rows12928_12960++screenA482200Rows12960_12992
theorem screenA482200Block12928_12992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12928 screenA482200Boundary12992 screenA482200Rows12928_12992 :=
  screenA482200Block12928_12960.append screenA482200Block12960_12992

def screenA482200Rows12992_13056 : List CellEndpoint := screenA482200Rows12992_13024++screenA482200Rows13024_13056
theorem screenA482200Block12992_13056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12992 screenA482200Boundary13056 screenA482200Rows12992_13056 :=
  screenA482200Block12992_13024.append screenA482200Block13024_13056

def screenA482200Rows12928_13056 : List CellEndpoint := screenA482200Rows12928_12992++screenA482200Rows12992_13056
theorem screenA482200Block12928_13056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12928 screenA482200Boundary13056 screenA482200Rows12928_13056 :=
  screenA482200Block12928_12992.append screenA482200Block12992_13056

def screenA482200Rows12800_13056 : List CellEndpoint := screenA482200Rows12800_12928++screenA482200Rows12928_13056
theorem screenA482200Block12800_13056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12800 screenA482200Boundary13056 screenA482200Rows12800_13056 :=
  screenA482200Block12800_12928.append screenA482200Block12928_13056

def screenA482200Rows13056_13120 : List CellEndpoint := screenA482200Rows13056_13088++screenA482200Rows13088_13120
theorem screenA482200Block13056_13120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13056 screenA482200Boundary13120 screenA482200Rows13056_13120 :=
  screenA482200Block13056_13088.append screenA482200Block13088_13120

def screenA482200Rows13120_13184 : List CellEndpoint := screenA482200Rows13120_13152++screenA482200Rows13152_13184
theorem screenA482200Block13120_13184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13120 screenA482200Boundary13184 screenA482200Rows13120_13184 :=
  screenA482200Block13120_13152.append screenA482200Block13152_13184

def screenA482200Rows13056_13184 : List CellEndpoint := screenA482200Rows13056_13120++screenA482200Rows13120_13184
theorem screenA482200Block13056_13184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13056 screenA482200Boundary13184 screenA482200Rows13056_13184 :=
  screenA482200Block13056_13120.append screenA482200Block13120_13184

def screenA482200Rows13184_13248 : List CellEndpoint := screenA482200Rows13184_13216++screenA482200Rows13216_13248
theorem screenA482200Block13184_13248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13184 screenA482200Boundary13248 screenA482200Rows13184_13248 :=
  screenA482200Block13184_13216.append screenA482200Block13216_13248

def screenA482200Rows13248_13312 : List CellEndpoint := screenA482200Rows13248_13280++screenA482200Rows13280_13312
theorem screenA482200Block13248_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13248 screenA482200Boundary13312 screenA482200Rows13248_13312 :=
  screenA482200Block13248_13280.append screenA482200Block13280_13312

def screenA482200Rows13184_13312 : List CellEndpoint := screenA482200Rows13184_13248++screenA482200Rows13248_13312
theorem screenA482200Block13184_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13184 screenA482200Boundary13312 screenA482200Rows13184_13312 :=
  screenA482200Block13184_13248.append screenA482200Block13248_13312

def screenA482200Rows13056_13312 : List CellEndpoint := screenA482200Rows13056_13184++screenA482200Rows13184_13312
theorem screenA482200Block13056_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13056 screenA482200Boundary13312 screenA482200Rows13056_13312 :=
  screenA482200Block13056_13184.append screenA482200Block13184_13312

def screenA482200Rows12800_13312 : List CellEndpoint := screenA482200Rows12800_13056++screenA482200Rows13056_13312
theorem screenA482200Block12800_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12800 screenA482200Boundary13312 screenA482200Rows12800_13312 :=
  screenA482200Block12800_13056.append screenA482200Block13056_13312

end V8.RealModel.ScreenGrid
