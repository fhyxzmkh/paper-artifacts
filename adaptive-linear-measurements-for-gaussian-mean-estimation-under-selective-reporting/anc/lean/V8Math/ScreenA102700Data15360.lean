import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows15360_15392 : List CellEndpoint := [
  ⟨3005059,3339926⟩,
  ⟨3005016,3339890⟩,
  ⟨3004974,3339854⟩,
  ⟨3004931,3339818⟩,
  ⟨3004889,3339781⟩,
  ⟨3004846,3339745⟩,
  ⟨3004804,3339709⟩,
  ⟨3004761,3339673⟩,
  ⟨3004719,3339637⟩,
  ⟨3004676,3339601⟩,
  ⟨3004634,3339565⟩,
  ⟨3004591,3339528⟩,
  ⟨3004549,3339492⟩,
  ⟨3004506,3339456⟩,
  ⟨3004464,3339420⟩,
  ⟨3004422,3339384⟩,
  ⟨3004379,3339348⟩,
  ⟨3004337,3339312⟩,
  ⟨3004294,3339276⟩,
  ⟨3004252,3339239⟩,
  ⟨3004209,3339203⟩,
  ⟨3004167,3339167⟩,
  ⟨3004124,3339131⟩,
  ⟨3004082,3339095⟩,
  ⟨3004040,3339059⟩,
  ⟨3003997,3339023⟩,
  ⟨3003955,3338987⟩,
  ⟨3003912,3338951⟩,
  ⟨3003870,3338914⟩,
  ⟨3003827,3338878⟩,
  ⟨3003785,3338842⟩,
  ⟨3003742,3338806⟩
]

theorem screenA102700Block15360_15392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15360 screenA102700Boundary15392 screenA102700Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15360 screenA102700Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15392_15424 : List CellEndpoint := [
  ⟨3003700,3338770⟩,
  ⟨3003658,3338734⟩,
  ⟨3003615,3338698⟩,
  ⟨3003573,3338662⟩,
  ⟨3003530,3338626⟩,
  ⟨3003488,3338590⟩,
  ⟨3003446,3338553⟩,
  ⟨3003403,3338517⟩,
  ⟨3003361,3338481⟩,
  ⟨3003318,3338445⟩,
  ⟨3003276,3338409⟩,
  ⟨3003234,3338373⟩,
  ⟨3003191,3338337⟩,
  ⟨3003149,3338301⟩,
  ⟨3003106,3338265⟩,
  ⟨3003064,3338229⟩,
  ⟨3003022,3338193⟩,
  ⟨3002979,3338157⟩,
  ⟨3002937,3338121⟩,
  ⟨3002894,3338085⟩,
  ⟨3002852,3338048⟩,
  ⟨3002810,3338012⟩,
  ⟨3002767,3337976⟩,
  ⟨3002725,3337940⟩,
  ⟨3002682,3337904⟩,
  ⟨3002640,3337868⟩,
  ⟨3002598,3337832⟩,
  ⟨3002555,3337796⟩,
  ⟨3002513,3337760⟩,
  ⟨3002471,3337724⟩,
  ⟨3002428,3337688⟩,
  ⟨3002386,3337652⟩
]

theorem screenA102700Block15392_15424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15392 screenA102700Boundary15424 screenA102700Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15392 screenA102700Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15424_15456 : List CellEndpoint := [
  ⟨3002344,3337616⟩,
  ⟨3002301,3337580⟩,
  ⟨3002259,3337544⟩,
  ⟨3002216,3337508⟩,
  ⟨3002174,3337472⟩,
  ⟨3002132,3337436⟩,
  ⟨3002089,3337400⟩,
  ⟨3002047,3337364⟩,
  ⟨3002005,3337328⟩,
  ⟨3001962,3337292⟩,
  ⟨3001920,3337256⟩,
  ⟨3001878,3337220⟩,
  ⟨3001835,3337184⟩,
  ⟨3001793,3337148⟩,
  ⟨3001751,3337112⟩,
  ⟨3001708,3337076⟩,
  ⟨3001666,3337040⟩,
  ⟨3001624,3337004⟩,
  ⟨3001581,3336968⟩,
  ⟨3001539,3336932⟩,
  ⟨3001497,3336896⟩,
  ⟨3001454,3336860⟩,
  ⟨3001412,3336824⟩,
  ⟨3001370,3336788⟩,
  ⟨3001327,3336752⟩,
  ⟨3001285,3336716⟩,
  ⟨3001243,3336680⟩,
  ⟨3001201,3336644⟩,
  ⟨3001158,3336608⟩,
  ⟨3001116,3336572⟩,
  ⟨3001074,3336536⟩,
  ⟨3001031,3336500⟩
]

theorem screenA102700Block15424_15456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15424 screenA102700Boundary15456 screenA102700Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15424 screenA102700Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15456_15488 : List CellEndpoint := [
  ⟨3000989,3336464⟩,
  ⟨3000947,3336428⟩,
  ⟨3000904,3336392⟩,
  ⟨3000862,3336356⟩,
  ⟨3000820,3336320⟩,
  ⟨3000778,3336284⟩,
  ⟨3000735,3336248⟩,
  ⟨3000693,3336212⟩,
  ⟨3000651,3336176⟩,
  ⟨3000608,3336140⟩,
  ⟨3000566,3336104⟩,
  ⟨3000524,3336068⟩,
  ⟨3000482,3336032⟩,
  ⟨3000439,3335996⟩,
  ⟨3000397,3335960⟩,
  ⟨3000355,3335925⟩,
  ⟨3000312,3335889⟩,
  ⟨3000270,3335853⟩,
  ⟨3000228,3335817⟩,
  ⟨3000186,3335781⟩,
  ⟨3000143,3335745⟩,
  ⟨3000101,3335709⟩,
  ⟨3000059,3335673⟩,
  ⟨3000017,3335637⟩,
  ⟨2999974,3335601⟩,
  ⟨2999932,3335565⟩,
  ⟨2999890,3335529⟩,
  ⟨2999848,3335493⟩,
  ⟨2999805,3335457⟩,
  ⟨2999763,3335422⟩,
  ⟨2999721,3335386⟩,
  ⟨2999679,3335350⟩
]

theorem screenA102700Block15456_15488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15456 screenA102700Boundary15488 screenA102700Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15456 screenA102700Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15488_15520 : List CellEndpoint := [
  ⟨2999636,3335314⟩,
  ⟨2999594,3335278⟩,
  ⟨2999552,3335242⟩,
  ⟨2999510,3335206⟩,
  ⟨2999467,3335170⟩,
  ⟨2999425,3335134⟩,
  ⟨2999383,3335098⟩,
  ⟨2999341,3335063⟩,
  ⟨2999299,3335027⟩,
  ⟨2999256,3334991⟩,
  ⟨2999214,3334955⟩,
  ⟨2999172,3334919⟩,
  ⟨2999130,3334883⟩,
  ⟨2999088,3334847⟩,
  ⟨2999045,3334811⟩,
  ⟨2999003,3334775⟩,
  ⟨2998961,3334740⟩,
  ⟨2998919,3334704⟩,
  ⟨2998876,3334668⟩,
  ⟨2998834,3334632⟩,
  ⟨2998792,3334596⟩,
  ⟨2998750,3334560⟩,
  ⟨2998708,3334524⟩,
  ⟨2998665,3334489⟩,
  ⟨2998623,3334453⟩,
  ⟨2998581,3334417⟩,
  ⟨2998539,3334381⟩,
  ⟨2998497,3334345⟩,
  ⟨2998455,3334309⟩,
  ⟨2998412,3334273⟩,
  ⟨2998370,3334238⟩,
  ⟨2998328,3334202⟩
]

theorem screenA102700Block15488_15520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15488 screenA102700Boundary15520 screenA102700Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15488 screenA102700Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15520_15552 : List CellEndpoint := [
  ⟨2998286,3334166⟩,
  ⟨2998244,3334130⟩,
  ⟨2998201,3334094⟩,
  ⟨2998159,3334058⟩,
  ⟨2998117,3334023⟩,
  ⟨2998075,3333987⟩,
  ⟨2998033,3333951⟩,
  ⟨2997991,3333915⟩,
  ⟨2997948,3333879⟩,
  ⟨2997906,3333843⟩,
  ⟨2997864,3333808⟩,
  ⟨2997822,3333772⟩,
  ⟨2997780,3333736⟩,
  ⟨2997738,3333700⟩,
  ⟨2997695,3333664⟩,
  ⟨2997653,3333628⟩,
  ⟨2997611,3333593⟩,
  ⟨2997569,3333557⟩,
  ⟨2997527,3333521⟩,
  ⟨2997485,3333485⟩,
  ⟨2997443,3333449⟩,
  ⟨2997400,3333414⟩,
  ⟨2997358,3333378⟩,
  ⟨2997316,3333342⟩,
  ⟨2997274,3333306⟩,
  ⟨2997232,3333270⟩,
  ⟨2997190,3333235⟩,
  ⟨2997148,3333199⟩,
  ⟨2997105,3333163⟩,
  ⟨2997063,3333127⟩,
  ⟨2997021,3333091⟩,
  ⟨2996979,3333056⟩
]

theorem screenA102700Block15520_15552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15520 screenA102700Boundary15552 screenA102700Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15520 screenA102700Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15552_15584 : List CellEndpoint := [
  ⟨2996937,3333020⟩,
  ⟨2996895,3332984⟩,
  ⟨2996853,3332948⟩,
  ⟨2996811,3332913⟩,
  ⟨2996769,3332877⟩,
  ⟨2996726,3332841⟩,
  ⟨2996684,3332805⟩,
  ⟨2996642,3332770⟩,
  ⟨2996600,3332734⟩,
  ⟨2996558,3332698⟩,
  ⟨2996516,3332662⟩,
  ⟨2996474,3332626⟩,
  ⟨2996432,3332591⟩,
  ⟨2996390,3332555⟩,
  ⟨2996347,3332519⟩,
  ⟨2996305,3332483⟩,
  ⟨2996263,3332448⟩,
  ⟨2996221,3332412⟩,
  ⟨2996179,3332376⟩,
  ⟨2996137,3332340⟩,
  ⟨2996095,3332305⟩,
  ⟨2996053,3332269⟩,
  ⟨2996011,3332233⟩,
  ⟨2995969,3332198⟩,
  ⟨2995927,3332162⟩,
  ⟨2995885,3332126⟩,
  ⟨2995842,3332090⟩,
  ⟨2995800,3332055⟩,
  ⟨2995758,3332019⟩,
  ⟨2995716,3331983⟩,
  ⟨2995674,3331947⟩,
  ⟨2995632,3331912⟩
]

theorem screenA102700Block15552_15584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15552 screenA102700Boundary15584 screenA102700Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15552 screenA102700Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15584_15616 : List CellEndpoint := [
  ⟨2995590,3331876⟩,
  ⟨2995548,3331840⟩,
  ⟨2995506,3331805⟩,
  ⟨2995464,3331769⟩,
  ⟨2995422,3331733⟩,
  ⟨2995380,3331697⟩,
  ⟨2995338,3331662⟩,
  ⟨2995296,3331626⟩,
  ⟨2995254,3331590⟩,
  ⟨2995212,3331555⟩,
  ⟨2995170,3331519⟩,
  ⟨2995127,3331483⟩,
  ⟨2995085,3331448⟩,
  ⟨2995043,3331412⟩,
  ⟨2995001,3331376⟩,
  ⟨2994959,3331340⟩,
  ⟨2994917,3331305⟩,
  ⟨2994875,3331269⟩,
  ⟨2994833,3331233⟩,
  ⟨2994791,3331198⟩,
  ⟨2994749,3331162⟩,
  ⟨2994707,3331126⟩,
  ⟨2994665,3331091⟩,
  ⟨2994623,3331055⟩,
  ⟨2994581,3331019⟩,
  ⟨2994539,3330984⟩,
  ⟨2994497,3330948⟩,
  ⟨2994455,3330912⟩,
  ⟨2994413,3330877⟩,
  ⟨2994371,3330841⟩,
  ⟨2994329,3330805⟩,
  ⟨2994287,3330770⟩
]

theorem screenA102700Block15584_15616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15584 screenA102700Boundary15616 screenA102700Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15584 screenA102700Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15616_15648 : List CellEndpoint := [
  ⟨2994245,3330734⟩,
  ⟨2994203,3330698⟩,
  ⟨2994161,3330663⟩,
  ⟨2994119,3330627⟩,
  ⟨2994077,3330591⟩,
  ⟨2994035,3330556⟩,
  ⟨2993993,3330520⟩,
  ⟨2993951,3330485⟩,
  ⟨2993909,3330449⟩,
  ⟨2993867,3330413⟩,
  ⟨2993825,3330378⟩,
  ⟨2993783,3330342⟩,
  ⟨2993741,3330306⟩,
  ⟨2993699,3330271⟩,
  ⟨2993657,3330235⟩,
  ⟨2993615,3330199⟩,
  ⟨2993573,3330164⟩,
  ⟨2993531,3330128⟩,
  ⟨2993489,3330093⟩,
  ⟨2993447,3330057⟩,
  ⟨2993405,3330021⟩,
  ⟨2993363,3329986⟩,
  ⟨2993322,3329950⟩,
  ⟨2993280,3329915⟩,
  ⟨2993238,3329879⟩,
  ⟨2993196,3329843⟩,
  ⟨2993154,3329808⟩,
  ⟨2993112,3329772⟩,
  ⟨2993070,3329736⟩,
  ⟨2993028,3329701⟩,
  ⟨2992986,3329665⟩,
  ⟨2992944,3329630⟩
]

theorem screenA102700Block15616_15648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15616 screenA102700Boundary15648 screenA102700Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15616 screenA102700Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15648_15680 : List CellEndpoint := [
  ⟨2992902,3329594⟩,
  ⟨2992860,3329559⟩,
  ⟨2992818,3329523⟩,
  ⟨2992776,3329487⟩,
  ⟨2992734,3329452⟩,
  ⟨2992692,3329416⟩,
  ⟨2992650,3329381⟩,
  ⟨2992609,3329345⟩,
  ⟨2992567,3329309⟩,
  ⟨2992525,3329274⟩,
  ⟨2992483,3329238⟩,
  ⟨2992441,3329203⟩,
  ⟨2992399,3329167⟩,
  ⟨2992357,3329132⟩,
  ⟨2992315,3329096⟩,
  ⟨2992273,3329060⟩,
  ⟨2992231,3329025⟩,
  ⟨2992189,3328989⟩,
  ⟨2992147,3328954⟩,
  ⟨2992106,3328918⟩,
  ⟨2992064,3328883⟩,
  ⟨2992022,3328847⟩,
  ⟨2991980,3328812⟩,
  ⟨2991938,3328776⟩,
  ⟨2991896,3328740⟩,
  ⟨2991854,3328705⟩,
  ⟨2991812,3328669⟩,
  ⟨2991770,3328634⟩,
  ⟨2991728,3328598⟩,
  ⟨2991687,3328563⟩,
  ⟨2991645,3328527⟩,
  ⟨2991603,3328492⟩
]

theorem screenA102700Block15648_15680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15648 screenA102700Boundary15680 screenA102700Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15648 screenA102700Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15680_15712 : List CellEndpoint := [
  ⟨2991561,3328456⟩,
  ⟨2991519,3328421⟩,
  ⟨2991477,3328385⟩,
  ⟨2991435,3328350⟩,
  ⟨2991393,3328314⟩,
  ⟨2991352,3328279⟩,
  ⟨2991310,3328243⟩,
  ⟨2991268,3328208⟩,
  ⟨2991226,3328172⟩,
  ⟨2991184,3328136⟩,
  ⟨2991142,3328101⟩,
  ⟨2991100,3328065⟩,
  ⟨2991058,3328030⟩,
  ⟨2991017,3327994⟩,
  ⟨2990975,3327959⟩,
  ⟨2990933,3327923⟩,
  ⟨2990891,3327888⟩,
  ⟨2990849,3327852⟩,
  ⟨2990807,3327817⟩,
  ⟨2990765,3327781⟩,
  ⟨2990724,3327746⟩,
  ⟨2990682,3327710⟩,
  ⟨2990640,3327675⟩,
  ⟨2990598,3327639⟩,
  ⟨2990556,3327604⟩,
  ⟨2990514,3327569⟩,
  ⟨2990472,3327533⟩,
  ⟨2990431,3327498⟩,
  ⟨2990389,3327462⟩,
  ⟨2990347,3327427⟩,
  ⟨2990305,3327391⟩,
  ⟨2990263,3327356⟩
]

theorem screenA102700Block15680_15712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15680 screenA102700Boundary15712 screenA102700Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15680 screenA102700Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15712_15744 : List CellEndpoint := [
  ⟨2990221,3327320⟩,
  ⟨2990180,3327285⟩,
  ⟨2990138,3327249⟩,
  ⟨2990096,3327214⟩,
  ⟨2990054,3327178⟩,
  ⟨2990012,3327143⟩,
  ⟨2989971,3327107⟩,
  ⟨2989929,3327072⟩,
  ⟨2989887,3327037⟩,
  ⟨2989845,3327001⟩,
  ⟨2989803,3326966⟩,
  ⟨2989761,3326930⟩,
  ⟨2989720,3326895⟩,
  ⟨2989678,3326859⟩,
  ⟨2989636,3326824⟩,
  ⟨2989594,3326788⟩,
  ⟨2989552,3326753⟩,
  ⟨2989511,3326718⟩,
  ⟨2989469,3326682⟩,
  ⟨2989427,3326647⟩,
  ⟨2989385,3326611⟩,
  ⟨2989344,3326576⟩,
  ⟨2989302,3326540⟩,
  ⟨2989260,3326505⟩,
  ⟨2989218,3326470⟩,
  ⟨2989176,3326434⟩,
  ⟨2989135,3326399⟩,
  ⟨2989093,3326363⟩,
  ⟨2989051,3326328⟩,
  ⟨2989009,3326292⟩,
  ⟨2988968,3326257⟩,
  ⟨2988926,3326222⟩
]

theorem screenA102700Block15712_15744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15712 screenA102700Boundary15744 screenA102700Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15712 screenA102700Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15744_15776 : List CellEndpoint := [
  ⟨2988884,3326186⟩,
  ⟨2988842,3326151⟩,
  ⟨2988800,3326115⟩,
  ⟨2988759,3326080⟩,
  ⟨2988717,3326045⟩,
  ⟨2988675,3326009⟩,
  ⟨2988633,3325974⟩,
  ⟨2988592,3325938⟩,
  ⟨2988550,3325903⟩,
  ⟨2988508,3325868⟩,
  ⟨2988466,3325832⟩,
  ⟨2988425,3325797⟩,
  ⟨2988383,3325761⟩,
  ⟨2988341,3325726⟩,
  ⟨2988299,3325691⟩,
  ⟨2988258,3325655⟩,
  ⟨2988216,3325620⟩,
  ⟨2988174,3325585⟩,
  ⟨2988132,3325549⟩,
  ⟨2988091,3325514⟩,
  ⟨2988049,3325478⟩,
  ⟨2988007,3325443⟩,
  ⟨2987966,3325408⟩,
  ⟨2987924,3325372⟩,
  ⟨2987882,3325337⟩,
  ⟨2987840,3325302⟩,
  ⟨2987799,3325266⟩,
  ⟨2987757,3325231⟩,
  ⟨2987715,3325196⟩,
  ⟨2987674,3325160⟩,
  ⟨2987632,3325125⟩,
  ⟨2987590,3325090⟩
]

theorem screenA102700Block15744_15776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15744 screenA102700Boundary15776 screenA102700Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15744 screenA102700Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15776_15808 : List CellEndpoint := [
  ⟨2987548,3325054⟩,
  ⟨2987507,3325019⟩,
  ⟨2987465,3324984⟩,
  ⟨2987423,3324948⟩,
  ⟨2987382,3324913⟩,
  ⟨2987340,3324877⟩,
  ⟨2987298,3324842⟩,
  ⟨2987257,3324807⟩,
  ⟨2987215,3324771⟩,
  ⟨2987173,3324736⟩,
  ⟨2987131,3324701⟩,
  ⟨2987090,3324666⟩,
  ⟨2987048,3324630⟩,
  ⟨2987006,3324595⟩,
  ⟨2986965,3324560⟩,
  ⟨2986923,3324524⟩,
  ⟨2986881,3324489⟩,
  ⟨2986840,3324454⟩,
  ⟨2986798,3324418⟩,
  ⟨2986756,3324383⟩,
  ⟨2986715,3324348⟩,
  ⟨2986673,3324312⟩,
  ⟨2986631,3324277⟩,
  ⟨2986590,3324242⟩,
  ⟨2986548,3324206⟩,
  ⟨2986506,3324171⟩,
  ⟨2986465,3324136⟩,
  ⟨2986423,3324101⟩,
  ⟨2986381,3324065⟩,
  ⟨2986340,3324030⟩,
  ⟨2986298,3323995⟩,
  ⟨2986256,3323959⟩
]

theorem screenA102700Block15776_15808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15776 screenA102700Boundary15808 screenA102700Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15776 screenA102700Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15808_15840 : List CellEndpoint := [
  ⟨2986215,3323924⟩,
  ⟨2986173,3323889⟩,
  ⟨2986131,3323854⟩,
  ⟨2986090,3323818⟩,
  ⟨2986048,3323783⟩,
  ⟨2986007,3323748⟩,
  ⟨2985965,3323712⟩,
  ⟨2985923,3323677⟩,
  ⟨2985882,3323642⟩,
  ⟨2985840,3323607⟩,
  ⟨2985798,3323571⟩,
  ⟨2985757,3323536⟩,
  ⟨2985715,3323501⟩,
  ⟨2985673,3323466⟩,
  ⟨2985632,3323430⟩,
  ⟨2985590,3323395⟩,
  ⟨2985549,3323360⟩,
  ⟨2985507,3323325⟩,
  ⟨2985465,3323289⟩,
  ⟨2985424,3323254⟩,
  ⟨2985382,3323219⟩,
  ⟨2985340,3323184⟩,
  ⟨2985299,3323148⟩,
  ⟨2985257,3323113⟩,
  ⟨2985216,3323078⟩,
  ⟨2985174,3323043⟩,
  ⟨2985132,3323007⟩,
  ⟨2985091,3322972⟩,
  ⟨2985049,3322937⟩,
  ⟨2985008,3322902⟩,
  ⟨2984966,3322866⟩,
  ⟨2984924,3322831⟩
]

theorem screenA102700Block15808_15840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15808 screenA102700Boundary15840 screenA102700Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15808 screenA102700Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15840_15872 : List CellEndpoint := [
  ⟨2984883,3322796⟩,
  ⟨2984841,3322761⟩,
  ⟨2984800,3322726⟩,
  ⟨2984758,3322690⟩,
  ⟨2984716,3322655⟩,
  ⟨2984675,3322620⟩,
  ⟨2984633,3322585⟩,
  ⟨2984592,3322550⟩,
  ⟨2984550,3322514⟩,
  ⟨2984509,3322479⟩,
  ⟨2984467,3322444⟩,
  ⟨2984425,3322409⟩,
  ⟨2984384,3322373⟩,
  ⟨2984342,3322338⟩,
  ⟨2984301,3322303⟩,
  ⟨2984259,3322268⟩,
  ⟨2984218,3322233⟩,
  ⟨2984176,3322197⟩,
  ⟨2984134,3322162⟩,
  ⟨2984093,3322127⟩,
  ⟨2984051,3322092⟩,
  ⟨2984010,3322057⟩,
  ⟨2983968,3322022⟩,
  ⟨2983927,3321986⟩,
  ⟨2983885,3321951⟩,
  ⟨2983843,3321916⟩,
  ⟨2983802,3321881⟩,
  ⟨2983760,3321846⟩,
  ⟨2983719,3321811⟩,
  ⟨2983677,3321775⟩,
  ⟨2983636,3321740⟩,
  ⟨2983594,3321705⟩
]

theorem screenA102700Block15840_15872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15840 screenA102700Boundary15872 screenA102700Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15840 screenA102700Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15360_15424 : List CellEndpoint := screenA102700Rows15360_15392++screenA102700Rows15392_15424
theorem screenA102700Block15360_15424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15360 screenA102700Boundary15424 screenA102700Rows15360_15424 :=
  screenA102700Block15360_15392.append screenA102700Block15392_15424

def screenA102700Rows15424_15488 : List CellEndpoint := screenA102700Rows15424_15456++screenA102700Rows15456_15488
theorem screenA102700Block15424_15488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15424 screenA102700Boundary15488 screenA102700Rows15424_15488 :=
  screenA102700Block15424_15456.append screenA102700Block15456_15488

def screenA102700Rows15360_15488 : List CellEndpoint := screenA102700Rows15360_15424++screenA102700Rows15424_15488
theorem screenA102700Block15360_15488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15360 screenA102700Boundary15488 screenA102700Rows15360_15488 :=
  screenA102700Block15360_15424.append screenA102700Block15424_15488

def screenA102700Rows15488_15552 : List CellEndpoint := screenA102700Rows15488_15520++screenA102700Rows15520_15552
theorem screenA102700Block15488_15552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15488 screenA102700Boundary15552 screenA102700Rows15488_15552 :=
  screenA102700Block15488_15520.append screenA102700Block15520_15552

def screenA102700Rows15552_15616 : List CellEndpoint := screenA102700Rows15552_15584++screenA102700Rows15584_15616
theorem screenA102700Block15552_15616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15552 screenA102700Boundary15616 screenA102700Rows15552_15616 :=
  screenA102700Block15552_15584.append screenA102700Block15584_15616

def screenA102700Rows15488_15616 : List CellEndpoint := screenA102700Rows15488_15552++screenA102700Rows15552_15616
theorem screenA102700Block15488_15616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15488 screenA102700Boundary15616 screenA102700Rows15488_15616 :=
  screenA102700Block15488_15552.append screenA102700Block15552_15616

def screenA102700Rows15360_15616 : List CellEndpoint := screenA102700Rows15360_15488++screenA102700Rows15488_15616
theorem screenA102700Block15360_15616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15360 screenA102700Boundary15616 screenA102700Rows15360_15616 :=
  screenA102700Block15360_15488.append screenA102700Block15488_15616

def screenA102700Rows15616_15680 : List CellEndpoint := screenA102700Rows15616_15648++screenA102700Rows15648_15680
theorem screenA102700Block15616_15680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15616 screenA102700Boundary15680 screenA102700Rows15616_15680 :=
  screenA102700Block15616_15648.append screenA102700Block15648_15680

def screenA102700Rows15680_15744 : List CellEndpoint := screenA102700Rows15680_15712++screenA102700Rows15712_15744
theorem screenA102700Block15680_15744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15680 screenA102700Boundary15744 screenA102700Rows15680_15744 :=
  screenA102700Block15680_15712.append screenA102700Block15712_15744

def screenA102700Rows15616_15744 : List CellEndpoint := screenA102700Rows15616_15680++screenA102700Rows15680_15744
theorem screenA102700Block15616_15744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15616 screenA102700Boundary15744 screenA102700Rows15616_15744 :=
  screenA102700Block15616_15680.append screenA102700Block15680_15744

def screenA102700Rows15744_15808 : List CellEndpoint := screenA102700Rows15744_15776++screenA102700Rows15776_15808
theorem screenA102700Block15744_15808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15744 screenA102700Boundary15808 screenA102700Rows15744_15808 :=
  screenA102700Block15744_15776.append screenA102700Block15776_15808

def screenA102700Rows15808_15872 : List CellEndpoint := screenA102700Rows15808_15840++screenA102700Rows15840_15872
theorem screenA102700Block15808_15872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15808 screenA102700Boundary15872 screenA102700Rows15808_15872 :=
  screenA102700Block15808_15840.append screenA102700Block15840_15872

def screenA102700Rows15744_15872 : List CellEndpoint := screenA102700Rows15744_15808++screenA102700Rows15808_15872
theorem screenA102700Block15744_15872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15744 screenA102700Boundary15872 screenA102700Rows15744_15872 :=
  screenA102700Block15744_15808.append screenA102700Block15808_15872

def screenA102700Rows15616_15872 : List CellEndpoint := screenA102700Rows15616_15744++screenA102700Rows15744_15872
theorem screenA102700Block15616_15872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15616 screenA102700Boundary15872 screenA102700Rows15616_15872 :=
  screenA102700Block15616_15744.append screenA102700Block15744_15872

def screenA102700Rows15360_15872 : List CellEndpoint := screenA102700Rows15360_15616++screenA102700Rows15616_15872
theorem screenA102700Block15360_15872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15360 screenA102700Boundary15872 screenA102700Rows15360_15872 :=
  screenA102700Block15360_15616.append screenA102700Block15616_15872

end V8.RealModel.ScreenGrid
