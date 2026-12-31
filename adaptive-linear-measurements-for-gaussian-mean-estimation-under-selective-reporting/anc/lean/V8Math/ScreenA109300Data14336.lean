import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows14336_14368 : List CellEndpoint := [
  ⟨3069871,3395539⟩,
  ⟨3069827,3395501⟩,
  ⟨3069783,3395463⟩,
  ⟨3069738,3395425⟩,
  ⟨3069694,3395387⟩,
  ⟨3069650,3395348⟩,
  ⟨3069606,3395310⟩,
  ⟨3069562,3395272⟩,
  ⟨3069518,3395234⟩,
  ⟨3069474,3395196⟩,
  ⟨3069429,3395158⟩,
  ⟨3069385,3395119⟩,
  ⟨3069341,3395081⟩,
  ⟨3069297,3395043⟩,
  ⟨3069253,3395005⟩,
  ⟨3069209,3394967⟩,
  ⟨3069165,3394929⟩,
  ⟨3069120,3394890⟩,
  ⟨3069076,3394852⟩,
  ⟨3069032,3394814⟩,
  ⟨3068988,3394776⟩,
  ⟨3068944,3394738⟩,
  ⟨3068900,3394700⟩,
  ⟨3068856,3394662⟩,
  ⟨3068812,3394623⟩,
  ⟨3068768,3394585⟩,
  ⟨3068723,3394547⟩,
  ⟨3068679,3394509⟩,
  ⟨3068635,3394471⟩,
  ⟨3068591,3394433⟩,
  ⟨3068547,3394395⟩,
  ⟨3068503,3394356⟩
]

theorem screenA109300Block14336_14368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary14368 screenA109300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14336 screenA109300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14368_14400 : List CellEndpoint := [
  ⟨3068459,3394318⟩,
  ⟨3068415,3394280⟩,
  ⟨3068371,3394242⟩,
  ⟨3068327,3394204⟩,
  ⟨3068283,3394166⟩,
  ⟨3068239,3394128⟩,
  ⟨3068194,3394090⟩,
  ⟨3068150,3394052⟩,
  ⟨3068106,3394014⟩,
  ⟨3068062,3393975⟩,
  ⟨3068018,3393937⟩,
  ⟨3067974,3393899⟩,
  ⟨3067930,3393861⟩,
  ⟨3067886,3393823⟩,
  ⟨3067842,3393785⟩,
  ⟨3067798,3393747⟩,
  ⟨3067754,3393709⟩,
  ⟨3067710,3393671⟩,
  ⟨3067666,3393633⟩,
  ⟨3067622,3393595⟩,
  ⟨3067578,3393556⟩,
  ⟨3067534,3393518⟩,
  ⟨3067490,3393480⟩,
  ⟨3067446,3393442⟩,
  ⟨3067401,3393404⟩,
  ⟨3067357,3393366⟩,
  ⟨3067313,3393328⟩,
  ⟨3067269,3393290⟩,
  ⟨3067225,3393252⟩,
  ⟨3067181,3393214⟩,
  ⟨3067137,3393176⟩,
  ⟨3067093,3393138⟩
]

theorem screenA109300Block14368_14400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14368 screenA109300Boundary14400 screenA109300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14368 screenA109300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14400_14432 : List CellEndpoint := [
  ⟨3067049,3393100⟩,
  ⟨3067005,3393062⟩,
  ⟨3066961,3393024⟩,
  ⟨3066917,3392986⟩,
  ⟨3066873,3392948⟩,
  ⟨3066829,3392910⟩,
  ⟨3066785,3392872⟩,
  ⟨3066741,3392834⟩,
  ⟨3066697,3392796⟩,
  ⟨3066653,3392757⟩,
  ⟨3066609,3392719⟩,
  ⟨3066565,3392681⟩,
  ⟨3066521,3392643⟩,
  ⟨3066477,3392605⟩,
  ⟨3066433,3392567⟩,
  ⟨3066389,3392529⟩,
  ⟨3066345,3392491⟩,
  ⟨3066301,3392453⟩,
  ⟨3066257,3392415⟩,
  ⟨3066213,3392377⟩,
  ⟨3066169,3392339⟩,
  ⟨3066125,3392301⟩,
  ⟨3066081,3392263⟩,
  ⟨3066037,3392225⟩,
  ⟨3065993,3392187⟩,
  ⟨3065949,3392149⟩,
  ⟨3065905,3392111⟩,
  ⟨3065861,3392073⟩,
  ⟨3065817,3392035⟩,
  ⟨3065773,3391997⟩,
  ⟨3065730,3391959⟩,
  ⟨3065686,3391922⟩
]

theorem screenA109300Block14400_14432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14400 screenA109300Boundary14432 screenA109300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14400 screenA109300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14432_14464 : List CellEndpoint := [
  ⟨3065642,3391884⟩,
  ⟨3065598,3391846⟩,
  ⟨3065554,3391808⟩,
  ⟨3065510,3391770⟩,
  ⟨3065466,3391732⟩,
  ⟨3065422,3391694⟩,
  ⟨3065378,3391656⟩,
  ⟨3065334,3391618⟩,
  ⟨3065290,3391580⟩,
  ⟨3065246,3391542⟩,
  ⟨3065202,3391504⟩,
  ⟨3065158,3391466⟩,
  ⟨3065114,3391428⟩,
  ⟨3065070,3391390⟩,
  ⟨3065026,3391352⟩,
  ⟨3064983,3391314⟩,
  ⟨3064939,3391276⟩,
  ⟨3064895,3391238⟩,
  ⟨3064851,3391200⟩,
  ⟨3064807,3391162⟩,
  ⟨3064763,3391125⟩,
  ⟨3064719,3391087⟩,
  ⟨3064675,3391049⟩,
  ⟨3064631,3391011⟩,
  ⟨3064587,3390973⟩,
  ⟨3064543,3390935⟩,
  ⟨3064500,3390897⟩,
  ⟨3064456,3390859⟩,
  ⟨3064412,3390821⟩,
  ⟨3064368,3390783⟩,
  ⟨3064324,3390745⟩,
  ⟨3064280,3390707⟩
]

theorem screenA109300Block14432_14464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14432 screenA109300Boundary14464 screenA109300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14432 screenA109300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14464_14496 : List CellEndpoint := [
  ⟨3064236,3390670⟩,
  ⟨3064192,3390632⟩,
  ⟨3064148,3390594⟩,
  ⟨3064105,3390556⟩,
  ⟨3064061,3390518⟩,
  ⟨3064017,3390480⟩,
  ⟨3063973,3390442⟩,
  ⟨3063929,3390404⟩,
  ⟨3063885,3390366⟩,
  ⟨3063841,3390329⟩,
  ⟨3063797,3390291⟩,
  ⟨3063754,3390253⟩,
  ⟨3063710,3390215⟩,
  ⟨3063666,3390177⟩,
  ⟨3063622,3390139⟩,
  ⟨3063578,3390101⟩,
  ⟨3063534,3390063⟩,
  ⟨3063490,3390026⟩,
  ⟨3063447,3389988⟩,
  ⟨3063403,3389950⟩,
  ⟨3063359,3389912⟩,
  ⟨3063315,3389874⟩,
  ⟨3063271,3389836⟩,
  ⟨3063227,3389798⟩,
  ⟨3063184,3389761⟩,
  ⟨3063140,3389723⟩,
  ⟨3063096,3389685⟩,
  ⟨3063052,3389647⟩,
  ⟨3063008,3389609⟩,
  ⟨3062965,3389571⟩,
  ⟨3062921,3389534⟩,
  ⟨3062877,3389496⟩
]

theorem screenA109300Block14464_14496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14464 screenA109300Boundary14496 screenA109300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14464 screenA109300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14496_14528 : List CellEndpoint := [
  ⟨3062833,3389458⟩,
  ⟨3062789,3389420⟩,
  ⟨3062745,3389382⟩,
  ⟨3062702,3389344⟩,
  ⟨3062658,3389307⟩,
  ⟨3062614,3389269⟩,
  ⟨3062570,3389231⟩,
  ⟨3062526,3389193⟩,
  ⟨3062483,3389155⟩,
  ⟨3062439,3389118⟩,
  ⟨3062395,3389080⟩,
  ⟨3062351,3389042⟩,
  ⟨3062307,3389004⟩,
  ⟨3062264,3388966⟩,
  ⟨3062220,3388929⟩,
  ⟨3062176,3388891⟩,
  ⟨3062132,3388853⟩,
  ⟨3062089,3388815⟩,
  ⟨3062045,3388777⟩,
  ⟨3062001,3388740⟩,
  ⟨3061957,3388702⟩,
  ⟨3061913,3388664⟩,
  ⟨3061870,3388626⟩,
  ⟨3061826,3388589⟩,
  ⟨3061782,3388551⟩,
  ⟨3061738,3388513⟩,
  ⟨3061695,3388475⟩,
  ⟨3061651,3388437⟩,
  ⟨3061607,3388400⟩,
  ⟨3061563,3388362⟩,
  ⟨3061520,3388324⟩,
  ⟨3061476,3388286⟩
]

theorem screenA109300Block14496_14528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14496 screenA109300Boundary14528 screenA109300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14496 screenA109300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14528_14560 : List CellEndpoint := [
  ⟨3061432,3388249⟩,
  ⟨3061388,3388211⟩,
  ⟨3061345,3388173⟩,
  ⟨3061301,3388135⟩,
  ⟨3061257,3388098⟩,
  ⟨3061213,3388060⟩,
  ⟨3061170,3388022⟩,
  ⟨3061126,3387984⟩,
  ⟨3061082,3387947⟩,
  ⟨3061038,3387909⟩,
  ⟨3060995,3387871⟩,
  ⟨3060951,3387833⟩,
  ⟨3060907,3387796⟩,
  ⟨3060864,3387758⟩,
  ⟨3060820,3387720⟩,
  ⟨3060776,3387683⟩,
  ⟨3060732,3387645⟩,
  ⟨3060689,3387607⟩,
  ⟨3060645,3387569⟩,
  ⟨3060601,3387532⟩,
  ⟨3060558,3387494⟩,
  ⟨3060514,3387456⟩,
  ⟨3060470,3387419⟩,
  ⟨3060426,3387381⟩,
  ⟨3060383,3387343⟩,
  ⟨3060339,3387305⟩,
  ⟨3060295,3387268⟩,
  ⟨3060252,3387230⟩,
  ⟨3060208,3387192⟩,
  ⟨3060164,3387155⟩,
  ⟨3060121,3387117⟩,
  ⟨3060077,3387079⟩
]

theorem screenA109300Block14528_14560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14528 screenA109300Boundary14560 screenA109300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14528 screenA109300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14560_14592 : List CellEndpoint := [
  ⟨3060033,3387042⟩,
  ⟨3059990,3387004⟩,
  ⟨3059946,3386966⟩,
  ⟨3059902,3386929⟩,
  ⟨3059859,3386891⟩,
  ⟨3059815,3386853⟩,
  ⟨3059771,3386815⟩,
  ⟨3059728,3386778⟩,
  ⟨3059684,3386740⟩,
  ⟨3059640,3386702⟩,
  ⟨3059597,3386665⟩,
  ⟨3059553,3386627⟩,
  ⟨3059509,3386589⟩,
  ⟨3059466,3386552⟩,
  ⟨3059422,3386514⟩,
  ⟨3059378,3386477⟩,
  ⟨3059335,3386439⟩,
  ⟨3059291,3386401⟩,
  ⟨3059247,3386364⟩,
  ⟨3059204,3386326⟩,
  ⟨3059160,3386288⟩,
  ⟨3059117,3386251⟩,
  ⟨3059073,3386213⟩,
  ⟨3059029,3386175⟩,
  ⟨3058986,3386138⟩,
  ⟨3058942,3386100⟩,
  ⟨3058898,3386062⟩,
  ⟨3058855,3386025⟩,
  ⟨3058811,3385987⟩,
  ⟨3058768,3385950⟩,
  ⟨3058724,3385912⟩,
  ⟨3058680,3385874⟩
]

theorem screenA109300Block14560_14592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14560 screenA109300Boundary14592 screenA109300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14560 screenA109300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14592_14624 : List CellEndpoint := [
  ⟨3058637,3385837⟩,
  ⟨3058593,3385799⟩,
  ⟨3058550,3385762⟩,
  ⟨3058506,3385724⟩,
  ⟨3058462,3385686⟩,
  ⟨3058419,3385649⟩,
  ⟨3058375,3385611⟩,
  ⟨3058332,3385574⟩,
  ⟨3058288,3385536⟩,
  ⟨3058244,3385498⟩,
  ⟨3058201,3385461⟩,
  ⟨3058157,3385423⟩,
  ⟨3058114,3385386⟩,
  ⟨3058070,3385348⟩,
  ⟨3058026,3385310⟩,
  ⟨3057983,3385273⟩,
  ⟨3057939,3385235⟩,
  ⟨3057896,3385198⟩,
  ⟨3057852,3385160⟩,
  ⟨3057808,3385122⟩,
  ⟨3057765,3385085⟩,
  ⟨3057721,3385047⟩,
  ⟨3057678,3385010⟩,
  ⟨3057634,3384972⟩,
  ⟨3057591,3384935⟩,
  ⟨3057547,3384897⟩,
  ⟨3057504,3384860⟩,
  ⟨3057460,3384822⟩,
  ⟨3057416,3384784⟩,
  ⟨3057373,3384747⟩,
  ⟨3057329,3384709⟩,
  ⟨3057286,3384672⟩
]

theorem screenA109300Block14592_14624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14592 screenA109300Boundary14624 screenA109300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14592 screenA109300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14624_14656 : List CellEndpoint := [
  ⟨3057242,3384634⟩,
  ⟨3057199,3384597⟩,
  ⟨3057155,3384559⟩,
  ⟨3057112,3384522⟩,
  ⟨3057068,3384484⟩,
  ⟨3057025,3384447⟩,
  ⟨3056981,3384409⟩,
  ⟨3056938,3384371⟩,
  ⟨3056894,3384334⟩,
  ⟨3056850,3384296⟩,
  ⟨3056807,3384259⟩,
  ⟨3056763,3384221⟩,
  ⟨3056720,3384184⟩,
  ⟨3056676,3384146⟩,
  ⟨3056633,3384109⟩,
  ⟨3056589,3384071⟩,
  ⟨3056546,3384034⟩,
  ⟨3056502,3383996⟩,
  ⟨3056459,3383959⟩,
  ⟨3056415,3383921⟩,
  ⟨3056372,3383884⟩,
  ⟨3056328,3383846⟩,
  ⟨3056285,3383809⟩,
  ⟨3056241,3383771⟩,
  ⟨3056198,3383734⟩,
  ⟨3056154,3383696⟩,
  ⟨3056111,3383659⟩,
  ⟨3056067,3383621⟩,
  ⟨3056024,3383584⟩,
  ⟨3055980,3383546⟩,
  ⟨3055937,3383509⟩,
  ⟨3055893,3383471⟩
]

theorem screenA109300Block14624_14656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14624 screenA109300Boundary14656 screenA109300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14624 screenA109300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14656_14688 : List CellEndpoint := [
  ⟨3055850,3383434⟩,
  ⟨3055806,3383397⟩,
  ⟨3055763,3383359⟩,
  ⟨3055719,3383322⟩,
  ⟨3055676,3383284⟩,
  ⟨3055633,3383247⟩,
  ⟨3055589,3383209⟩,
  ⟨3055546,3383172⟩,
  ⟨3055502,3383134⟩,
  ⟨3055459,3383097⟩,
  ⟨3055415,3383059⟩,
  ⟨3055372,3383022⟩,
  ⟨3055328,3382984⟩,
  ⟨3055285,3382947⟩,
  ⟨3055241,3382910⟩,
  ⟨3055198,3382872⟩,
  ⟨3055155,3382835⟩,
  ⟨3055111,3382797⟩,
  ⟨3055068,3382760⟩,
  ⟨3055024,3382722⟩,
  ⟨3054981,3382685⟩,
  ⟨3054937,3382648⟩,
  ⟨3054894,3382610⟩,
  ⟨3054850,3382573⟩,
  ⟨3054807,3382535⟩,
  ⟨3054764,3382498⟩,
  ⟨3054720,3382460⟩,
  ⟨3054677,3382423⟩,
  ⟨3054633,3382386⟩,
  ⟨3054590,3382348⟩,
  ⟨3054547,3382311⟩,
  ⟨3054503,3382273⟩
]

theorem screenA109300Block14656_14688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14656 screenA109300Boundary14688 screenA109300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14656 screenA109300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14688_14720 : List CellEndpoint := [
  ⟨3054460,3382236⟩,
  ⟨3054416,3382199⟩,
  ⟨3054373,3382161⟩,
  ⟨3054330,3382124⟩,
  ⟨3054286,3382086⟩,
  ⟨3054243,3382049⟩,
  ⟨3054199,3382012⟩,
  ⟨3054156,3381974⟩,
  ⟨3054113,3381937⟩,
  ⟨3054069,3381899⟩,
  ⟨3054026,3381862⟩,
  ⟨3053982,3381825⟩,
  ⟨3053939,3381787⟩,
  ⟨3053896,3381750⟩,
  ⟨3053852,3381713⟩,
  ⟨3053809,3381675⟩,
  ⟨3053765,3381638⟩,
  ⟨3053722,3381600⟩,
  ⟨3053679,3381563⟩,
  ⟨3053635,3381526⟩,
  ⟨3053592,3381488⟩,
  ⟨3053549,3381451⟩,
  ⟨3053505,3381414⟩,
  ⟨3053462,3381376⟩,
  ⟨3053419,3381339⟩,
  ⟨3053375,3381302⟩,
  ⟨3053332,3381264⟩,
  ⟨3053288,3381227⟩,
  ⟨3053245,3381190⟩,
  ⟨3053202,3381152⟩,
  ⟨3053158,3381115⟩,
  ⟨3053115,3381078⟩
]

theorem screenA109300Block14688_14720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14688 screenA109300Boundary14720 screenA109300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14688 screenA109300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14720_14752 : List CellEndpoint := [
  ⟨3053072,3381040⟩,
  ⟨3053028,3381003⟩,
  ⟨3052985,3380966⟩,
  ⟨3052942,3380928⟩,
  ⟨3052898,3380891⟩,
  ⟨3052855,3380854⟩,
  ⟨3052812,3380816⟩,
  ⟨3052768,3380779⟩,
  ⟨3052725,3380742⟩,
  ⟨3052682,3380704⟩,
  ⟨3052638,3380667⟩,
  ⟨3052595,3380630⟩,
  ⟨3052552,3380592⟩,
  ⟨3052509,3380555⟩,
  ⟨3052465,3380518⟩,
  ⟨3052422,3380480⟩,
  ⟨3052379,3380443⟩,
  ⟨3052335,3380406⟩,
  ⟨3052292,3380369⟩,
  ⟨3052249,3380331⟩,
  ⟨3052205,3380294⟩,
  ⟨3052162,3380257⟩,
  ⟨3052119,3380219⟩,
  ⟨3052076,3380182⟩,
  ⟨3052032,3380145⟩,
  ⟨3051989,3380108⟩,
  ⟨3051946,3380070⟩,
  ⟨3051902,3380033⟩,
  ⟨3051859,3379996⟩,
  ⟨3051816,3379958⟩,
  ⟨3051773,3379921⟩,
  ⟨3051729,3379884⟩
]

theorem screenA109300Block14720_14752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14720 screenA109300Boundary14752 screenA109300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14720 screenA109300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14752_14784 : List CellEndpoint := [
  ⟨3051686,3379847⟩,
  ⟨3051643,3379809⟩,
  ⟨3051599,3379772⟩,
  ⟨3051556,3379735⟩,
  ⟨3051513,3379698⟩,
  ⟨3051470,3379660⟩,
  ⟨3051426,3379623⟩,
  ⟨3051383,3379586⟩,
  ⟨3051340,3379549⟩,
  ⟨3051297,3379511⟩,
  ⟨3051253,3379474⟩,
  ⟨3051210,3379437⟩,
  ⟨3051167,3379400⟩,
  ⟨3051124,3379362⟩,
  ⟨3051080,3379325⟩,
  ⟨3051037,3379288⟩,
  ⟨3050994,3379251⟩,
  ⟨3050951,3379213⟩,
  ⟨3050907,3379176⟩,
  ⟨3050864,3379139⟩,
  ⟨3050821,3379102⟩,
  ⟨3050778,3379065⟩,
  ⟨3050734,3379027⟩,
  ⟨3050691,3378990⟩,
  ⟨3050648,3378953⟩,
  ⟨3050605,3378916⟩,
  ⟨3050561,3378879⟩,
  ⟨3050518,3378841⟩,
  ⟨3050475,3378804⟩,
  ⟨3050432,3378767⟩,
  ⟨3050389,3378730⟩,
  ⟨3050345,3378692⟩
]

theorem screenA109300Block14752_14784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14752 screenA109300Boundary14784 screenA109300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14752 screenA109300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14784_14816 : List CellEndpoint := [
  ⟨3050302,3378655⟩,
  ⟨3050259,3378618⟩,
  ⟨3050216,3378581⟩,
  ⟨3050172,3378544⟩,
  ⟨3050129,3378507⟩,
  ⟨3050086,3378469⟩,
  ⟨3050043,3378432⟩,
  ⟨3050000,3378395⟩,
  ⟨3049956,3378358⟩,
  ⟨3049913,3378321⟩,
  ⟨3049870,3378283⟩,
  ⟨3049827,3378246⟩,
  ⟨3049784,3378209⟩,
  ⟨3049741,3378172⟩,
  ⟨3049697,3378135⟩,
  ⟨3049654,3378098⟩,
  ⟨3049611,3378060⟩,
  ⟨3049568,3378023⟩,
  ⟨3049525,3377986⟩,
  ⟨3049481,3377949⟩,
  ⟨3049438,3377912⟩,
  ⟨3049395,3377875⟩,
  ⟨3049352,3377838⟩,
  ⟨3049309,3377800⟩,
  ⟨3049266,3377763⟩,
  ⟨3049222,3377726⟩,
  ⟨3049179,3377689⟩,
  ⟨3049136,3377652⟩,
  ⟨3049093,3377615⟩,
  ⟨3049050,3377578⟩,
  ⟨3049007,3377540⟩,
  ⟨3048964,3377503⟩
]

theorem screenA109300Block14784_14816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14784 screenA109300Boundary14816 screenA109300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14784 screenA109300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14816_14848 : List CellEndpoint := [
  ⟨3048920,3377466⟩,
  ⟨3048877,3377429⟩,
  ⟨3048834,3377392⟩,
  ⟨3048791,3377355⟩,
  ⟨3048748,3377318⟩,
  ⟨3048705,3377281⟩,
  ⟨3048662,3377243⟩,
  ⟨3048618,3377206⟩,
  ⟨3048575,3377169⟩,
  ⟨3048532,3377132⟩,
  ⟨3048489,3377095⟩,
  ⟨3048446,3377058⟩,
  ⟨3048403,3377021⟩,
  ⟨3048360,3376984⟩,
  ⟨3048317,3376947⟩,
  ⟨3048273,3376910⟩,
  ⟨3048230,3376872⟩,
  ⟨3048187,3376835⟩,
  ⟨3048144,3376798⟩,
  ⟨3048101,3376761⟩,
  ⟨3048058,3376724⟩,
  ⟨3048015,3376687⟩,
  ⟨3047972,3376650⟩,
  ⟨3047929,3376613⟩,
  ⟨3047885,3376576⟩,
  ⟨3047842,3376539⟩,
  ⟨3047799,3376502⟩,
  ⟨3047756,3376465⟩,
  ⟨3047713,3376428⟩,
  ⟨3047670,3376390⟩,
  ⟨3047627,3376353⟩,
  ⟨3047584,3376316⟩
]

theorem screenA109300Block14816_14848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14816 screenA109300Boundary14848 screenA109300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 14816 screenA109300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows14336_14400 : List CellEndpoint := screenA109300Rows14336_14368++screenA109300Rows14368_14400
theorem screenA109300Block14336_14400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary14400 screenA109300Rows14336_14400 :=
  screenA109300Block14336_14368.append screenA109300Block14368_14400

def screenA109300Rows14400_14464 : List CellEndpoint := screenA109300Rows14400_14432++screenA109300Rows14432_14464
theorem screenA109300Block14400_14464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14400 screenA109300Boundary14464 screenA109300Rows14400_14464 :=
  screenA109300Block14400_14432.append screenA109300Block14432_14464

def screenA109300Rows14336_14464 : List CellEndpoint := screenA109300Rows14336_14400++screenA109300Rows14400_14464
theorem screenA109300Block14336_14464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary14464 screenA109300Rows14336_14464 :=
  screenA109300Block14336_14400.append screenA109300Block14400_14464

def screenA109300Rows14464_14528 : List CellEndpoint := screenA109300Rows14464_14496++screenA109300Rows14496_14528
theorem screenA109300Block14464_14528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14464 screenA109300Boundary14528 screenA109300Rows14464_14528 :=
  screenA109300Block14464_14496.append screenA109300Block14496_14528

def screenA109300Rows14528_14592 : List CellEndpoint := screenA109300Rows14528_14560++screenA109300Rows14560_14592
theorem screenA109300Block14528_14592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14528 screenA109300Boundary14592 screenA109300Rows14528_14592 :=
  screenA109300Block14528_14560.append screenA109300Block14560_14592

def screenA109300Rows14464_14592 : List CellEndpoint := screenA109300Rows14464_14528++screenA109300Rows14528_14592
theorem screenA109300Block14464_14592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14464 screenA109300Boundary14592 screenA109300Rows14464_14592 :=
  screenA109300Block14464_14528.append screenA109300Block14528_14592

def screenA109300Rows14336_14592 : List CellEndpoint := screenA109300Rows14336_14464++screenA109300Rows14464_14592
theorem screenA109300Block14336_14592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary14592 screenA109300Rows14336_14592 :=
  screenA109300Block14336_14464.append screenA109300Block14464_14592

def screenA109300Rows14592_14656 : List CellEndpoint := screenA109300Rows14592_14624++screenA109300Rows14624_14656
theorem screenA109300Block14592_14656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14592 screenA109300Boundary14656 screenA109300Rows14592_14656 :=
  screenA109300Block14592_14624.append screenA109300Block14624_14656

def screenA109300Rows14656_14720 : List CellEndpoint := screenA109300Rows14656_14688++screenA109300Rows14688_14720
theorem screenA109300Block14656_14720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14656 screenA109300Boundary14720 screenA109300Rows14656_14720 :=
  screenA109300Block14656_14688.append screenA109300Block14688_14720

def screenA109300Rows14592_14720 : List CellEndpoint := screenA109300Rows14592_14656++screenA109300Rows14656_14720
theorem screenA109300Block14592_14720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14592 screenA109300Boundary14720 screenA109300Rows14592_14720 :=
  screenA109300Block14592_14656.append screenA109300Block14656_14720

def screenA109300Rows14720_14784 : List CellEndpoint := screenA109300Rows14720_14752++screenA109300Rows14752_14784
theorem screenA109300Block14720_14784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14720 screenA109300Boundary14784 screenA109300Rows14720_14784 :=
  screenA109300Block14720_14752.append screenA109300Block14752_14784

def screenA109300Rows14784_14848 : List CellEndpoint := screenA109300Rows14784_14816++screenA109300Rows14816_14848
theorem screenA109300Block14784_14848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14784 screenA109300Boundary14848 screenA109300Rows14784_14848 :=
  screenA109300Block14784_14816.append screenA109300Block14816_14848

def screenA109300Rows14720_14848 : List CellEndpoint := screenA109300Rows14720_14784++screenA109300Rows14784_14848
theorem screenA109300Block14720_14848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14720 screenA109300Boundary14848 screenA109300Rows14720_14848 :=
  screenA109300Block14720_14784.append screenA109300Block14784_14848

def screenA109300Rows14592_14848 : List CellEndpoint := screenA109300Rows14592_14720++screenA109300Rows14720_14848
theorem screenA109300Block14592_14848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14592 screenA109300Boundary14848 screenA109300Rows14592_14848 :=
  screenA109300Block14592_14720.append screenA109300Block14720_14848

def screenA109300Rows14336_14848 : List CellEndpoint := screenA109300Rows14336_14592++screenA109300Rows14592_14848
theorem screenA109300Block14336_14848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary14848 screenA109300Rows14336_14848 :=
  screenA109300Block14336_14592.append screenA109300Block14592_14848

end V8.RealModel.ScreenGrid
