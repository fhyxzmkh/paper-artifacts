import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows12800_12832 : List CellEndpoint := [
  ⟨3124894,3443427⟩,
  ⟨3124845,3443385⟩,
  ⟨3124797,3443343⟩,
  ⟨3124749,3443300⟩,
  ⟨3124701,3443258⟩,
  ⟨3124652,3443216⟩,
  ⟨3124604,3443174⟩,
  ⟨3124556,3443131⟩,
  ⟨3124508,3443089⟩,
  ⟨3124460,3443047⟩,
  ⟨3124411,3443005⟩,
  ⟨3124363,3442963⟩,
  ⟨3124315,3442920⟩,
  ⟨3124267,3442878⟩,
  ⟨3124218,3442836⟩,
  ⟨3124170,3442794⟩,
  ⟨3124122,3442752⟩,
  ⟨3124074,3442709⟩,
  ⟨3124026,3442667⟩,
  ⟨3123977,3442625⟩,
  ⟨3123929,3442583⟩,
  ⟨3123881,3442541⟩,
  ⟨3123833,3442498⟩,
  ⟨3123785,3442456⟩,
  ⟨3123737,3442414⟩,
  ⟨3123688,3442372⟩,
  ⟨3123640,3442330⟩,
  ⟨3123592,3442287⟩,
  ⟨3123544,3442245⟩,
  ⟨3123496,3442203⟩,
  ⟨3123447,3442161⟩,
  ⟨3123399,3442119⟩
]

theorem screenA104000Block12800_12832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12800 screenA104000Boundary12832 screenA104000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12800 screenA104000Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12832_12864 : List CellEndpoint := [
  ⟨3123351,3442077⟩,
  ⟨3123303,3442034⟩,
  ⟨3123255,3441992⟩,
  ⟨3123207,3441950⟩,
  ⟨3123159,3441908⟩,
  ⟨3123110,3441866⟩,
  ⟨3123062,3441824⟩,
  ⟨3123014,3441782⟩,
  ⟨3122966,3441739⟩,
  ⟨3122918,3441697⟩,
  ⟨3122870,3441655⟩,
  ⟨3122822,3441613⟩,
  ⟨3122773,3441571⟩,
  ⟨3122725,3441529⟩,
  ⟨3122677,3441487⟩,
  ⟨3122629,3441444⟩,
  ⟨3122581,3441402⟩,
  ⟨3122533,3441360⟩,
  ⟨3122485,3441318⟩,
  ⟨3122437,3441276⟩,
  ⟨3122388,3441234⟩,
  ⟨3122340,3441192⟩,
  ⟨3122292,3441150⟩,
  ⟨3122244,3441108⟩,
  ⟨3122196,3441066⟩,
  ⟨3122148,3441023⟩,
  ⟨3122100,3440981⟩,
  ⟨3122052,3440939⟩,
  ⟨3122004,3440897⟩,
  ⟨3121956,3440855⟩,
  ⟨3121908,3440813⟩,
  ⟨3121859,3440771⟩
]

theorem screenA104000Block12832_12864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12832 screenA104000Boundary12864 screenA104000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12832 screenA104000Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12864_12896 : List CellEndpoint := [
  ⟨3121811,3440729⟩,
  ⟨3121763,3440687⟩,
  ⟨3121715,3440645⟩,
  ⟨3121667,3440603⟩,
  ⟨3121619,3440561⟩,
  ⟨3121571,3440519⟩,
  ⟨3121523,3440476⟩,
  ⟨3121475,3440434⟩,
  ⟨3121427,3440392⟩,
  ⟨3121379,3440350⟩,
  ⟨3121331,3440308⟩,
  ⟨3121283,3440266⟩,
  ⟨3121235,3440224⟩,
  ⟨3121187,3440182⟩,
  ⟨3121139,3440140⟩,
  ⟨3121091,3440098⟩,
  ⟨3121043,3440056⟩,
  ⟨3120995,3440014⟩,
  ⟨3120947,3439972⟩,
  ⟨3120898,3439930⟩,
  ⟨3120850,3439888⟩,
  ⟨3120802,3439846⟩,
  ⟨3120754,3439804⟩,
  ⟨3120706,3439762⟩,
  ⟨3120658,3439720⟩,
  ⟨3120610,3439678⟩,
  ⟨3120562,3439636⟩,
  ⟨3120514,3439594⟩,
  ⟨3120466,3439552⟩,
  ⟨3120418,3439510⟩,
  ⟨3120370,3439468⟩,
  ⟨3120322,3439426⟩
]

theorem screenA104000Block12864_12896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12864 screenA104000Boundary12896 screenA104000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12864 screenA104000Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12896_12928 : List CellEndpoint := [
  ⟨3120274,3439384⟩,
  ⟨3120226,3439342⟩,
  ⟨3120178,3439300⟩,
  ⟨3120130,3439258⟩,
  ⟨3120083,3439216⟩,
  ⟨3120035,3439174⟩,
  ⟨3119987,3439132⟩,
  ⟨3119939,3439090⟩,
  ⟨3119891,3439048⟩,
  ⟨3119843,3439006⟩,
  ⟨3119795,3438964⟩,
  ⟨3119747,3438922⟩,
  ⟨3119699,3438880⟩,
  ⟨3119651,3438839⟩,
  ⟨3119603,3438797⟩,
  ⟨3119555,3438755⟩,
  ⟨3119507,3438713⟩,
  ⟨3119459,3438671⟩,
  ⟨3119411,3438629⟩,
  ⟨3119363,3438587⟩,
  ⟨3119315,3438545⟩,
  ⟨3119267,3438503⟩,
  ⟨3119219,3438461⟩,
  ⟨3119171,3438419⟩,
  ⟨3119124,3438377⟩,
  ⟨3119076,3438335⟩,
  ⟨3119028,3438294⟩,
  ⟨3118980,3438252⟩,
  ⟨3118932,3438210⟩,
  ⟨3118884,3438168⟩,
  ⟨3118836,3438126⟩,
  ⟨3118788,3438084⟩
]

theorem screenA104000Block12896_12928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12896 screenA104000Boundary12928 screenA104000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12896 screenA104000Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12928_12960 : List CellEndpoint := [
  ⟨3118740,3438042⟩,
  ⟨3118692,3438000⟩,
  ⟨3118645,3437958⟩,
  ⟨3118597,3437916⟩,
  ⟨3118549,3437875⟩,
  ⟨3118501,3437833⟩,
  ⟨3118453,3437791⟩,
  ⟨3118405,3437749⟩,
  ⟨3118357,3437707⟩,
  ⟨3118309,3437665⟩,
  ⟨3118261,3437623⟩,
  ⟨3118214,3437581⟩,
  ⟨3118166,3437540⟩,
  ⟨3118118,3437498⟩,
  ⟨3118070,3437456⟩,
  ⟨3118022,3437414⟩,
  ⟨3117974,3437372⟩,
  ⟨3117926,3437330⟩,
  ⟨3117879,3437289⟩,
  ⟨3117831,3437247⟩,
  ⟨3117783,3437205⟩,
  ⟨3117735,3437163⟩,
  ⟨3117687,3437121⟩,
  ⟨3117639,3437079⟩,
  ⟨3117592,3437038⟩,
  ⟨3117544,3436996⟩,
  ⟨3117496,3436954⟩,
  ⟨3117448,3436912⟩,
  ⟨3117400,3436870⟩,
  ⟨3117352,3436828⟩,
  ⟨3117305,3436787⟩,
  ⟨3117257,3436745⟩
]

theorem screenA104000Block12928_12960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12928 screenA104000Boundary12960 screenA104000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12928 screenA104000Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12960_12992 : List CellEndpoint := [
  ⟨3117209,3436703⟩,
  ⟨3117161,3436661⟩,
  ⟨3117113,3436619⟩,
  ⟨3117065,3436578⟩,
  ⟨3117018,3436536⟩,
  ⟨3116970,3436494⟩,
  ⟨3116922,3436452⟩,
  ⟨3116874,3436410⟩,
  ⟨3116826,3436369⟩,
  ⟨3116779,3436327⟩,
  ⟨3116731,3436285⟩,
  ⟨3116683,3436243⟩,
  ⟨3116635,3436202⟩,
  ⟨3116587,3436160⟩,
  ⟨3116540,3436118⟩,
  ⟨3116492,3436076⟩,
  ⟨3116444,3436035⟩,
  ⟨3116396,3435993⟩,
  ⟨3116349,3435951⟩,
  ⟨3116301,3435909⟩,
  ⟨3116253,3435868⟩,
  ⟨3116205,3435826⟩,
  ⟨3116158,3435784⟩,
  ⟨3116110,3435742⟩,
  ⟨3116062,3435701⟩,
  ⟨3116014,3435659⟩,
  ⟨3115967,3435617⟩,
  ⟨3115919,3435575⟩,
  ⟨3115871,3435534⟩,
  ⟨3115823,3435492⟩,
  ⟨3115776,3435450⟩,
  ⟨3115728,3435409⟩
]

theorem screenA104000Block12960_12992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12960 screenA104000Boundary12992 screenA104000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12960 screenA104000Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12992_13024 : List CellEndpoint := [
  ⟨3115680,3435367⟩,
  ⟨3115632,3435325⟩,
  ⟨3115585,3435283⟩,
  ⟨3115537,3435242⟩,
  ⟨3115489,3435200⟩,
  ⟨3115441,3435158⟩,
  ⟨3115394,3435117⟩,
  ⟨3115346,3435075⟩,
  ⟨3115298,3435033⟩,
  ⟨3115251,3434992⟩,
  ⟨3115203,3434950⟩,
  ⟨3115155,3434908⟩,
  ⟨3115107,3434866⟩,
  ⟨3115060,3434825⟩,
  ⟨3115012,3434783⟩,
  ⟨3114964,3434741⟩,
  ⟨3114917,3434700⟩,
  ⟨3114869,3434658⟩,
  ⟨3114821,3434616⟩,
  ⟨3114774,3434575⟩,
  ⟨3114726,3434533⟩,
  ⟨3114678,3434491⟩,
  ⟨3114631,3434450⟩,
  ⟨3114583,3434408⟩,
  ⟨3114535,3434366⟩,
  ⟨3114488,3434325⟩,
  ⟨3114440,3434283⟩,
  ⟨3114392,3434242⟩,
  ⟨3114345,3434200⟩,
  ⟨3114297,3434158⟩,
  ⟨3114249,3434117⟩,
  ⟨3114202,3434075⟩
]

theorem screenA104000Block12992_13024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12992 screenA104000Boundary13024 screenA104000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12992 screenA104000Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13024_13056 : List CellEndpoint := [
  ⟨3114154,3434033⟩,
  ⟨3114106,3433992⟩,
  ⟨3114059,3433950⟩,
  ⟨3114011,3433909⟩,
  ⟨3113963,3433867⟩,
  ⟨3113916,3433825⟩,
  ⟨3113868,3433784⟩,
  ⟨3113821,3433742⟩,
  ⟨3113773,3433701⟩,
  ⟨3113725,3433659⟩,
  ⟨3113678,3433617⟩,
  ⟨3113630,3433576⟩,
  ⟨3113582,3433534⟩,
  ⟨3113535,3433493⟩,
  ⟨3113487,3433451⟩,
  ⟨3113440,3433409⟩,
  ⟨3113392,3433368⟩,
  ⟨3113344,3433326⟩,
  ⟨3113297,3433285⟩,
  ⟨3113249,3433243⟩,
  ⟨3113202,3433201⟩,
  ⟨3113154,3433160⟩,
  ⟨3113107,3433118⟩,
  ⟨3113059,3433077⟩,
  ⟨3113011,3433035⟩,
  ⟨3112964,3432994⟩,
  ⟨3112916,3432952⟩,
  ⟨3112869,3432911⟩,
  ⟨3112821,3432869⟩,
  ⟨3112773,3432827⟩,
  ⟨3112726,3432786⟩,
  ⟨3112678,3432744⟩
]

theorem screenA104000Block13024_13056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13024 screenA104000Boundary13056 screenA104000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13024 screenA104000Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13056_13088 : List CellEndpoint := [
  ⟨3112631,3432703⟩,
  ⟨3112583,3432661⟩,
  ⟨3112536,3432620⟩,
  ⟨3112488,3432578⟩,
  ⟨3112441,3432537⟩,
  ⟨3112393,3432495⟩,
  ⟨3112346,3432454⟩,
  ⟨3112298,3432412⟩,
  ⟨3112250,3432371⟩,
  ⟨3112203,3432329⟩,
  ⟨3112155,3432288⟩,
  ⟨3112108,3432246⟩,
  ⟨3112060,3432205⟩,
  ⟨3112013,3432163⟩,
  ⟨3111965,3432122⟩,
  ⟨3111918,3432080⟩,
  ⟨3111870,3432039⟩,
  ⟨3111823,3431997⟩,
  ⟨3111775,3431956⟩,
  ⟨3111728,3431914⟩,
  ⟨3111680,3431873⟩,
  ⟨3111633,3431831⟩,
  ⟨3111585,3431790⟩,
  ⟨3111538,3431748⟩,
  ⟨3111490,3431707⟩,
  ⟨3111443,3431665⟩,
  ⟨3111395,3431624⟩,
  ⟨3111348,3431582⟩,
  ⟨3111300,3431541⟩,
  ⟨3111253,3431499⟩,
  ⟨3111205,3431458⟩,
  ⟨3111158,3431417⟩
]

theorem screenA104000Block13056_13088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13056 screenA104000Boundary13088 screenA104000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13056 screenA104000Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13088_13120 : List CellEndpoint := [
  ⟨3111110,3431375⟩,
  ⟨3111063,3431334⟩,
  ⟨3111015,3431292⟩,
  ⟨3110968,3431251⟩,
  ⟨3110920,3431209⟩,
  ⟨3110873,3431168⟩,
  ⟨3110826,3431126⟩,
  ⟨3110778,3431085⟩,
  ⟨3110731,3431044⟩,
  ⟨3110683,3431002⟩,
  ⟨3110636,3430961⟩,
  ⟨3110588,3430919⟩,
  ⟨3110541,3430878⟩,
  ⟨3110493,3430836⟩,
  ⟨3110446,3430795⟩,
  ⟨3110398,3430754⟩,
  ⟨3110351,3430712⟩,
  ⟨3110304,3430671⟩,
  ⟨3110256,3430629⟩,
  ⟨3110209,3430588⟩,
  ⟨3110161,3430547⟩,
  ⟨3110114,3430505⟩,
  ⟨3110066,3430464⟩,
  ⟨3110019,3430422⟩,
  ⟨3109972,3430381⟩,
  ⟨3109924,3430340⟩,
  ⟨3109877,3430298⟩,
  ⟨3109829,3430257⟩,
  ⟨3109782,3430216⟩,
  ⟨3109735,3430174⟩,
  ⟨3109687,3430133⟩,
  ⟨3109640,3430091⟩
]

theorem screenA104000Block13088_13120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13088 screenA104000Boundary13120 screenA104000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13088 screenA104000Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13120_13152 : List CellEndpoint := [
  ⟨3109592,3430050⟩,
  ⟨3109545,3430009⟩,
  ⟨3109498,3429967⟩,
  ⟨3109450,3429926⟩,
  ⟨3109403,3429885⟩,
  ⟨3109355,3429843⟩,
  ⟨3109308,3429802⟩,
  ⟨3109261,3429761⟩,
  ⟨3109213,3429719⟩,
  ⟨3109166,3429678⟩,
  ⟨3109118,3429637⟩,
  ⟨3109071,3429595⟩,
  ⟨3109024,3429554⟩,
  ⟨3108976,3429513⟩,
  ⟨3108929,3429471⟩,
  ⟨3108882,3429430⟩,
  ⟨3108834,3429389⟩,
  ⟨3108787,3429347⟩,
  ⟨3108740,3429306⟩,
  ⟨3108692,3429265⟩,
  ⟨3108645,3429223⟩,
  ⟨3108598,3429182⟩,
  ⟨3108550,3429141⟩,
  ⟨3108503,3429099⟩,
  ⟨3108456,3429058⟩,
  ⟨3108408,3429017⟩,
  ⟨3108361,3428976⟩,
  ⟨3108314,3428934⟩,
  ⟨3108266,3428893⟩,
  ⟨3108219,3428852⟩,
  ⟨3108172,3428810⟩,
  ⟨3108124,3428769⟩
]

theorem screenA104000Block13120_13152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13120 screenA104000Boundary13152 screenA104000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13120 screenA104000Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13152_13184 : List CellEndpoint := [
  ⟨3108077,3428728⟩,
  ⟨3108030,3428687⟩,
  ⟨3107982,3428645⟩,
  ⟨3107935,3428604⟩,
  ⟨3107888,3428563⟩,
  ⟨3107840,3428522⟩,
  ⟨3107793,3428480⟩,
  ⟨3107746,3428439⟩,
  ⟨3107699,3428398⟩,
  ⟨3107651,3428357⟩,
  ⟨3107604,3428315⟩,
  ⟨3107557,3428274⟩,
  ⟨3107509,3428233⟩,
  ⟨3107462,3428192⟩,
  ⟨3107415,3428150⟩,
  ⟨3107368,3428109⟩,
  ⟨3107320,3428068⟩,
  ⟨3107273,3428027⟩,
  ⟨3107226,3427985⟩,
  ⟨3107179,3427944⟩,
  ⟨3107131,3427903⟩,
  ⟨3107084,3427862⟩,
  ⟨3107037,3427820⟩,
  ⟨3106990,3427779⟩,
  ⟨3106942,3427738⟩,
  ⟨3106895,3427697⟩,
  ⟨3106848,3427656⟩,
  ⟨3106801,3427614⟩,
  ⟨3106753,3427573⟩,
  ⟨3106706,3427532⟩,
  ⟨3106659,3427491⟩,
  ⟨3106612,3427450⟩
]

theorem screenA104000Block13152_13184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13152 screenA104000Boundary13184 screenA104000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13152 screenA104000Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13184_13216 : List CellEndpoint := [
  ⟨3106564,3427408⟩,
  ⟨3106517,3427367⟩,
  ⟨3106470,3427326⟩,
  ⟨3106423,3427285⟩,
  ⟨3106376,3427244⟩,
  ⟨3106328,3427203⟩,
  ⟨3106281,3427161⟩,
  ⟨3106234,3427120⟩,
  ⟨3106187,3427079⟩,
  ⟨3106140,3427038⟩,
  ⟨3106092,3426997⟩,
  ⟨3106045,3426956⟩,
  ⟨3105998,3426914⟩,
  ⟨3105951,3426873⟩,
  ⟨3105904,3426832⟩,
  ⟨3105856,3426791⟩,
  ⟨3105809,3426750⟩,
  ⟨3105762,3426709⟩,
  ⟨3105715,3426667⟩,
  ⟨3105668,3426626⟩,
  ⟨3105621,3426585⟩,
  ⟨3105573,3426544⟩,
  ⟨3105526,3426503⟩,
  ⟨3105479,3426462⟩,
  ⟨3105432,3426421⟩,
  ⟨3105385,3426380⟩,
  ⟨3105337,3426338⟩,
  ⟨3105290,3426297⟩,
  ⟨3105243,3426256⟩,
  ⟨3105196,3426215⟩,
  ⟨3105149,3426174⟩,
  ⟨3105102,3426133⟩
]

theorem screenA104000Block13184_13216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13184 screenA104000Boundary13216 screenA104000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13184 screenA104000Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13216_13248 : List CellEndpoint := [
  ⟨3105055,3426092⟩,
  ⟨3105007,3426051⟩,
  ⟨3104960,3426010⟩,
  ⟨3104913,3425968⟩,
  ⟨3104866,3425927⟩,
  ⟨3104819,3425886⟩,
  ⟨3104772,3425845⟩,
  ⟨3104725,3425804⟩,
  ⟨3104677,3425763⟩,
  ⟨3104630,3425722⟩,
  ⟨3104583,3425681⟩,
  ⟨3104536,3425640⟩,
  ⟨3104489,3425599⟩,
  ⟨3104442,3425558⟩,
  ⟨3104395,3425517⟩,
  ⟨3104348,3425476⟩,
  ⟨3104301,3425434⟩,
  ⟨3104253,3425393⟩,
  ⟨3104206,3425352⟩,
  ⟨3104159,3425311⟩,
  ⟨3104112,3425270⟩,
  ⟨3104065,3425229⟩,
  ⟨3104018,3425188⟩,
  ⟨3103971,3425147⟩,
  ⟨3103924,3425106⟩,
  ⟨3103877,3425065⟩,
  ⟨3103830,3425024⟩,
  ⟨3103783,3424983⟩,
  ⟨3103735,3424942⟩,
  ⟨3103688,3424901⟩,
  ⟨3103641,3424860⟩,
  ⟨3103594,3424819⟩
]

theorem screenA104000Block13216_13248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13216 screenA104000Boundary13248 screenA104000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13216 screenA104000Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13248_13280 : List CellEndpoint := [
  ⟨3103547,3424778⟩,
  ⟨3103500,3424737⟩,
  ⟨3103453,3424696⟩,
  ⟨3103406,3424655⟩,
  ⟨3103359,3424614⟩,
  ⟨3103312,3424573⟩,
  ⟨3103265,3424532⟩,
  ⟨3103218,3424491⟩,
  ⟨3103171,3424450⟩,
  ⟨3103124,3424409⟩,
  ⟨3103077,3424368⟩,
  ⟨3103030,3424327⟩,
  ⟨3102983,3424286⟩,
  ⟨3102936,3424245⟩,
  ⟨3102889,3424204⟩,
  ⟨3102842,3424163⟩,
  ⟨3102795,3424122⟩,
  ⟨3102748,3424081⟩,
  ⟨3102701,3424040⟩,
  ⟨3102654,3423999⟩,
  ⟨3102606,3423958⟩,
  ⟨3102559,3423917⟩,
  ⟨3102512,3423876⟩,
  ⟨3102465,3423835⟩,
  ⟨3102418,3423794⟩,
  ⟨3102371,3423753⟩,
  ⟨3102324,3423712⟩,
  ⟨3102277,3423671⟩,
  ⟨3102230,3423630⟩,
  ⟨3102183,3423589⟩,
  ⟨3102137,3423549⟩,
  ⟨3102090,3423508⟩
]

theorem screenA104000Block13248_13280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13248 screenA104000Boundary13280 screenA104000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13248 screenA104000Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13280_13312 : List CellEndpoint := [
  ⟨3102043,3423467⟩,
  ⟨3101996,3423426⟩,
  ⟨3101949,3423385⟩,
  ⟨3101902,3423344⟩,
  ⟨3101855,3423303⟩,
  ⟨3101808,3423262⟩,
  ⟨3101761,3423221⟩,
  ⟨3101714,3423180⟩,
  ⟨3101667,3423139⟩,
  ⟨3101620,3423098⟩,
  ⟨3101573,3423057⟩,
  ⟨3101526,3423017⟩,
  ⟨3101479,3422976⟩,
  ⟨3101432,3422935⟩,
  ⟨3101385,3422894⟩,
  ⟨3101338,3422853⟩,
  ⟨3101291,3422812⟩,
  ⟨3101244,3422771⟩,
  ⟨3101197,3422730⟩,
  ⟨3101150,3422689⟩,
  ⟨3101103,3422649⟩,
  ⟨3101057,3422608⟩,
  ⟨3101010,3422567⟩,
  ⟨3100963,3422526⟩,
  ⟨3100916,3422485⟩,
  ⟨3100869,3422444⟩,
  ⟨3100822,3422403⟩,
  ⟨3100775,3422362⟩,
  ⟨3100728,3422322⟩,
  ⟨3100681,3422281⟩,
  ⟨3100634,3422240⟩,
  ⟨3100587,3422199⟩
]

theorem screenA104000Block13280_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13280 screenA104000Boundary13312 screenA104000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13280 screenA104000Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12800_12864 : List CellEndpoint := screenA104000Rows12800_12832++screenA104000Rows12832_12864
theorem screenA104000Block12800_12864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12800 screenA104000Boundary12864 screenA104000Rows12800_12864 :=
  screenA104000Block12800_12832.append screenA104000Block12832_12864

def screenA104000Rows12864_12928 : List CellEndpoint := screenA104000Rows12864_12896++screenA104000Rows12896_12928
theorem screenA104000Block12864_12928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12864 screenA104000Boundary12928 screenA104000Rows12864_12928 :=
  screenA104000Block12864_12896.append screenA104000Block12896_12928

def screenA104000Rows12800_12928 : List CellEndpoint := screenA104000Rows12800_12864++screenA104000Rows12864_12928
theorem screenA104000Block12800_12928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12800 screenA104000Boundary12928 screenA104000Rows12800_12928 :=
  screenA104000Block12800_12864.append screenA104000Block12864_12928

def screenA104000Rows12928_12992 : List CellEndpoint := screenA104000Rows12928_12960++screenA104000Rows12960_12992
theorem screenA104000Block12928_12992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12928 screenA104000Boundary12992 screenA104000Rows12928_12992 :=
  screenA104000Block12928_12960.append screenA104000Block12960_12992

def screenA104000Rows12992_13056 : List CellEndpoint := screenA104000Rows12992_13024++screenA104000Rows13024_13056
theorem screenA104000Block12992_13056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12992 screenA104000Boundary13056 screenA104000Rows12992_13056 :=
  screenA104000Block12992_13024.append screenA104000Block13024_13056

def screenA104000Rows12928_13056 : List CellEndpoint := screenA104000Rows12928_12992++screenA104000Rows12992_13056
theorem screenA104000Block12928_13056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12928 screenA104000Boundary13056 screenA104000Rows12928_13056 :=
  screenA104000Block12928_12992.append screenA104000Block12992_13056

def screenA104000Rows12800_13056 : List CellEndpoint := screenA104000Rows12800_12928++screenA104000Rows12928_13056
theorem screenA104000Block12800_13056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12800 screenA104000Boundary13056 screenA104000Rows12800_13056 :=
  screenA104000Block12800_12928.append screenA104000Block12928_13056

def screenA104000Rows13056_13120 : List CellEndpoint := screenA104000Rows13056_13088++screenA104000Rows13088_13120
theorem screenA104000Block13056_13120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13056 screenA104000Boundary13120 screenA104000Rows13056_13120 :=
  screenA104000Block13056_13088.append screenA104000Block13088_13120

def screenA104000Rows13120_13184 : List CellEndpoint := screenA104000Rows13120_13152++screenA104000Rows13152_13184
theorem screenA104000Block13120_13184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13120 screenA104000Boundary13184 screenA104000Rows13120_13184 :=
  screenA104000Block13120_13152.append screenA104000Block13152_13184

def screenA104000Rows13056_13184 : List CellEndpoint := screenA104000Rows13056_13120++screenA104000Rows13120_13184
theorem screenA104000Block13056_13184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13056 screenA104000Boundary13184 screenA104000Rows13056_13184 :=
  screenA104000Block13056_13120.append screenA104000Block13120_13184

def screenA104000Rows13184_13248 : List CellEndpoint := screenA104000Rows13184_13216++screenA104000Rows13216_13248
theorem screenA104000Block13184_13248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13184 screenA104000Boundary13248 screenA104000Rows13184_13248 :=
  screenA104000Block13184_13216.append screenA104000Block13216_13248

def screenA104000Rows13248_13312 : List CellEndpoint := screenA104000Rows13248_13280++screenA104000Rows13280_13312
theorem screenA104000Block13248_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13248 screenA104000Boundary13312 screenA104000Rows13248_13312 :=
  screenA104000Block13248_13280.append screenA104000Block13280_13312

def screenA104000Rows13184_13312 : List CellEndpoint := screenA104000Rows13184_13248++screenA104000Rows13248_13312
theorem screenA104000Block13184_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13184 screenA104000Boundary13312 screenA104000Rows13184_13312 :=
  screenA104000Block13184_13248.append screenA104000Block13248_13312

def screenA104000Rows13056_13312 : List CellEndpoint := screenA104000Rows13056_13184++screenA104000Rows13184_13312
theorem screenA104000Block13056_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13056 screenA104000Boundary13312 screenA104000Rows13056_13312 :=
  screenA104000Block13056_13184.append screenA104000Block13184_13312

def screenA104000Rows12800_13312 : List CellEndpoint := screenA104000Rows12800_13056++screenA104000Rows13056_13312
theorem screenA104000Block12800_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12800 screenA104000Boundary13312 screenA104000Rows12800_13312 :=
  screenA104000Block12800_13056.append screenA104000Block13056_13312

end V8.RealModel.ScreenGrid
