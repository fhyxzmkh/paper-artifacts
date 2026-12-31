import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows13824_13856 : List CellEndpoint := [
  ⟨3126188,3446977⟩,
  ⟨3126143,3446938⟩,
  ⟨3126098,3446898⟩,
  ⟨3126053,3446859⟩,
  ⟨3126008,3446820⟩,
  ⟨3125963,3446781⟩,
  ⟨3125918,3446742⟩,
  ⟨3125873,3446703⟩,
  ⟨3125828,3446664⟩,
  ⟨3125783,3446625⟩,
  ⟨3125738,3446586⟩,
  ⟨3125693,3446547⟩,
  ⟨3125648,3446508⟩,
  ⟨3125603,3446469⟩,
  ⟨3125558,3446430⟩,
  ⟨3125513,3446391⟩,
  ⟨3125468,3446352⟩,
  ⟨3125423,3446312⟩,
  ⟨3125378,3446273⟩,
  ⟨3125333,3446234⟩,
  ⟨3125288,3446195⟩,
  ⟨3125243,3446156⟩,
  ⟨3125198,3446117⟩,
  ⟨3125153,3446078⟩,
  ⟨3125108,3446039⟩,
  ⟨3125063,3446000⟩,
  ⟨3125018,3445961⟩,
  ⟨3124973,3445922⟩,
  ⟨3124928,3445883⟩,
  ⟨3124883,3445844⟩,
  ⟨3124838,3445805⟩,
  ⟨3124793,3445766⟩
]

theorem screenA121100Block13824_13856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13824 screenA121100Boundary13856 screenA121100Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13824 screenA121100Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13856_13888 : List CellEndpoint := [
  ⟨3124748,3445727⟩,
  ⟨3124703,3445688⟩,
  ⟨3124659,3445649⟩,
  ⟨3124614,3445610⟩,
  ⟨3124569,3445571⟩,
  ⟨3124524,3445532⟩,
  ⟨3124479,3445493⟩,
  ⟨3124434,3445454⟩,
  ⟨3124389,3445415⟩,
  ⟨3124344,3445376⟩,
  ⟨3124299,3445337⟩,
  ⟨3124254,3445298⟩,
  ⟨3124209,3445259⟩,
  ⟨3124164,3445220⟩,
  ⟨3124120,3445181⟩,
  ⟨3124075,3445142⟩,
  ⟨3124030,3445103⟩,
  ⟨3123985,3445064⟩,
  ⟨3123940,3445025⟩,
  ⟨3123895,3444986⟩,
  ⟨3123850,3444947⟩,
  ⟨3123805,3444908⟩,
  ⟨3123760,3444869⟩,
  ⟨3123715,3444831⟩,
  ⟨3123671,3444792⟩,
  ⟨3123626,3444753⟩,
  ⟨3123581,3444714⟩,
  ⟨3123536,3444675⟩,
  ⟨3123491,3444636⟩,
  ⟨3123446,3444597⟩,
  ⟨3123401,3444558⟩,
  ⟨3123356,3444519⟩
]

theorem screenA121100Block13856_13888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13856 screenA121100Boundary13888 screenA121100Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13856 screenA121100Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13888_13920 : List CellEndpoint := [
  ⟨3123312,3444480⟩,
  ⟨3123267,3444441⟩,
  ⟨3123222,3444402⟩,
  ⟨3123177,3444363⟩,
  ⟨3123132,3444324⟩,
  ⟨3123087,3444285⟩,
  ⟨3123042,3444246⟩,
  ⟨3122998,3444208⟩,
  ⟨3122953,3444169⟩,
  ⟨3122908,3444130⟩,
  ⟨3122863,3444091⟩,
  ⟨3122818,3444052⟩,
  ⟨3122773,3444013⟩,
  ⟨3122729,3443974⟩,
  ⟨3122684,3443935⟩,
  ⟨3122639,3443896⟩,
  ⟨3122594,3443857⟩,
  ⟨3122549,3443819⟩,
  ⟨3122504,3443780⟩,
  ⟨3122460,3443741⟩,
  ⟨3122415,3443702⟩,
  ⟨3122370,3443663⟩,
  ⟨3122325,3443624⟩,
  ⟨3122280,3443585⟩,
  ⟨3122235,3443546⟩,
  ⟨3122191,3443508⟩,
  ⟨3122146,3443469⟩,
  ⟨3122101,3443430⟩,
  ⟨3122056,3443391⟩,
  ⟨3122011,3443352⟩,
  ⟨3121967,3443313⟩,
  ⟨3121922,3443274⟩
]

theorem screenA121100Block13888_13920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13888 screenA121100Boundary13920 screenA121100Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13888 screenA121100Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13920_13952 : List CellEndpoint := [
  ⟨3121877,3443235⟩,
  ⟨3121832,3443197⟩,
  ⟨3121787,3443158⟩,
  ⟨3121743,3443119⟩,
  ⟨3121698,3443080⟩,
  ⟨3121653,3443041⟩,
  ⟨3121608,3443002⟩,
  ⟨3121563,3442964⟩,
  ⟨3121519,3442925⟩,
  ⟨3121474,3442886⟩,
  ⟨3121429,3442847⟩,
  ⟨3121384,3442808⟩,
  ⟨3121340,3442769⟩,
  ⟨3121295,3442731⟩,
  ⟨3121250,3442692⟩,
  ⟨3121205,3442653⟩,
  ⟨3121160,3442614⟩,
  ⟨3121116,3442575⟩,
  ⟨3121071,3442536⟩,
  ⟨3121026,3442498⟩,
  ⟨3120981,3442459⟩,
  ⟨3120937,3442420⟩,
  ⟨3120892,3442381⟩,
  ⟨3120847,3442342⟩,
  ⟨3120802,3442304⟩,
  ⟨3120758,3442265⟩,
  ⟨3120713,3442226⟩,
  ⟨3120668,3442187⟩,
  ⟨3120623,3442149⟩,
  ⟨3120579,3442110⟩,
  ⟨3120534,3442071⟩,
  ⟨3120489,3442032⟩
]

theorem screenA121100Block13920_13952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13920 screenA121100Boundary13952 screenA121100Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13920 screenA121100Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13952_13984 : List CellEndpoint := [
  ⟨3120445,3441993⟩,
  ⟨3120400,3441955⟩,
  ⟨3120355,3441916⟩,
  ⟨3120310,3441877⟩,
  ⟨3120266,3441838⟩,
  ⟨3120221,3441800⟩,
  ⟨3120176,3441761⟩,
  ⟨3120132,3441722⟩,
  ⟨3120087,3441683⟩,
  ⟨3120042,3441644⟩,
  ⟨3119997,3441606⟩,
  ⟨3119953,3441567⟩,
  ⟨3119908,3441528⟩,
  ⟨3119863,3441489⟩,
  ⟨3119819,3441451⟩,
  ⟨3119774,3441412⟩,
  ⟨3119729,3441373⟩,
  ⟨3119685,3441335⟩,
  ⟨3119640,3441296⟩,
  ⟨3119595,3441257⟩,
  ⟨3119551,3441218⟩,
  ⟨3119506,3441180⟩,
  ⟨3119461,3441141⟩,
  ⟨3119417,3441102⟩,
  ⟨3119372,3441063⟩,
  ⟨3119327,3441025⟩,
  ⟨3119283,3440986⟩,
  ⟨3119238,3440947⟩,
  ⟨3119193,3440909⟩,
  ⟨3119149,3440870⟩,
  ⟨3119104,3440831⟩,
  ⟨3119059,3440792⟩
]

theorem screenA121100Block13952_13984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13952 screenA121100Boundary13984 screenA121100Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13952 screenA121100Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13984_14016 : List CellEndpoint := [
  ⟨3119015,3440754⟩,
  ⟨3118970,3440715⟩,
  ⟨3118925,3440676⟩,
  ⟨3118881,3440638⟩,
  ⟨3118836,3440599⟩,
  ⟨3118792,3440560⟩,
  ⟨3118747,3440522⟩,
  ⟨3118702,3440483⟩,
  ⟨3118658,3440444⟩,
  ⟨3118613,3440406⟩,
  ⟨3118568,3440367⟩,
  ⟨3118524,3440328⟩,
  ⟨3118479,3440289⟩,
  ⟨3118435,3440251⟩,
  ⟨3118390,3440212⟩,
  ⟨3118345,3440173⟩,
  ⟨3118301,3440135⟩,
  ⟨3118256,3440096⟩,
  ⟨3118212,3440058⟩,
  ⟨3118167,3440019⟩,
  ⟨3118122,3439980⟩,
  ⟨3118078,3439942⟩,
  ⟨3118033,3439903⟩,
  ⟨3117989,3439864⟩,
  ⟨3117944,3439826⟩,
  ⟨3117899,3439787⟩,
  ⟨3117855,3439748⟩,
  ⟨3117810,3439710⟩,
  ⟨3117766,3439671⟩,
  ⟨3117721,3439632⟩,
  ⟨3117676,3439594⟩,
  ⟨3117632,3439555⟩
]

theorem screenA121100Block13984_14016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13984 screenA121100Boundary14016 screenA121100Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13984 screenA121100Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14016_14048 : List CellEndpoint := [
  ⟨3117587,3439517⟩,
  ⟨3117543,3439478⟩,
  ⟨3117498,3439439⟩,
  ⟨3117454,3439401⟩,
  ⟨3117409,3439362⟩,
  ⟨3117365,3439323⟩,
  ⟨3117320,3439285⟩,
  ⟨3117275,3439246⟩,
  ⟨3117231,3439208⟩,
  ⟨3117186,3439169⟩,
  ⟨3117142,3439130⟩,
  ⟨3117097,3439092⟩,
  ⟨3117053,3439053⟩,
  ⟨3117008,3439015⟩,
  ⟨3116964,3438976⟩,
  ⟨3116919,3438937⟩,
  ⟨3116874,3438899⟩,
  ⟨3116830,3438860⟩,
  ⟨3116785,3438822⟩,
  ⟨3116741,3438783⟩,
  ⟨3116696,3438745⟩,
  ⟨3116652,3438706⟩,
  ⟨3116607,3438667⟩,
  ⟨3116563,3438629⟩,
  ⟨3116518,3438590⟩,
  ⟨3116474,3438552⟩,
  ⟨3116429,3438513⟩,
  ⟨3116385,3438475⟩,
  ⟨3116340,3438436⟩,
  ⟨3116296,3438397⟩,
  ⟨3116251,3438359⟩,
  ⟨3116207,3438320⟩
]

theorem screenA121100Block14016_14048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14016 screenA121100Boundary14048 screenA121100Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14016 screenA121100Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14048_14080 : List CellEndpoint := [
  ⟨3116162,3438282⟩,
  ⟨3116118,3438243⟩,
  ⟨3116073,3438205⟩,
  ⟨3116029,3438166⟩,
  ⟨3115984,3438128⟩,
  ⟨3115940,3438089⟩,
  ⟨3115895,3438051⟩,
  ⟨3115851,3438012⟩,
  ⟨3115806,3437973⟩,
  ⟨3115762,3437935⟩,
  ⟨3115717,3437896⟩,
  ⟨3115673,3437858⟩,
  ⟨3115628,3437819⟩,
  ⟨3115584,3437781⟩,
  ⟨3115539,3437742⟩,
  ⟨3115495,3437704⟩,
  ⟨3115450,3437665⟩,
  ⟨3115406,3437627⟩,
  ⟨3115361,3437588⟩,
  ⟨3115317,3437550⟩,
  ⟨3115272,3437511⟩,
  ⟨3115228,3437473⟩,
  ⟨3115184,3437434⟩,
  ⟨3115139,3437396⟩,
  ⟨3115095,3437357⟩,
  ⟨3115050,3437319⟩,
  ⟨3115006,3437280⟩,
  ⟨3114961,3437242⟩,
  ⟨3114917,3437203⟩,
  ⟨3114872,3437165⟩,
  ⟨3114828,3437126⟩,
  ⟨3114784,3437088⟩
]

theorem screenA121100Block14048_14080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14048 screenA121100Boundary14080 screenA121100Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14048 screenA121100Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14080_14112 : List CellEndpoint := [
  ⟨3114739,3437049⟩,
  ⟨3114695,3437011⟩,
  ⟨3114650,3436972⟩,
  ⟨3114606,3436934⟩,
  ⟨3114561,3436896⟩,
  ⟨3114517,3436857⟩,
  ⟨3114473,3436819⟩,
  ⟨3114428,3436780⟩,
  ⟨3114384,3436742⟩,
  ⟨3114339,3436703⟩,
  ⟨3114295,3436665⟩,
  ⟨3114251,3436626⟩,
  ⟨3114206,3436588⟩,
  ⟨3114162,3436549⟩,
  ⟨3114117,3436511⟩,
  ⟨3114073,3436473⟩,
  ⟨3114029,3436434⟩,
  ⟨3113984,3436396⟩,
  ⟨3113940,3436357⟩,
  ⟨3113895,3436319⟩,
  ⟨3113851,3436280⟩,
  ⟨3113807,3436242⟩,
  ⟨3113762,3436204⟩,
  ⟨3113718,3436165⟩,
  ⟨3113674,3436127⟩,
  ⟨3113629,3436088⟩,
  ⟨3113585,3436050⟩,
  ⟨3113540,3436011⟩,
  ⟨3113496,3435973⟩,
  ⟨3113452,3435935⟩,
  ⟨3113407,3435896⟩,
  ⟨3113363,3435858⟩
]

theorem screenA121100Block14080_14112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14080 screenA121100Boundary14112 screenA121100Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14080 screenA121100Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14112_14144 : List CellEndpoint := [
  ⟨3113319,3435819⟩,
  ⟨3113274,3435781⟩,
  ⟨3113230,3435743⟩,
  ⟨3113186,3435704⟩,
  ⟨3113141,3435666⟩,
  ⟨3113097,3435628⟩,
  ⟨3113053,3435589⟩,
  ⟨3113008,3435551⟩,
  ⟨3112964,3435512⟩,
  ⟨3112919,3435474⟩,
  ⟨3112875,3435436⟩,
  ⟨3112831,3435397⟩,
  ⟨3112786,3435359⟩,
  ⟨3112742,3435321⟩,
  ⟨3112698,3435282⟩,
  ⟨3112654,3435244⟩,
  ⟨3112609,3435205⟩,
  ⟨3112565,3435167⟩,
  ⟨3112521,3435129⟩,
  ⟨3112476,3435090⟩,
  ⟨3112432,3435052⟩,
  ⟨3112388,3435014⟩,
  ⟨3112343,3434975⟩,
  ⟨3112299,3434937⟩,
  ⟨3112255,3434899⟩,
  ⟨3112210,3434860⟩,
  ⟨3112166,3434822⟩,
  ⟨3112122,3434784⟩,
  ⟨3112078,3434745⟩,
  ⟨3112033,3434707⟩,
  ⟨3111989,3434669⟩,
  ⟨3111945,3434630⟩
]

theorem screenA121100Block14112_14144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14112 screenA121100Boundary14144 screenA121100Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14112 screenA121100Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14144_14176 : List CellEndpoint := [
  ⟨3111900,3434592⟩,
  ⟨3111856,3434554⟩,
  ⟨3111812,3434515⟩,
  ⟨3111768,3434477⟩,
  ⟨3111723,3434439⟩,
  ⟨3111679,3434400⟩,
  ⟨3111635,3434362⟩,
  ⟨3111590,3434324⟩,
  ⟨3111546,3434285⟩,
  ⟨3111502,3434247⟩,
  ⟨3111458,3434209⟩,
  ⟨3111413,3434171⟩,
  ⟨3111369,3434132⟩,
  ⟨3111325,3434094⟩,
  ⟨3111281,3434056⟩,
  ⟨3111236,3434017⟩,
  ⟨3111192,3433979⟩,
  ⟨3111148,3433941⟩,
  ⟨3111104,3433903⟩,
  ⟨3111059,3433864⟩,
  ⟨3111015,3433826⟩,
  ⟨3110971,3433788⟩,
  ⟨3110927,3433749⟩,
  ⟨3110882,3433711⟩,
  ⟨3110838,3433673⟩,
  ⟨3110794,3433635⟩,
  ⟨3110750,3433596⟩,
  ⟨3110705,3433558⟩,
  ⟨3110661,3433520⟩,
  ⟨3110617,3433482⟩,
  ⟨3110573,3433443⟩,
  ⟨3110529,3433405⟩
]

theorem screenA121100Block14144_14176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14144 screenA121100Boundary14176 screenA121100Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14144 screenA121100Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14176_14208 : List CellEndpoint := [
  ⟨3110484,3433367⟩,
  ⟨3110440,3433329⟩,
  ⟨3110396,3433290⟩,
  ⟨3110352,3433252⟩,
  ⟨3110308,3433214⟩,
  ⟨3110263,3433176⟩,
  ⟨3110219,3433137⟩,
  ⟨3110175,3433099⟩,
  ⟨3110131,3433061⟩,
  ⟨3110087,3433023⟩,
  ⟨3110042,3432984⟩,
  ⟨3109998,3432946⟩,
  ⟨3109954,3432908⟩,
  ⟨3109910,3432870⟩,
  ⟨3109866,3432832⟩,
  ⟨3109821,3432793⟩,
  ⟨3109777,3432755⟩,
  ⟨3109733,3432717⟩,
  ⟨3109689,3432679⟩,
  ⟨3109645,3432640⟩,
  ⟨3109601,3432602⟩,
  ⟨3109556,3432564⟩,
  ⟨3109512,3432526⟩,
  ⟨3109468,3432488⟩,
  ⟨3109424,3432450⟩,
  ⟨3109380,3432411⟩,
  ⟨3109336,3432373⟩,
  ⟨3109292,3432335⟩,
  ⟨3109247,3432297⟩,
  ⟨3109203,3432259⟩,
  ⟨3109159,3432220⟩,
  ⟨3109115,3432182⟩
]

theorem screenA121100Block14176_14208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14176 screenA121100Boundary14208 screenA121100Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14176 screenA121100Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14208_14240 : List CellEndpoint := [
  ⟨3109071,3432144⟩,
  ⟨3109027,3432106⟩,
  ⟨3108983,3432068⟩,
  ⟨3108938,3432030⟩,
  ⟨3108894,3431991⟩,
  ⟨3108850,3431953⟩,
  ⟨3108806,3431915⟩,
  ⟨3108762,3431877⟩,
  ⟨3108718,3431839⟩,
  ⟨3108674,3431801⟩,
  ⟨3108629,3431762⟩,
  ⟨3108585,3431724⟩,
  ⟨3108541,3431686⟩,
  ⟨3108497,3431648⟩,
  ⟨3108453,3431610⟩,
  ⟨3108409,3431572⟩,
  ⟨3108365,3431534⟩,
  ⟨3108321,3431495⟩,
  ⟨3108277,3431457⟩,
  ⟨3108232,3431419⟩,
  ⟨3108188,3431381⟩,
  ⟨3108144,3431343⟩,
  ⟨3108100,3431305⟩,
  ⟨3108056,3431267⟩,
  ⟨3108012,3431229⟩,
  ⟨3107968,3431190⟩,
  ⟨3107924,3431152⟩,
  ⟨3107880,3431114⟩,
  ⟨3107836,3431076⟩,
  ⟨3107792,3431038⟩,
  ⟨3107747,3431000⟩,
  ⟨3107703,3430962⟩
]

theorem screenA121100Block14208_14240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14208 screenA121100Boundary14240 screenA121100Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14208 screenA121100Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14240_14272 : List CellEndpoint := [
  ⟨3107659,3430924⟩,
  ⟨3107615,3430886⟩,
  ⟨3107571,3430847⟩,
  ⟨3107527,3430809⟩,
  ⟨3107483,3430771⟩,
  ⟨3107439,3430733⟩,
  ⟨3107395,3430695⟩,
  ⟨3107351,3430657⟩,
  ⟨3107307,3430619⟩,
  ⟨3107263,3430581⟩,
  ⟨3107219,3430543⟩,
  ⟨3107175,3430505⟩,
  ⟨3107131,3430467⟩,
  ⟨3107087,3430429⟩,
  ⟨3107043,3430390⟩,
  ⟨3106999,3430352⟩,
  ⟨3106954,3430314⟩,
  ⟨3106910,3430276⟩,
  ⟨3106866,3430238⟩,
  ⟨3106822,3430200⟩,
  ⟨3106778,3430162⟩,
  ⟨3106734,3430124⟩,
  ⟨3106690,3430086⟩,
  ⟨3106646,3430048⟩,
  ⟨3106602,3430010⟩,
  ⟨3106558,3429972⟩,
  ⟨3106514,3429934⟩,
  ⟨3106470,3429896⟩,
  ⟨3106426,3429858⟩,
  ⟨3106382,3429820⟩,
  ⟨3106338,3429782⟩,
  ⟨3106294,3429744⟩
]

theorem screenA121100Block14240_14272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14240 screenA121100Boundary14272 screenA121100Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14240 screenA121100Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14272_14304 : List CellEndpoint := [
  ⟨3106250,3429706⟩,
  ⟨3106206,3429668⟩,
  ⟨3106162,3429630⟩,
  ⟨3106118,3429592⟩,
  ⟨3106074,3429554⟩,
  ⟨3106030,3429516⟩,
  ⟨3105986,3429477⟩,
  ⟨3105942,3429439⟩,
  ⟨3105898,3429401⟩,
  ⟨3105854,3429363⟩,
  ⟨3105810,3429325⟩,
  ⟨3105766,3429287⟩,
  ⟨3105722,3429249⟩,
  ⟨3105678,3429211⟩,
  ⟨3105634,3429173⟩,
  ⟨3105590,3429135⟩,
  ⟨3105546,3429097⟩,
  ⟨3105502,3429059⟩,
  ⟨3105458,3429021⟩,
  ⟨3105415,3428984⟩,
  ⟨3105371,3428946⟩,
  ⟨3105327,3428908⟩,
  ⟨3105283,3428870⟩,
  ⟨3105239,3428832⟩,
  ⟨3105195,3428794⟩,
  ⟨3105151,3428756⟩,
  ⟨3105107,3428718⟩,
  ⟨3105063,3428680⟩,
  ⟨3105019,3428642⟩,
  ⟨3104975,3428604⟩,
  ⟨3104931,3428566⟩,
  ⟨3104887,3428528⟩
]

theorem screenA121100Block14272_14304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14272 screenA121100Boundary14304 screenA121100Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14272 screenA121100Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows14304_14336 : List CellEndpoint := [
  ⟨3104843,3428490⟩,
  ⟨3104799,3428452⟩,
  ⟨3104755,3428414⟩,
  ⟨3104711,3428376⟩,
  ⟨3104668,3428338⟩,
  ⟨3104624,3428300⟩,
  ⟨3104580,3428262⟩,
  ⟨3104536,3428224⟩,
  ⟨3104492,3428186⟩,
  ⟨3104448,3428148⟩,
  ⟨3104404,3428111⟩,
  ⟨3104360,3428073⟩,
  ⟨3104316,3428035⟩,
  ⟨3104272,3427997⟩,
  ⟨3104228,3427959⟩,
  ⟨3104185,3427921⟩,
  ⟨3104141,3427883⟩,
  ⟨3104097,3427845⟩,
  ⟨3104053,3427807⟩,
  ⟨3104009,3427769⟩,
  ⟨3103965,3427731⟩,
  ⟨3103921,3427693⟩,
  ⟨3103877,3427656⟩,
  ⟨3103833,3427618⟩,
  ⟨3103790,3427580⟩,
  ⟨3103746,3427542⟩,
  ⟨3103702,3427504⟩,
  ⟨3103658,3427466⟩,
  ⟨3103614,3427428⟩,
  ⟨3103570,3427390⟩,
  ⟨3103526,3427352⟩,
  ⟨3103482,3427314⟩
]

theorem screenA121100Block14304_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14304 screenA121100Boundary14336 screenA121100Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 14304 screenA121100Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13824_13888 : List CellEndpoint := screenA121100Rows13824_13856++screenA121100Rows13856_13888
theorem screenA121100Block13824_13888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13824 screenA121100Boundary13888 screenA121100Rows13824_13888 :=
  screenA121100Block13824_13856.append screenA121100Block13856_13888

def screenA121100Rows13888_13952 : List CellEndpoint := screenA121100Rows13888_13920++screenA121100Rows13920_13952
theorem screenA121100Block13888_13952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13888 screenA121100Boundary13952 screenA121100Rows13888_13952 :=
  screenA121100Block13888_13920.append screenA121100Block13920_13952

def screenA121100Rows13824_13952 : List CellEndpoint := screenA121100Rows13824_13888++screenA121100Rows13888_13952
theorem screenA121100Block13824_13952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13824 screenA121100Boundary13952 screenA121100Rows13824_13952 :=
  screenA121100Block13824_13888.append screenA121100Block13888_13952

def screenA121100Rows13952_14016 : List CellEndpoint := screenA121100Rows13952_13984++screenA121100Rows13984_14016
theorem screenA121100Block13952_14016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13952 screenA121100Boundary14016 screenA121100Rows13952_14016 :=
  screenA121100Block13952_13984.append screenA121100Block13984_14016

def screenA121100Rows14016_14080 : List CellEndpoint := screenA121100Rows14016_14048++screenA121100Rows14048_14080
theorem screenA121100Block14016_14080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14016 screenA121100Boundary14080 screenA121100Rows14016_14080 :=
  screenA121100Block14016_14048.append screenA121100Block14048_14080

def screenA121100Rows13952_14080 : List CellEndpoint := screenA121100Rows13952_14016++screenA121100Rows14016_14080
theorem screenA121100Block13952_14080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13952 screenA121100Boundary14080 screenA121100Rows13952_14080 :=
  screenA121100Block13952_14016.append screenA121100Block14016_14080

def screenA121100Rows13824_14080 : List CellEndpoint := screenA121100Rows13824_13952++screenA121100Rows13952_14080
theorem screenA121100Block13824_14080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13824 screenA121100Boundary14080 screenA121100Rows13824_14080 :=
  screenA121100Block13824_13952.append screenA121100Block13952_14080

def screenA121100Rows14080_14144 : List CellEndpoint := screenA121100Rows14080_14112++screenA121100Rows14112_14144
theorem screenA121100Block14080_14144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14080 screenA121100Boundary14144 screenA121100Rows14080_14144 :=
  screenA121100Block14080_14112.append screenA121100Block14112_14144

def screenA121100Rows14144_14208 : List CellEndpoint := screenA121100Rows14144_14176++screenA121100Rows14176_14208
theorem screenA121100Block14144_14208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14144 screenA121100Boundary14208 screenA121100Rows14144_14208 :=
  screenA121100Block14144_14176.append screenA121100Block14176_14208

def screenA121100Rows14080_14208 : List CellEndpoint := screenA121100Rows14080_14144++screenA121100Rows14144_14208
theorem screenA121100Block14080_14208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14080 screenA121100Boundary14208 screenA121100Rows14080_14208 :=
  screenA121100Block14080_14144.append screenA121100Block14144_14208

def screenA121100Rows14208_14272 : List CellEndpoint := screenA121100Rows14208_14240++screenA121100Rows14240_14272
theorem screenA121100Block14208_14272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14208 screenA121100Boundary14272 screenA121100Rows14208_14272 :=
  screenA121100Block14208_14240.append screenA121100Block14240_14272

def screenA121100Rows14272_14336 : List CellEndpoint := screenA121100Rows14272_14304++screenA121100Rows14304_14336
theorem screenA121100Block14272_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14272 screenA121100Boundary14336 screenA121100Rows14272_14336 :=
  screenA121100Block14272_14304.append screenA121100Block14304_14336

def screenA121100Rows14208_14336 : List CellEndpoint := screenA121100Rows14208_14272++screenA121100Rows14272_14336
theorem screenA121100Block14208_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14208 screenA121100Boundary14336 screenA121100Rows14208_14336 :=
  screenA121100Block14208_14272.append screenA121100Block14272_14336

def screenA121100Rows14080_14336 : List CellEndpoint := screenA121100Rows14080_14208++screenA121100Rows14208_14336
theorem screenA121100Block14080_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14080 screenA121100Boundary14336 screenA121100Rows14080_14336 :=
  screenA121100Block14080_14208.append screenA121100Block14208_14336

def screenA121100Rows13824_14336 : List CellEndpoint := screenA121100Rows13824_14080++screenA121100Rows14080_14336
theorem screenA121100Block13824_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13824 screenA121100Boundary14336 screenA121100Rows13824_14336 :=
  screenA121100Block13824_14080.append screenA121100Block14080_14336

end V8.RealModel.ScreenGrid
