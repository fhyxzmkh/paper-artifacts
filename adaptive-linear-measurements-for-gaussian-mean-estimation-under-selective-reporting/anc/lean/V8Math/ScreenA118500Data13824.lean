import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows13824_13856 : List CellEndpoint := [
  ⟨3118592,3437909⟩,
  ⟨3118547,3437870⟩,
  ⟨3118502,3437831⟩,
  ⟨3118457,3437792⟩,
  ⟨3118413,3437753⟩,
  ⟨3118368,3437714⟩,
  ⟨3118323,3437674⟩,
  ⟨3118278,3437635⟩,
  ⟨3118233,3437596⟩,
  ⟨3118189,3437557⟩,
  ⟨3118144,3437518⟩,
  ⟨3118099,3437479⟩,
  ⟨3118054,3437439⟩,
  ⟨3118010,3437400⟩,
  ⟨3117965,3437361⟩,
  ⟨3117920,3437322⟩,
  ⟨3117875,3437283⟩,
  ⟨3117830,3437244⟩,
  ⟨3117786,3437205⟩,
  ⟨3117741,3437166⟩,
  ⟨3117696,3437126⟩,
  ⟨3117651,3437087⟩,
  ⟨3117607,3437048⟩,
  ⟨3117562,3437009⟩,
  ⟨3117517,3436970⟩,
  ⟨3117472,3436931⟩,
  ⟨3117428,3436892⟩,
  ⟨3117383,3436853⟩,
  ⟨3117338,3436813⟩,
  ⟨3117293,3436774⟩,
  ⟨3117249,3436735⟩,
  ⟨3117204,3436696⟩
]

theorem screenA118500Block13824_13856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13824 screenA118500Boundary13856 screenA118500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13824 screenA118500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13856_13888 : List CellEndpoint := [
  ⟨3117159,3436657⟩,
  ⟨3117115,3436618⟩,
  ⟨3117070,3436579⟩,
  ⟨3117025,3436540⟩,
  ⟨3116980,3436501⟩,
  ⟨3116936,3436462⟩,
  ⟨3116891,3436422⟩,
  ⟨3116846,3436383⟩,
  ⟨3116802,3436344⟩,
  ⟨3116757,3436305⟩,
  ⟨3116712,3436266⟩,
  ⟨3116667,3436227⟩,
  ⟨3116623,3436188⟩,
  ⟨3116578,3436149⟩,
  ⟨3116533,3436110⟩,
  ⟨3116489,3436071⟩,
  ⟨3116444,3436032⟩,
  ⟨3116399,3435993⟩,
  ⟨3116355,3435954⟩,
  ⟨3116310,3435915⟩,
  ⟨3116265,3435876⟩,
  ⟨3116221,3435836⟩,
  ⟨3116176,3435797⟩,
  ⟨3116131,3435758⟩,
  ⟨3116087,3435719⟩,
  ⟨3116042,3435680⟩,
  ⟨3115997,3435641⟩,
  ⟨3115953,3435602⟩,
  ⟨3115908,3435563⟩,
  ⟨3115863,3435524⟩,
  ⟨3115819,3435485⟩,
  ⟨3115774,3435446⟩
]

theorem screenA118500Block13856_13888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13856 screenA118500Boundary13888 screenA118500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13856 screenA118500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13888_13920 : List CellEndpoint := [
  ⟨3115729,3435407⟩,
  ⟨3115685,3435368⟩,
  ⟨3115640,3435329⟩,
  ⟨3115595,3435290⟩,
  ⟨3115551,3435251⟩,
  ⟨3115506,3435212⟩,
  ⟨3115461,3435173⟩,
  ⟨3115417,3435134⟩,
  ⟨3115372,3435095⟩,
  ⟨3115327,3435056⟩,
  ⟨3115283,3435017⟩,
  ⟨3115238,3434978⟩,
  ⟨3115194,3434939⟩,
  ⟨3115149,3434900⟩,
  ⟨3115104,3434861⟩,
  ⟨3115060,3434822⟩,
  ⟨3115015,3434783⟩,
  ⟨3114971,3434744⟩,
  ⟨3114926,3434705⟩,
  ⟨3114881,3434666⟩,
  ⟨3114837,3434627⟩,
  ⟨3114792,3434588⟩,
  ⟨3114747,3434549⟩,
  ⟨3114703,3434510⟩,
  ⟨3114658,3434471⟩,
  ⟨3114614,3434432⟩,
  ⟨3114569,3434393⟩,
  ⟨3114524,3434354⟩,
  ⟨3114480,3434315⟩,
  ⟨3114435,3434276⟩,
  ⟨3114391,3434238⟩,
  ⟨3114346,3434199⟩
]

theorem screenA118500Block13888_13920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13888 screenA118500Boundary13920 screenA118500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13888 screenA118500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13920_13952 : List CellEndpoint := [
  ⟨3114302,3434160⟩,
  ⟨3114257,3434121⟩,
  ⟨3114212,3434082⟩,
  ⟨3114168,3434043⟩,
  ⟨3114123,3434004⟩,
  ⟨3114079,3433965⟩,
  ⟨3114034,3433926⟩,
  ⟨3113990,3433887⟩,
  ⟨3113945,3433848⟩,
  ⟨3113900,3433809⟩,
  ⟨3113856,3433770⟩,
  ⟨3113811,3433731⟩,
  ⟨3113767,3433692⟩,
  ⟨3113722,3433654⟩,
  ⟨3113678,3433615⟩,
  ⟨3113633,3433576⟩,
  ⟨3113589,3433537⟩,
  ⟨3113544,3433498⟩,
  ⟨3113500,3433459⟩,
  ⟨3113455,3433420⟩,
  ⟨3113411,3433381⟩,
  ⟨3113366,3433342⟩,
  ⟨3113322,3433303⟩,
  ⟨3113277,3433265⟩,
  ⟨3113232,3433226⟩,
  ⟨3113188,3433187⟩,
  ⟨3113143,3433148⟩,
  ⟨3113099,3433109⟩,
  ⟨3113054,3433070⟩,
  ⟨3113010,3433031⟩,
  ⟨3112965,3432992⟩,
  ⟨3112921,3432954⟩
]

theorem screenA118500Block13920_13952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13920 screenA118500Boundary13952 screenA118500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13920 screenA118500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13952_13984 : List CellEndpoint := [
  ⟨3112876,3432915⟩,
  ⟨3112832,3432876⟩,
  ⟨3112787,3432837⟩,
  ⟨3112743,3432798⟩,
  ⟨3112698,3432759⟩,
  ⟨3112654,3432720⟩,
  ⟨3112609,3432682⟩,
  ⟨3112565,3432643⟩,
  ⟨3112521,3432604⟩,
  ⟨3112476,3432565⟩,
  ⟨3112432,3432526⟩,
  ⟨3112387,3432487⟩,
  ⟨3112343,3432448⟩,
  ⟨3112298,3432410⟩,
  ⟨3112254,3432371⟩,
  ⟨3112209,3432332⟩,
  ⟨3112165,3432293⟩,
  ⟨3112120,3432254⟩,
  ⟨3112076,3432215⟩,
  ⟨3112031,3432177⟩,
  ⟨3111987,3432138⟩,
  ⟨3111942,3432099⟩,
  ⟨3111898,3432060⟩,
  ⟨3111854,3432021⟩,
  ⟨3111809,3431983⟩,
  ⟨3111765,3431944⟩,
  ⟨3111720,3431905⟩,
  ⟨3111676,3431866⟩,
  ⟨3111631,3431827⟩,
  ⟨3111587,3431789⟩,
  ⟨3111543,3431750⟩,
  ⟨3111498,3431711⟩
]

theorem screenA118500Block13952_13984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13952 screenA118500Boundary13984 screenA118500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13952 screenA118500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13984_14016 : List CellEndpoint := [
  ⟨3111454,3431672⟩,
  ⟨3111409,3431633⟩,
  ⟨3111365,3431595⟩,
  ⟨3111320,3431556⟩,
  ⟨3111276,3431517⟩,
  ⟨3111232,3431478⟩,
  ⟨3111187,3431439⟩,
  ⟨3111143,3431401⟩,
  ⟨3111098,3431362⟩,
  ⟨3111054,3431323⟩,
  ⟨3111010,3431284⟩,
  ⟨3110965,3431246⟩,
  ⟨3110921,3431207⟩,
  ⟨3110876,3431168⟩,
  ⟨3110832,3431129⟩,
  ⟨3110788,3431091⟩,
  ⟨3110743,3431052⟩,
  ⟨3110699,3431013⟩,
  ⟨3110654,3430974⟩,
  ⟨3110610,3430936⟩,
  ⟨3110566,3430897⟩,
  ⟨3110521,3430858⟩,
  ⟨3110477,3430819⟩,
  ⟨3110432,3430781⟩,
  ⟨3110388,3430742⟩,
  ⟨3110344,3430703⟩,
  ⟨3110299,3430664⟩,
  ⟨3110255,3430626⟩,
  ⟨3110211,3430587⟩,
  ⟨3110166,3430548⟩,
  ⟨3110122,3430510⟩,
  ⟨3110077,3430471⟩
]

theorem screenA118500Block13984_14016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13984 screenA118500Boundary14016 screenA118500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13984 screenA118500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14016_14048 : List CellEndpoint := [
  ⟨3110033,3430432⟩,
  ⟨3109989,3430393⟩,
  ⟨3109944,3430355⟩,
  ⟨3109900,3430316⟩,
  ⟨3109856,3430277⟩,
  ⟨3109811,3430239⟩,
  ⟨3109767,3430200⟩,
  ⟨3109723,3430161⟩,
  ⟨3109678,3430122⟩,
  ⟨3109634,3430084⟩,
  ⟨3109590,3430045⟩,
  ⟨3109545,3430006⟩,
  ⟨3109501,3429968⟩,
  ⟨3109457,3429929⟩,
  ⟨3109412,3429890⟩,
  ⟨3109368,3429852⟩,
  ⟨3109324,3429813⟩,
  ⟨3109279,3429774⟩,
  ⟨3109235,3429736⟩,
  ⟨3109191,3429697⟩,
  ⟨3109146,3429658⟩,
  ⟨3109102,3429620⟩,
  ⟨3109058,3429581⟩,
  ⟨3109013,3429542⟩,
  ⟨3108969,3429504⟩,
  ⟨3108925,3429465⟩,
  ⟨3108881,3429426⟩,
  ⟨3108836,3429388⟩,
  ⟨3108792,3429349⟩,
  ⟨3108748,3429310⟩,
  ⟨3108703,3429272⟩,
  ⟨3108659,3429233⟩
]

theorem screenA118500Block14016_14048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14016 screenA118500Boundary14048 screenA118500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14016 screenA118500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14048_14080 : List CellEndpoint := [
  ⟨3108615,3429194⟩,
  ⟨3108571,3429156⟩,
  ⟨3108526,3429117⟩,
  ⟨3108482,3429079⟩,
  ⟨3108438,3429040⟩,
  ⟨3108393,3429001⟩,
  ⟨3108349,3428963⟩,
  ⟨3108305,3428924⟩,
  ⟨3108261,3428885⟩,
  ⟨3108216,3428847⟩,
  ⟨3108172,3428808⟩,
  ⟨3108128,3428770⟩,
  ⟨3108084,3428731⟩,
  ⟨3108039,3428692⟩,
  ⟨3107995,3428654⟩,
  ⟨3107951,3428615⟩,
  ⟨3107907,3428577⟩,
  ⟨3107862,3428538⟩,
  ⟨3107818,3428499⟩,
  ⟨3107774,3428461⟩,
  ⟨3107730,3428422⟩,
  ⟨3107685,3428384⟩,
  ⟨3107641,3428345⟩,
  ⟨3107597,3428306⟩,
  ⟨3107553,3428268⟩,
  ⟨3107508,3428229⟩,
  ⟨3107464,3428191⟩,
  ⟨3107420,3428152⟩,
  ⟨3107376,3428113⟩,
  ⟨3107332,3428075⟩,
  ⟨3107287,3428036⟩,
  ⟨3107243,3427998⟩
]

theorem screenA118500Block14048_14080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14048 screenA118500Boundary14080 screenA118500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14048 screenA118500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14080_14112 : List CellEndpoint := [
  ⟨3107199,3427959⟩,
  ⟨3107155,3427921⟩,
  ⟨3107111,3427882⟩,
  ⟨3107066,3427844⟩,
  ⟨3107022,3427805⟩,
  ⟨3106978,3427766⟩,
  ⟨3106934,3427728⟩,
  ⟨3106890,3427689⟩,
  ⟨3106845,3427651⟩,
  ⟨3106801,3427612⟩,
  ⟨3106757,3427574⟩,
  ⟨3106713,3427535⟩,
  ⟨3106669,3427497⟩,
  ⟨3106624,3427458⟩,
  ⟨3106580,3427420⟩,
  ⟨3106536,3427381⟩,
  ⟨3106492,3427343⟩,
  ⟨3106448,3427304⟩,
  ⟨3106404,3427265⟩,
  ⟨3106359,3427227⟩,
  ⟨3106315,3427188⟩,
  ⟨3106271,3427150⟩,
  ⟨3106227,3427111⟩,
  ⟨3106183,3427073⟩,
  ⟨3106139,3427034⟩,
  ⟨3106095,3426996⟩,
  ⟨3106050,3426957⟩,
  ⟨3106006,3426919⟩,
  ⟨3105962,3426880⟩,
  ⟨3105918,3426842⟩,
  ⟨3105874,3426803⟩,
  ⟨3105830,3426765⟩
]

theorem screenA118500Block14080_14112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14080 screenA118500Boundary14112 screenA118500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14080 screenA118500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14112_14144 : List CellEndpoint := [
  ⟨3105786,3426726⟩,
  ⟨3105741,3426688⟩,
  ⟨3105697,3426649⟩,
  ⟨3105653,3426611⟩,
  ⟨3105609,3426573⟩,
  ⟨3105565,3426534⟩,
  ⟨3105521,3426496⟩,
  ⟨3105477,3426457⟩,
  ⟨3105432,3426419⟩,
  ⟨3105388,3426380⟩,
  ⟨3105344,3426342⟩,
  ⟨3105300,3426303⟩,
  ⟨3105256,3426265⟩,
  ⟨3105212,3426226⟩,
  ⟨3105168,3426188⟩,
  ⟨3105124,3426149⟩,
  ⟨3105080,3426111⟩,
  ⟨3105035,3426072⟩,
  ⟨3104991,3426034⟩,
  ⟨3104947,3425996⟩,
  ⟨3104903,3425957⟩,
  ⟨3104859,3425919⟩,
  ⟨3104815,3425880⟩,
  ⟨3104771,3425842⟩,
  ⟨3104727,3425803⟩,
  ⟨3104683,3425765⟩,
  ⟨3104639,3425727⟩,
  ⟨3104595,3425688⟩,
  ⟨3104550,3425650⟩,
  ⟨3104506,3425611⟩,
  ⟨3104462,3425573⟩,
  ⟨3104418,3425534⟩
]

theorem screenA118500Block14112_14144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14112 screenA118500Boundary14144 screenA118500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14112 screenA118500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14144_14176 : List CellEndpoint := [
  ⟨3104374,3425496⟩,
  ⟨3104330,3425458⟩,
  ⟨3104286,3425419⟩,
  ⟨3104242,3425381⟩,
  ⟨3104198,3425342⟩,
  ⟨3104154,3425304⟩,
  ⟨3104110,3425266⟩,
  ⟨3104066,3425227⟩,
  ⟨3104022,3425189⟩,
  ⟨3103978,3425150⟩,
  ⟨3103934,3425112⟩,
  ⟨3103890,3425074⟩,
  ⟨3103846,3425035⟩,
  ⟨3103802,3424997⟩,
  ⟨3103758,3424959⟩,
  ⟨3103713,3424920⟩,
  ⟨3103669,3424882⟩,
  ⟨3103625,3424843⟩,
  ⟨3103581,3424805⟩,
  ⟨3103537,3424767⟩,
  ⟨3103493,3424728⟩,
  ⟨3103449,3424690⟩,
  ⟨3103405,3424652⟩,
  ⟨3103361,3424613⟩,
  ⟨3103317,3424575⟩,
  ⟨3103273,3424536⟩,
  ⟨3103229,3424498⟩,
  ⟨3103185,3424460⟩,
  ⟨3103141,3424421⟩,
  ⟨3103097,3424383⟩,
  ⟨3103053,3424345⟩,
  ⟨3103009,3424306⟩
]

theorem screenA118500Block14144_14176 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14144 screenA118500Boundary14176 screenA118500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14144 screenA118500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14176_14208 : List CellEndpoint := [
  ⟨3102965,3424268⟩,
  ⟨3102921,3424230⟩,
  ⟨3102877,3424191⟩,
  ⟨3102833,3424153⟩,
  ⟨3102789,3424115⟩,
  ⟨3102745,3424076⟩,
  ⟨3102701,3424038⟩,
  ⟨3102657,3424000⟩,
  ⟨3102613,3423961⟩,
  ⟨3102569,3423923⟩,
  ⟨3102525,3423885⟩,
  ⟨3102482,3423846⟩,
  ⟨3102438,3423808⟩,
  ⟨3102394,3423770⟩,
  ⟨3102350,3423732⟩,
  ⟨3102306,3423693⟩,
  ⟨3102262,3423655⟩,
  ⟨3102218,3423617⟩,
  ⟨3102174,3423578⟩,
  ⟨3102130,3423540⟩,
  ⟨3102086,3423502⟩,
  ⟨3102042,3423463⟩,
  ⟨3101998,3423425⟩,
  ⟨3101954,3423387⟩,
  ⟨3101910,3423349⟩,
  ⟨3101866,3423310⟩,
  ⟨3101822,3423272⟩,
  ⟨3101778,3423234⟩,
  ⟨3101734,3423196⟩,
  ⟨3101690,3423157⟩,
  ⟨3101647,3423119⟩,
  ⟨3101603,3423081⟩
]

theorem screenA118500Block14176_14208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14176 screenA118500Boundary14208 screenA118500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14176 screenA118500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14208_14240 : List CellEndpoint := [
  ⟨3101559,3423042⟩,
  ⟨3101515,3423004⟩,
  ⟨3101471,3422966⟩,
  ⟨3101427,3422928⟩,
  ⟨3101383,3422889⟩,
  ⟨3101339,3422851⟩,
  ⟨3101295,3422813⟩,
  ⟨3101251,3422775⟩,
  ⟨3101207,3422736⟩,
  ⟨3101163,3422698⟩,
  ⟨3101120,3422660⟩,
  ⟨3101076,3422622⟩,
  ⟨3101032,3422583⟩,
  ⟨3100988,3422545⟩,
  ⟨3100944,3422507⟩,
  ⟨3100900,3422469⟩,
  ⟨3100856,3422431⟩,
  ⟨3100812,3422392⟩,
  ⟨3100768,3422354⟩,
  ⟨3100725,3422316⟩,
  ⟨3100681,3422278⟩,
  ⟨3100637,3422239⟩,
  ⟨3100593,3422201⟩,
  ⟨3100549,3422163⟩,
  ⟨3100505,3422125⟩,
  ⟨3100461,3422087⟩,
  ⟨3100417,3422048⟩,
  ⟨3100374,3422010⟩,
  ⟨3100330,3421972⟩,
  ⟨3100286,3421934⟩,
  ⟨3100242,3421896⟩,
  ⟨3100198,3421857⟩
]

theorem screenA118500Block14208_14240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14208 screenA118500Boundary14240 screenA118500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14208 screenA118500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14240_14272 : List CellEndpoint := [
  ⟨3100154,3421819⟩,
  ⟨3100110,3421781⟩,
  ⟨3100067,3421743⟩,
  ⟨3100023,3421705⟩,
  ⟨3099979,3421666⟩,
  ⟨3099935,3421628⟩,
  ⟨3099891,3421590⟩,
  ⟨3099847,3421552⟩,
  ⟨3099804,3421514⟩,
  ⟨3099760,3421476⟩,
  ⟨3099716,3421437⟩,
  ⟨3099672,3421399⟩,
  ⟨3099628,3421361⟩,
  ⟨3099584,3421323⟩,
  ⟨3099541,3421285⟩,
  ⟨3099497,3421247⟩,
  ⟨3099453,3421208⟩,
  ⟨3099409,3421170⟩,
  ⟨3099365,3421132⟩,
  ⟨3099321,3421094⟩,
  ⟨3099278,3421056⟩,
  ⟨3099234,3421018⟩,
  ⟨3099190,3420980⟩,
  ⟨3099146,3420941⟩,
  ⟨3099102,3420903⟩,
  ⟨3099059,3420865⟩,
  ⟨3099015,3420827⟩,
  ⟨3098971,3420789⟩,
  ⟨3098927,3420751⟩,
  ⟨3098883,3420713⟩,
  ⟨3098840,3420675⟩,
  ⟨3098796,3420636⟩
]

theorem screenA118500Block14240_14272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14240 screenA118500Boundary14272 screenA118500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14240 screenA118500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14272_14304 : List CellEndpoint := [
  ⟨3098752,3420598⟩,
  ⟨3098708,3420560⟩,
  ⟨3098665,3420522⟩,
  ⟨3098621,3420484⟩,
  ⟨3098577,3420446⟩,
  ⟨3098533,3420408⟩,
  ⟨3098489,3420370⟩,
  ⟨3098446,3420332⟩,
  ⟨3098402,3420293⟩,
  ⟨3098358,3420255⟩,
  ⟨3098314,3420217⟩,
  ⟨3098271,3420179⟩,
  ⟨3098227,3420141⟩,
  ⟨3098183,3420103⟩,
  ⟨3098139,3420065⟩,
  ⟨3098096,3420027⟩,
  ⟨3098052,3419989⟩,
  ⟨3098008,3419951⟩,
  ⟨3097964,3419913⟩,
  ⟨3097921,3419875⟩,
  ⟨3097877,3419836⟩,
  ⟨3097833,3419798⟩,
  ⟨3097789,3419760⟩,
  ⟨3097746,3419722⟩,
  ⟨3097702,3419684⟩,
  ⟨3097658,3419646⟩,
  ⟨3097615,3419608⟩,
  ⟨3097571,3419570⟩,
  ⟨3097527,3419532⟩,
  ⟨3097483,3419494⟩,
  ⟨3097440,3419456⟩,
  ⟨3097396,3419418⟩
]

theorem screenA118500Block14272_14304 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14272 screenA118500Boundary14304 screenA118500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14272 screenA118500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14304_14336 : List CellEndpoint := [
  ⟨3097352,3419380⟩,
  ⟨3097309,3419342⟩,
  ⟨3097265,3419304⟩,
  ⟨3097221,3419266⟩,
  ⟨3097177,3419228⟩,
  ⟨3097134,3419190⟩,
  ⟨3097090,3419152⟩,
  ⟨3097046,3419114⟩,
  ⟨3097003,3419076⟩,
  ⟨3096959,3419038⟩,
  ⟨3096915,3419000⟩,
  ⟨3096872,3418961⟩,
  ⟨3096828,3418923⟩,
  ⟨3096784,3418885⟩,
  ⟨3096741,3418847⟩,
  ⟨3096697,3418809⟩,
  ⟨3096653,3418771⟩,
  ⟨3096610,3418733⟩,
  ⟨3096566,3418695⟩,
  ⟨3096522,3418657⟩,
  ⟨3096479,3418619⟩,
  ⟨3096435,3418581⟩,
  ⟨3096391,3418543⟩,
  ⟨3096348,3418505⟩,
  ⟨3096304,3418467⟩,
  ⟨3096260,3418429⟩,
  ⟨3096217,3418391⟩,
  ⟨3096173,3418354⟩,
  ⟨3096129,3418316⟩,
  ⟨3096086,3418278⟩,
  ⟨3096042,3418240⟩,
  ⟨3095998,3418202⟩
]

theorem screenA118500Block14304_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14304 screenA118500Boundary14336 screenA118500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14304 screenA118500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13824_13888 : List CellEndpoint := screenA118500Rows13824_13856++screenA118500Rows13856_13888
theorem screenA118500Block13824_13888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13824 screenA118500Boundary13888 screenA118500Rows13824_13888 :=
  screenA118500Block13824_13856.append screenA118500Block13856_13888

def screenA118500Rows13888_13952 : List CellEndpoint := screenA118500Rows13888_13920++screenA118500Rows13920_13952
theorem screenA118500Block13888_13952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13888 screenA118500Boundary13952 screenA118500Rows13888_13952 :=
  screenA118500Block13888_13920.append screenA118500Block13920_13952

def screenA118500Rows13824_13952 : List CellEndpoint := screenA118500Rows13824_13888++screenA118500Rows13888_13952
theorem screenA118500Block13824_13952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13824 screenA118500Boundary13952 screenA118500Rows13824_13952 :=
  screenA118500Block13824_13888.append screenA118500Block13888_13952

def screenA118500Rows13952_14016 : List CellEndpoint := screenA118500Rows13952_13984++screenA118500Rows13984_14016
theorem screenA118500Block13952_14016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13952 screenA118500Boundary14016 screenA118500Rows13952_14016 :=
  screenA118500Block13952_13984.append screenA118500Block13984_14016

def screenA118500Rows14016_14080 : List CellEndpoint := screenA118500Rows14016_14048++screenA118500Rows14048_14080
theorem screenA118500Block14016_14080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14016 screenA118500Boundary14080 screenA118500Rows14016_14080 :=
  screenA118500Block14016_14048.append screenA118500Block14048_14080

def screenA118500Rows13952_14080 : List CellEndpoint := screenA118500Rows13952_14016++screenA118500Rows14016_14080
theorem screenA118500Block13952_14080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13952 screenA118500Boundary14080 screenA118500Rows13952_14080 :=
  screenA118500Block13952_14016.append screenA118500Block14016_14080

def screenA118500Rows13824_14080 : List CellEndpoint := screenA118500Rows13824_13952++screenA118500Rows13952_14080
theorem screenA118500Block13824_14080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13824 screenA118500Boundary14080 screenA118500Rows13824_14080 :=
  screenA118500Block13824_13952.append screenA118500Block13952_14080

def screenA118500Rows14080_14144 : List CellEndpoint := screenA118500Rows14080_14112++screenA118500Rows14112_14144
theorem screenA118500Block14080_14144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14080 screenA118500Boundary14144 screenA118500Rows14080_14144 :=
  screenA118500Block14080_14112.append screenA118500Block14112_14144

def screenA118500Rows14144_14208 : List CellEndpoint := screenA118500Rows14144_14176++screenA118500Rows14176_14208
theorem screenA118500Block14144_14208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14144 screenA118500Boundary14208 screenA118500Rows14144_14208 :=
  screenA118500Block14144_14176.append screenA118500Block14176_14208

def screenA118500Rows14080_14208 : List CellEndpoint := screenA118500Rows14080_14144++screenA118500Rows14144_14208
theorem screenA118500Block14080_14208 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14080 screenA118500Boundary14208 screenA118500Rows14080_14208 :=
  screenA118500Block14080_14144.append screenA118500Block14144_14208

def screenA118500Rows14208_14272 : List CellEndpoint := screenA118500Rows14208_14240++screenA118500Rows14240_14272
theorem screenA118500Block14208_14272 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14208 screenA118500Boundary14272 screenA118500Rows14208_14272 :=
  screenA118500Block14208_14240.append screenA118500Block14240_14272

def screenA118500Rows14272_14336 : List CellEndpoint := screenA118500Rows14272_14304++screenA118500Rows14304_14336
theorem screenA118500Block14272_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14272 screenA118500Boundary14336 screenA118500Rows14272_14336 :=
  screenA118500Block14272_14304.append screenA118500Block14304_14336

def screenA118500Rows14208_14336 : List CellEndpoint := screenA118500Rows14208_14272++screenA118500Rows14272_14336
theorem screenA118500Block14208_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14208 screenA118500Boundary14336 screenA118500Rows14208_14336 :=
  screenA118500Block14208_14272.append screenA118500Block14272_14336

def screenA118500Rows14080_14336 : List CellEndpoint := screenA118500Rows14080_14208++screenA118500Rows14208_14336
theorem screenA118500Block14080_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14080 screenA118500Boundary14336 screenA118500Rows14080_14336 :=
  screenA118500Block14080_14208.append screenA118500Block14208_14336

def screenA118500Rows13824_14336 : List CellEndpoint := screenA118500Rows13824_14080++screenA118500Rows14080_14336
theorem screenA118500Block13824_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13824 screenA118500Boundary14336 screenA118500Rows13824_14336 :=
  screenA118500Block13824_14080.append screenA118500Block14080_14336

end V8.RealModel.ScreenGrid
