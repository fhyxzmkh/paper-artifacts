import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows14848_14880 : List CellEndpoint := [
  ⟨3073891,3399016⟩,
  ⟨3073848,3398979⟩,
  ⟨3073806,3398942⟩,
  ⟨3073763,3398905⟩,
  ⟨3073721,3398868⟩,
  ⟨3073678,3398832⟩,
  ⟨3073636,3398795⟩,
  ⟨3073593,3398758⟩,
  ⟨3073550,3398721⟩,
  ⟨3073508,3398684⟩,
  ⟨3073465,3398647⟩,
  ⟨3073423,3398611⟩,
  ⟨3073380,3398574⟩,
  ⟨3073338,3398537⟩,
  ⟨3073295,3398500⟩,
  ⟨3073253,3398463⟩,
  ⟨3073210,3398427⟩,
  ⟨3073168,3398390⟩,
  ⟨3073125,3398353⟩,
  ⟨3073083,3398316⟩,
  ⟨3073040,3398279⟩,
  ⟨3072998,3398243⟩,
  ⟨3072955,3398206⟩,
  ⟨3072913,3398169⟩,
  ⟨3072870,3398132⟩,
  ⟨3072828,3398095⟩,
  ⟨3072785,3398059⟩,
  ⟨3072743,3398022⟩,
  ⟨3072700,3397985⟩,
  ⟨3072658,3397948⟩,
  ⟨3072615,3397911⟩,
  ⟨3072573,3397875⟩
]

theorem screenA118500Block14848_14880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14848 screenA118500Boundary14880 screenA118500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14848 screenA118500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14880_14912 : List CellEndpoint := [
  ⟨3072530,3397838⟩,
  ⟨3072488,3397801⟩,
  ⟨3072445,3397764⟩,
  ⟨3072403,3397728⟩,
  ⟨3072360,3397691⟩,
  ⟨3072318,3397654⟩,
  ⟨3072275,3397617⟩,
  ⟨3072233,3397581⟩,
  ⟨3072190,3397544⟩,
  ⟨3072148,3397507⟩,
  ⟨3072105,3397470⟩,
  ⟨3072063,3397434⟩,
  ⟨3072020,3397397⟩,
  ⟨3071978,3397360⟩,
  ⟨3071935,3397323⟩,
  ⟨3071893,3397287⟩,
  ⟨3071850,3397250⟩,
  ⟨3071808,3397213⟩,
  ⟨3071765,3397176⟩,
  ⟨3071723,3397140⟩,
  ⟨3071680,3397103⟩,
  ⟨3071638,3397066⟩,
  ⟨3071596,3397029⟩,
  ⟨3071553,3396993⟩,
  ⟨3071511,3396956⟩,
  ⟨3071468,3396919⟩,
  ⟨3071426,3396883⟩,
  ⟨3071383,3396846⟩,
  ⟨3071341,3396809⟩,
  ⟨3071298,3396772⟩,
  ⟨3071256,3396736⟩,
  ⟨3071214,3396699⟩
]

theorem screenA118500Block14880_14912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14880 screenA118500Boundary14912 screenA118500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14880 screenA118500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14912_14944 : List CellEndpoint := [
  ⟨3071171,3396662⟩,
  ⟨3071129,3396626⟩,
  ⟨3071086,3396589⟩,
  ⟨3071044,3396552⟩,
  ⟨3071001,3396515⟩,
  ⟨3070959,3396479⟩,
  ⟨3070917,3396442⟩,
  ⟨3070874,3396405⟩,
  ⟨3070832,3396369⟩,
  ⟨3070789,3396332⟩,
  ⟨3070747,3396295⟩,
  ⟨3070704,3396259⟩,
  ⟨3070662,3396222⟩,
  ⟨3070620,3396185⟩,
  ⟨3070577,3396149⟩,
  ⟨3070535,3396112⟩,
  ⟨3070492,3396075⟩,
  ⟨3070450,3396039⟩,
  ⟨3070408,3396002⟩,
  ⟨3070365,3395965⟩,
  ⟨3070323,3395929⟩,
  ⟨3070280,3395892⟩,
  ⟨3070238,3395855⟩,
  ⟨3070196,3395819⟩,
  ⟨3070153,3395782⟩,
  ⟨3070111,3395745⟩,
  ⟨3070069,3395709⟩,
  ⟨3070026,3395672⟩,
  ⟨3069984,3395635⟩,
  ⟨3069941,3395599⟩,
  ⟨3069899,3395562⟩,
  ⟨3069857,3395525⟩
]

theorem screenA118500Block14912_14944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14912 screenA118500Boundary14944 screenA118500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14912 screenA118500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14944_14976 : List CellEndpoint := [
  ⟨3069814,3395489⟩,
  ⟨3069772,3395452⟩,
  ⟨3069730,3395416⟩,
  ⟨3069687,3395379⟩,
  ⟨3069645,3395342⟩,
  ⟨3069602,3395306⟩,
  ⟨3069560,3395269⟩,
  ⟨3069518,3395232⟩,
  ⟨3069475,3395196⟩,
  ⟨3069433,3395159⟩,
  ⟨3069391,3395123⟩,
  ⟨3069348,3395086⟩,
  ⟨3069306,3395049⟩,
  ⟨3069264,3395013⟩,
  ⟨3069221,3394976⟩,
  ⟨3069179,3394940⟩,
  ⟨3069137,3394903⟩,
  ⟨3069094,3394866⟩,
  ⟨3069052,3394830⟩,
  ⟨3069010,3394793⟩,
  ⟨3068967,3394757⟩,
  ⟨3068925,3394720⟩,
  ⟨3068883,3394683⟩,
  ⟨3068840,3394647⟩,
  ⟨3068798,3394610⟩,
  ⟨3068756,3394574⟩,
  ⟨3068714,3394537⟩,
  ⟨3068671,3394500⟩,
  ⟨3068629,3394464⟩,
  ⟨3068587,3394427⟩,
  ⟨3068544,3394391⟩,
  ⟨3068502,3394354⟩
]

theorem screenA118500Block14944_14976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14944 screenA118500Boundary14976 screenA118500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14944 screenA118500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14976_15008 : List CellEndpoint := [
  ⟨3068460,3394318⟩,
  ⟨3068417,3394281⟩,
  ⟨3068375,3394244⟩,
  ⟨3068333,3394208⟩,
  ⟨3068291,3394171⟩,
  ⟨3068248,3394135⟩,
  ⟨3068206,3394098⟩,
  ⟨3068164,3394062⟩,
  ⟨3068121,3394025⟩,
  ⟨3068079,3393988⟩,
  ⟨3068037,3393952⟩,
  ⟨3067995,3393915⟩,
  ⟨3067952,3393879⟩,
  ⟨3067910,3393842⟩,
  ⟨3067868,3393806⟩,
  ⟨3067826,3393769⟩,
  ⟨3067783,3393733⟩,
  ⟨3067741,3393696⟩,
  ⟨3067699,3393660⟩,
  ⟨3067656,3393623⟩,
  ⟨3067614,3393587⟩,
  ⟨3067572,3393550⟩,
  ⟨3067530,3393513⟩,
  ⟨3067487,3393477⟩,
  ⟨3067445,3393440⟩,
  ⟨3067403,3393404⟩,
  ⟨3067361,3393367⟩,
  ⟨3067318,3393331⟩,
  ⟨3067276,3393294⟩,
  ⟨3067234,3393258⟩,
  ⟨3067192,3393221⟩,
  ⟨3067149,3393185⟩
]

theorem screenA118500Block14976_15008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14976 screenA118500Boundary15008 screenA118500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14976 screenA118500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15008_15040 : List CellEndpoint := [
  ⟨3067107,3393148⟩,
  ⟨3067065,3393112⟩,
  ⟨3067023,3393075⟩,
  ⟨3066981,3393039⟩,
  ⟨3066938,3393002⟩,
  ⟨3066896,3392966⟩,
  ⟨3066854,3392929⟩,
  ⟨3066812,3392893⟩,
  ⟨3066769,3392856⟩,
  ⟨3066727,3392820⟩,
  ⟨3066685,3392783⟩,
  ⟨3066643,3392747⟩,
  ⟨3066601,3392710⟩,
  ⟨3066558,3392674⟩,
  ⟨3066516,3392638⟩,
  ⟨3066474,3392601⟩,
  ⟨3066432,3392565⟩,
  ⟨3066389,3392528⟩,
  ⟨3066347,3392492⟩,
  ⟨3066305,3392455⟩,
  ⟨3066263,3392419⟩,
  ⟨3066221,3392382⟩,
  ⟨3066178,3392346⟩,
  ⟨3066136,3392309⟩,
  ⟨3066094,3392273⟩,
  ⟨3066052,3392236⟩,
  ⟨3066010,3392200⟩,
  ⟨3065968,3392164⟩,
  ⟨3065925,3392127⟩,
  ⟨3065883,3392091⟩,
  ⟨3065841,3392054⟩,
  ⟨3065799,3392018⟩
]

theorem screenA118500Block15008_15040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15008 screenA118500Boundary15040 screenA118500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15008 screenA118500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15040_15072 : List CellEndpoint := [
  ⟨3065757,3391981⟩,
  ⟨3065714,3391945⟩,
  ⟨3065672,3391908⟩,
  ⟨3065630,3391872⟩,
  ⟨3065588,3391836⟩,
  ⟨3065546,3391799⟩,
  ⟨3065504,3391763⟩,
  ⟨3065461,3391726⟩,
  ⟨3065419,3391690⟩,
  ⟨3065377,3391654⟩,
  ⟨3065335,3391617⟩,
  ⟨3065293,3391581⟩,
  ⟨3065251,3391544⟩,
  ⟨3065208,3391508⟩,
  ⟨3065166,3391471⟩,
  ⟨3065124,3391435⟩,
  ⟨3065082,3391399⟩,
  ⟨3065040,3391362⟩,
  ⟨3064998,3391326⟩,
  ⟨3064956,3391289⟩,
  ⟨3064913,3391253⟩,
  ⟨3064871,3391217⟩,
  ⟨3064829,3391180⟩,
  ⟨3064787,3391144⟩,
  ⟨3064745,3391107⟩,
  ⟨3064703,3391071⟩,
  ⟨3064661,3391035⟩,
  ⟨3064619,3390998⟩,
  ⟨3064576,3390962⟩,
  ⟨3064534,3390926⟩,
  ⟨3064492,3390889⟩,
  ⟨3064450,3390853⟩
]

theorem screenA118500Block15040_15072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15040 screenA118500Boundary15072 screenA118500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15040 screenA118500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15072_15104 : List CellEndpoint := [
  ⟨3064408,3390816⟩,
  ⟨3064366,3390780⟩,
  ⟨3064324,3390744⟩,
  ⟨3064282,3390707⟩,
  ⟨3064240,3390671⟩,
  ⟨3064197,3390635⟩,
  ⟨3064155,3390598⟩,
  ⟨3064113,3390562⟩,
  ⟨3064071,3390526⟩,
  ⟨3064029,3390489⟩,
  ⟨3063987,3390453⟩,
  ⟨3063945,3390417⟩,
  ⟨3063903,3390380⟩,
  ⟨3063861,3390344⟩,
  ⟨3063819,3390307⟩,
  ⟨3063777,3390271⟩,
  ⟨3063735,3390235⟩,
  ⟨3063692,3390198⟩,
  ⟨3063650,3390162⟩,
  ⟨3063608,3390126⟩,
  ⟨3063566,3390089⟩,
  ⟨3063524,3390053⟩,
  ⟨3063482,3390017⟩,
  ⟨3063440,3389981⟩,
  ⟨3063398,3389944⟩,
  ⟨3063356,3389908⟩,
  ⟨3063314,3389872⟩,
  ⟨3063272,3389835⟩,
  ⟨3063230,3389799⟩,
  ⟨3063188,3389763⟩,
  ⟨3063146,3389726⟩,
  ⟨3063104,3389690⟩
]

theorem screenA118500Block15072_15104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15072 screenA118500Boundary15104 screenA118500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15072 screenA118500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15104_15136 : List CellEndpoint := [
  ⟨3063062,3389654⟩,
  ⟨3063019,3389617⟩,
  ⟨3062977,3389581⟩,
  ⟨3062935,3389545⟩,
  ⟨3062893,3389508⟩,
  ⟨3062851,3389472⟩,
  ⟨3062809,3389436⟩,
  ⟨3062767,3389400⟩,
  ⟨3062725,3389363⟩,
  ⟨3062683,3389327⟩,
  ⟨3062641,3389291⟩,
  ⟨3062599,3389254⟩,
  ⟨3062557,3389218⟩,
  ⟨3062515,3389182⟩,
  ⟨3062473,3389146⟩,
  ⟨3062431,3389109⟩,
  ⟨3062389,3389073⟩,
  ⟨3062347,3389037⟩,
  ⟨3062305,3389001⟩,
  ⟨3062263,3388964⟩,
  ⟨3062221,3388928⟩,
  ⟨3062179,3388892⟩,
  ⟨3062137,3388856⟩,
  ⟨3062095,3388819⟩,
  ⟨3062053,3388783⟩,
  ⟨3062011,3388747⟩,
  ⟨3061969,3388711⟩,
  ⟨3061927,3388674⟩,
  ⟨3061885,3388638⟩,
  ⟨3061843,3388602⟩,
  ⟨3061801,3388566⟩,
  ⟨3061759,3388529⟩
]

theorem screenA118500Block15104_15136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15104 screenA118500Boundary15136 screenA118500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15104 screenA118500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15136_15168 : List CellEndpoint := [
  ⟨3061717,3388493⟩,
  ⟨3061675,3388457⟩,
  ⟨3061633,3388421⟩,
  ⟨3061591,3388384⟩,
  ⟨3061549,3388348⟩,
  ⟨3061507,3388312⟩,
  ⟨3061465,3388276⟩,
  ⟨3061423,3388239⟩,
  ⟨3061381,3388203⟩,
  ⟨3061339,3388167⟩,
  ⟨3061297,3388131⟩,
  ⟨3061255,3388095⟩,
  ⟨3061213,3388058⟩,
  ⟨3061171,3388022⟩,
  ⟨3061129,3387986⟩,
  ⟨3061088,3387950⟩,
  ⟨3061046,3387914⟩,
  ⟨3061004,3387877⟩,
  ⟨3060962,3387841⟩,
  ⟨3060920,3387805⟩,
  ⟨3060878,3387769⟩,
  ⟨3060836,3387733⟩,
  ⟨3060794,3387696⟩,
  ⟨3060752,3387660⟩,
  ⟨3060710,3387624⟩,
  ⟨3060668,3387588⟩,
  ⟨3060626,3387552⟩,
  ⟨3060584,3387515⟩,
  ⟨3060542,3387479⟩,
  ⟨3060500,3387443⟩,
  ⟨3060458,3387407⟩,
  ⟨3060416,3387371⟩
]

theorem screenA118500Block15136_15168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15136 screenA118500Boundary15168 screenA118500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15136 screenA118500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15168_15200 : List CellEndpoint := [
  ⟨3060375,3387335⟩,
  ⟨3060333,3387298⟩,
  ⟨3060291,3387262⟩,
  ⟨3060249,3387226⟩,
  ⟨3060207,3387190⟩,
  ⟨3060165,3387154⟩,
  ⟨3060123,3387118⟩,
  ⟨3060081,3387081⟩,
  ⟨3060039,3387045⟩,
  ⟨3059997,3387009⟩,
  ⟨3059955,3386973⟩,
  ⟨3059914,3386937⟩,
  ⟨3059872,3386901⟩,
  ⟨3059830,3386864⟩,
  ⟨3059788,3386828⟩,
  ⟨3059746,3386792⟩,
  ⟨3059704,3386756⟩,
  ⟨3059662,3386720⟩,
  ⟨3059620,3386684⟩,
  ⟨3059578,3386648⟩,
  ⟨3059537,3386611⟩,
  ⟨3059495,3386575⟩,
  ⟨3059453,3386539⟩,
  ⟨3059411,3386503⟩,
  ⟨3059369,3386467⟩,
  ⟨3059327,3386431⟩,
  ⟨3059285,3386395⟩,
  ⟨3059244,3386359⟩,
  ⟨3059202,3386322⟩,
  ⟨3059160,3386286⟩,
  ⟨3059118,3386250⟩,
  ⟨3059076,3386214⟩
]

theorem screenA118500Block15168_15200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15168 screenA118500Boundary15200 screenA118500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15168 screenA118500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15200_15232 : List CellEndpoint := [
  ⟨3059034,3386178⟩,
  ⟨3058992,3386142⟩,
  ⟨3058951,3386106⟩,
  ⟨3058909,3386070⟩,
  ⟨3058867,3386034⟩,
  ⟨3058825,3385998⟩,
  ⟨3058783,3385961⟩,
  ⟨3058741,3385925⟩,
  ⟨3058699,3385889⟩,
  ⟨3058658,3385853⟩,
  ⟨3058616,3385817⟩,
  ⟨3058574,3385781⟩,
  ⟨3058532,3385745⟩,
  ⟨3058490,3385709⟩,
  ⟨3058448,3385673⟩,
  ⟨3058407,3385637⟩,
  ⟨3058365,3385601⟩,
  ⟨3058323,3385565⟩,
  ⟨3058281,3385528⟩,
  ⟨3058239,3385492⟩,
  ⟨3058197,3385456⟩,
  ⟨3058156,3385420⟩,
  ⟨3058114,3385384⟩,
  ⟨3058072,3385348⟩,
  ⟨3058030,3385312⟩,
  ⟨3057988,3385276⟩,
  ⟨3057947,3385240⟩,
  ⟨3057905,3385204⟩,
  ⟨3057863,3385168⟩,
  ⟨3057821,3385132⟩,
  ⟨3057779,3385096⟩,
  ⟨3057737,3385060⟩
]

theorem screenA118500Block15200_15232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15200 screenA118500Boundary15232 screenA118500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15200 screenA118500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15232_15264 : List CellEndpoint := [
  ⟨3057696,3385024⟩,
  ⟨3057654,3384988⟩,
  ⟨3057612,3384952⟩,
  ⟨3057570,3384916⟩,
  ⟨3057529,3384880⟩,
  ⟨3057487,3384844⟩,
  ⟨3057445,3384807⟩,
  ⟨3057403,3384771⟩,
  ⟨3057361,3384735⟩,
  ⟨3057320,3384699⟩,
  ⟨3057278,3384663⟩,
  ⟨3057236,3384627⟩,
  ⟨3057194,3384591⟩,
  ⟨3057152,3384555⟩,
  ⟨3057111,3384519⟩,
  ⟨3057069,3384483⟩,
  ⟨3057027,3384447⟩,
  ⟨3056985,3384411⟩,
  ⟨3056944,3384375⟩,
  ⟨3056902,3384339⟩,
  ⟨3056860,3384303⟩,
  ⟨3056818,3384267⟩,
  ⟨3056777,3384231⟩,
  ⟨3056735,3384195⟩,
  ⟨3056693,3384159⟩,
  ⟨3056651,3384123⟩,
  ⟨3056610,3384087⟩,
  ⟨3056568,3384051⟩,
  ⟨3056526,3384015⟩,
  ⟨3056484,3383979⟩,
  ⟨3056443,3383943⟩,
  ⟨3056401,3383907⟩
]

theorem screenA118500Block15232_15264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15232 screenA118500Boundary15264 screenA118500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15232 screenA118500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15264_15296 : List CellEndpoint := [
  ⟨3056359,3383871⟩,
  ⟨3056317,3383835⟩,
  ⟨3056276,3383799⟩,
  ⟨3056234,3383763⟩,
  ⟨3056192,3383728⟩,
  ⟨3056150,3383692⟩,
  ⟨3056109,3383656⟩,
  ⟨3056067,3383620⟩,
  ⟨3056025,3383584⟩,
  ⟨3055984,3383548⟩,
  ⟨3055942,3383512⟩,
  ⟨3055900,3383476⟩,
  ⟨3055858,3383440⟩,
  ⟨3055817,3383404⟩,
  ⟨3055775,3383368⟩,
  ⟨3055733,3383332⟩,
  ⟨3055692,3383296⟩,
  ⟨3055650,3383260⟩,
  ⟨3055608,3383224⟩,
  ⟨3055567,3383188⟩,
  ⟨3055525,3383152⟩,
  ⟨3055483,3383116⟩,
  ⟨3055441,3383080⟩,
  ⟨3055400,3383044⟩,
  ⟨3055358,3383009⟩,
  ⟨3055316,3382973⟩,
  ⟨3055275,3382937⟩,
  ⟨3055233,3382901⟩,
  ⟨3055191,3382865⟩,
  ⟨3055150,3382829⟩,
  ⟨3055108,3382793⟩,
  ⟨3055066,3382757⟩
]

theorem screenA118500Block15264_15296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15264 screenA118500Boundary15296 screenA118500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15264 screenA118500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15296_15328 : List CellEndpoint := [
  ⟨3055025,3382721⟩,
  ⟨3054983,3382685⟩,
  ⟨3054941,3382649⟩,
  ⟨3054900,3382613⟩,
  ⟨3054858,3382578⟩,
  ⟨3054816,3382542⟩,
  ⟨3054775,3382506⟩,
  ⟨3054733,3382470⟩,
  ⟨3054691,3382434⟩,
  ⟨3054650,3382398⟩,
  ⟨3054608,3382362⟩,
  ⟨3054566,3382326⟩,
  ⟨3054525,3382290⟩,
  ⟨3054483,3382255⟩,
  ⟨3054441,3382219⟩,
  ⟨3054400,3382183⟩,
  ⟨3054358,3382147⟩,
  ⟨3054316,3382111⟩,
  ⟨3054275,3382075⟩,
  ⟨3054233,3382039⟩,
  ⟨3054192,3382003⟩,
  ⟨3054150,3381967⟩,
  ⟨3054108,3381932⟩,
  ⟨3054067,3381896⟩,
  ⟨3054025,3381860⟩,
  ⟨3053983,3381824⟩,
  ⟨3053942,3381788⟩,
  ⟨3053900,3381752⟩,
  ⟨3053859,3381716⟩,
  ⟨3053817,3381681⟩,
  ⟨3053775,3381645⟩,
  ⟨3053734,3381609⟩
]

theorem screenA118500Block15296_15328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15296 screenA118500Boundary15328 screenA118500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15296 screenA118500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15328_15360 : List CellEndpoint := [
  ⟨3053692,3381573⟩,
  ⟨3053650,3381537⟩,
  ⟨3053609,3381501⟩,
  ⟨3053567,3381466⟩,
  ⟨3053526,3381430⟩,
  ⟨3053484,3381394⟩,
  ⟨3053442,3381358⟩,
  ⟨3053401,3381322⟩,
  ⟨3053359,3381286⟩,
  ⟨3053318,3381251⟩,
  ⟨3053276,3381215⟩,
  ⟨3053234,3381179⟩,
  ⟨3053193,3381143⟩,
  ⟨3053151,3381107⟩,
  ⟨3053110,3381071⟩,
  ⟨3053068,3381036⟩,
  ⟨3053027,3381000⟩,
  ⟨3052985,3380964⟩,
  ⟨3052943,3380928⟩,
  ⟨3052902,3380892⟩,
  ⟨3052860,3380857⟩,
  ⟨3052819,3380821⟩,
  ⟨3052777,3380785⟩,
  ⟨3052736,3380749⟩,
  ⟨3052694,3380713⟩,
  ⟨3052652,3380677⟩,
  ⟨3052611,3380642⟩,
  ⟨3052569,3380606⟩,
  ⟨3052528,3380570⟩,
  ⟨3052486,3380534⟩,
  ⟨3052445,3380499⟩,
  ⟨3052403,3380463⟩
]

theorem screenA118500Block15328_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15328 screenA118500Boundary15360 screenA118500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15328 screenA118500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14848_14912 : List CellEndpoint := screenA118500Rows14848_14880++screenA118500Rows14880_14912
theorem screenA118500Block14848_14912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14848 screenA118500Boundary14912 screenA118500Rows14848_14912 :=
  screenA118500Block14848_14880.append screenA118500Block14880_14912

def screenA118500Rows14912_14976 : List CellEndpoint := screenA118500Rows14912_14944++screenA118500Rows14944_14976
theorem screenA118500Block14912_14976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14912 screenA118500Boundary14976 screenA118500Rows14912_14976 :=
  screenA118500Block14912_14944.append screenA118500Block14944_14976

def screenA118500Rows14848_14976 : List CellEndpoint := screenA118500Rows14848_14912++screenA118500Rows14912_14976
theorem screenA118500Block14848_14976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14848 screenA118500Boundary14976 screenA118500Rows14848_14976 :=
  screenA118500Block14848_14912.append screenA118500Block14912_14976

def screenA118500Rows14976_15040 : List CellEndpoint := screenA118500Rows14976_15008++screenA118500Rows15008_15040
theorem screenA118500Block14976_15040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14976 screenA118500Boundary15040 screenA118500Rows14976_15040 :=
  screenA118500Block14976_15008.append screenA118500Block15008_15040

def screenA118500Rows15040_15104 : List CellEndpoint := screenA118500Rows15040_15072++screenA118500Rows15072_15104
theorem screenA118500Block15040_15104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15040 screenA118500Boundary15104 screenA118500Rows15040_15104 :=
  screenA118500Block15040_15072.append screenA118500Block15072_15104

def screenA118500Rows14976_15104 : List CellEndpoint := screenA118500Rows14976_15040++screenA118500Rows15040_15104
theorem screenA118500Block14976_15104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14976 screenA118500Boundary15104 screenA118500Rows14976_15104 :=
  screenA118500Block14976_15040.append screenA118500Block15040_15104

def screenA118500Rows14848_15104 : List CellEndpoint := screenA118500Rows14848_14976++screenA118500Rows14976_15104
theorem screenA118500Block14848_15104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14848 screenA118500Boundary15104 screenA118500Rows14848_15104 :=
  screenA118500Block14848_14976.append screenA118500Block14976_15104

def screenA118500Rows15104_15168 : List CellEndpoint := screenA118500Rows15104_15136++screenA118500Rows15136_15168
theorem screenA118500Block15104_15168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15104 screenA118500Boundary15168 screenA118500Rows15104_15168 :=
  screenA118500Block15104_15136.append screenA118500Block15136_15168

def screenA118500Rows15168_15232 : List CellEndpoint := screenA118500Rows15168_15200++screenA118500Rows15200_15232
theorem screenA118500Block15168_15232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15168 screenA118500Boundary15232 screenA118500Rows15168_15232 :=
  screenA118500Block15168_15200.append screenA118500Block15200_15232

def screenA118500Rows15104_15232 : List CellEndpoint := screenA118500Rows15104_15168++screenA118500Rows15168_15232
theorem screenA118500Block15104_15232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15104 screenA118500Boundary15232 screenA118500Rows15104_15232 :=
  screenA118500Block15104_15168.append screenA118500Block15168_15232

def screenA118500Rows15232_15296 : List CellEndpoint := screenA118500Rows15232_15264++screenA118500Rows15264_15296
theorem screenA118500Block15232_15296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15232 screenA118500Boundary15296 screenA118500Rows15232_15296 :=
  screenA118500Block15232_15264.append screenA118500Block15264_15296

def screenA118500Rows15296_15360 : List CellEndpoint := screenA118500Rows15296_15328++screenA118500Rows15328_15360
theorem screenA118500Block15296_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15296 screenA118500Boundary15360 screenA118500Rows15296_15360 :=
  screenA118500Block15296_15328.append screenA118500Block15328_15360

def screenA118500Rows15232_15360 : List CellEndpoint := screenA118500Rows15232_15296++screenA118500Rows15296_15360
theorem screenA118500Block15232_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15232 screenA118500Boundary15360 screenA118500Rows15232_15360 :=
  screenA118500Block15232_15296.append screenA118500Block15296_15360

def screenA118500Rows15104_15360 : List CellEndpoint := screenA118500Rows15104_15232++screenA118500Rows15232_15360
theorem screenA118500Block15104_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15104 screenA118500Boundary15360 screenA118500Rows15104_15360 :=
  screenA118500Block15104_15232.append screenA118500Block15232_15360

def screenA118500Rows14848_15360 : List CellEndpoint := screenA118500Rows14848_15104++screenA118500Rows15104_15360
theorem screenA118500Block14848_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14848 screenA118500Boundary15360 screenA118500Rows14848_15360 :=
  screenA118500Block14848_15104.append screenA118500Block15104_15360

end V8.RealModel.ScreenGrid
