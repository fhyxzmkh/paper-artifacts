import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows14848_14880 : List CellEndpoint := [
  ⟨3235856,3547452⟩,
  ⟨3235815,3547417⟩,
  ⟨3235775,3547381⟩,
  ⟨3235734,3547346⟩,
  ⟨3235693,3547310⟩,
  ⟨3235653,3547275⟩,
  ⟨3235612,3547239⟩,
  ⟨3235572,3547204⟩,
  ⟨3235531,3547168⟩,
  ⟨3235490,3547133⟩,
  ⟨3235450,3547098⟩,
  ⟨3235409,3547062⟩,
  ⟨3235369,3547027⟩,
  ⟨3235328,3546991⟩,
  ⟨3235288,3546956⟩,
  ⟨3235247,3546920⟩,
  ⟨3235206,3546885⟩,
  ⟨3235166,3546849⟩,
  ⟨3235125,3546814⟩,
  ⟨3235085,3546778⟩,
  ⟨3235044,3546743⟩,
  ⟨3235004,3546708⟩,
  ⟨3234963,3546672⟩,
  ⟨3234922,3546637⟩,
  ⟨3234882,3546601⟩,
  ⟨3234841,3546566⟩,
  ⟨3234801,3546530⟩,
  ⟨3234760,3546495⟩,
  ⟨3234720,3546460⟩,
  ⟨3234679,3546424⟩,
  ⟨3234639,3546389⟩,
  ⟨3234598,3546353⟩
]

theorem screenA198400Block14848_14880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14848 screenA198400Boundary14880 screenA198400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14848 screenA198400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14880_14912 : List CellEndpoint := [
  ⟨3234557,3546318⟩,
  ⟨3234517,3546282⟩,
  ⟨3234476,3546247⟩,
  ⟨3234436,3546212⟩,
  ⟨3234395,3546176⟩,
  ⟨3234355,3546141⟩,
  ⟨3234314,3546105⟩,
  ⟨3234274,3546070⟩,
  ⟨3234233,3546035⟩,
  ⟨3234193,3545999⟩,
  ⟨3234152,3545964⟩,
  ⟨3234112,3545928⟩,
  ⟨3234071,3545893⟩,
  ⟨3234031,3545858⟩,
  ⟨3233990,3545822⟩,
  ⟨3233950,3545787⟩,
  ⟨3233909,3545751⟩,
  ⟨3233869,3545716⟩,
  ⟨3233828,3545681⟩,
  ⟨3233788,3545645⟩,
  ⟨3233747,3545610⟩,
  ⟨3233707,3545575⟩,
  ⟨3233666,3545539⟩,
  ⟨3233626,3545504⟩,
  ⟨3233585,3545468⟩,
  ⟨3233545,3545433⟩,
  ⟨3233504,3545398⟩,
  ⟨3233464,3545362⟩,
  ⟨3233423,3545327⟩,
  ⟨3233383,3545292⟩,
  ⟨3233342,3545256⟩,
  ⟨3233302,3545221⟩
]

theorem screenA198400Block14880_14912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14880 screenA198400Boundary14912 screenA198400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14880 screenA198400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14912_14944 : List CellEndpoint := [
  ⟨3233261,3545186⟩,
  ⟨3233221,3545150⟩,
  ⟨3233180,3545115⟩,
  ⟨3233140,3545080⟩,
  ⟨3233099,3545044⟩,
  ⟨3233059,3545009⟩,
  ⟨3233018,3544974⟩,
  ⟨3232978,3544938⟩,
  ⟨3232937,3544903⟩,
  ⟨3232897,3544868⟩,
  ⟨3232857,3544832⟩,
  ⟨3232816,3544797⟩,
  ⟨3232776,3544762⟩,
  ⟨3232735,3544726⟩,
  ⟨3232695,3544691⟩,
  ⟨3232654,3544656⟩,
  ⟨3232614,3544620⟩,
  ⟨3232573,3544585⟩,
  ⟨3232533,3544550⟩,
  ⟨3232493,3544514⟩,
  ⟨3232452,3544479⟩,
  ⟨3232412,3544444⟩,
  ⟨3232371,3544408⟩,
  ⟨3232331,3544373⟩,
  ⟨3232290,3544338⟩,
  ⟨3232250,3544303⟩,
  ⟨3232210,3544267⟩,
  ⟨3232169,3544232⟩,
  ⟨3232129,3544197⟩,
  ⟨3232088,3544161⟩,
  ⟨3232048,3544126⟩,
  ⟨3232007,3544091⟩
]

theorem screenA198400Block14912_14944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14912 screenA198400Boundary14944 screenA198400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14912 screenA198400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14944_14976 : List CellEndpoint := [
  ⟨3231967,3544055⟩,
  ⟨3231927,3544020⟩,
  ⟨3231886,3543985⟩,
  ⟨3231846,3543950⟩,
  ⟨3231805,3543914⟩,
  ⟨3231765,3543879⟩,
  ⟨3231725,3543844⟩,
  ⟨3231684,3543809⟩,
  ⟨3231644,3543773⟩,
  ⟨3231603,3543738⟩,
  ⟨3231563,3543703⟩,
  ⟨3231523,3543667⟩,
  ⟨3231482,3543632⟩,
  ⟨3231442,3543597⟩,
  ⟨3231401,3543562⟩,
  ⟨3231361,3543526⟩,
  ⟨3231321,3543491⟩,
  ⟨3231280,3543456⟩,
  ⟨3231240,3543421⟩,
  ⟨3231200,3543385⟩,
  ⟨3231159,3543350⟩,
  ⟨3231119,3543315⟩,
  ⟨3231078,3543280⟩,
  ⟨3231038,3543244⟩,
  ⟨3230998,3543209⟩,
  ⟨3230957,3543174⟩,
  ⟨3230917,3543139⟩,
  ⟨3230877,3543104⟩,
  ⟨3230836,3543068⟩,
  ⟨3230796,3543033⟩,
  ⟨3230756,3542998⟩,
  ⟨3230715,3542963⟩
]

theorem screenA198400Block14944_14976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14944 screenA198400Boundary14976 screenA198400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14944 screenA198400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14976_15008 : List CellEndpoint := [
  ⟨3230675,3542927⟩,
  ⟨3230635,3542892⟩,
  ⟨3230594,3542857⟩,
  ⟨3230554,3542822⟩,
  ⟨3230513,3542787⟩,
  ⟨3230473,3542751⟩,
  ⟨3230433,3542716⟩,
  ⟨3230392,3542681⟩,
  ⟨3230352,3542646⟩,
  ⟨3230312,3542611⟩,
  ⟨3230271,3542575⟩,
  ⟨3230231,3542540⟩,
  ⟨3230191,3542505⟩,
  ⟨3230150,3542470⟩,
  ⟨3230110,3542435⟩,
  ⟨3230070,3542399⟩,
  ⟨3230030,3542364⟩,
  ⟨3229989,3542329⟩,
  ⟨3229949,3542294⟩,
  ⟨3229909,3542259⟩,
  ⟨3229868,3542223⟩,
  ⟨3229828,3542188⟩,
  ⟨3229788,3542153⟩,
  ⟨3229747,3542118⟩,
  ⟨3229707,3542083⟩,
  ⟨3229667,3542048⟩,
  ⟨3229626,3542012⟩,
  ⟨3229586,3541977⟩,
  ⟨3229546,3541942⟩,
  ⟨3229506,3541907⟩,
  ⟨3229465,3541872⟩,
  ⟨3229425,3541837⟩
]

theorem screenA198400Block14976_15008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14976 screenA198400Boundary15008 screenA198400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14976 screenA198400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15008_15040 : List CellEndpoint := [
  ⟨3229385,3541801⟩,
  ⟨3229344,3541766⟩,
  ⟨3229304,3541731⟩,
  ⟨3229264,3541696⟩,
  ⟨3229224,3541661⟩,
  ⟨3229183,3541626⟩,
  ⟨3229143,3541591⟩,
  ⟨3229103,3541555⟩,
  ⟨3229062,3541520⟩,
  ⟨3229022,3541485⟩,
  ⟨3228982,3541450⟩,
  ⟨3228942,3541415⟩,
  ⟨3228901,3541380⟩,
  ⟨3228861,3541345⟩,
  ⟨3228821,3541309⟩,
  ⟨3228781,3541274⟩,
  ⟨3228740,3541239⟩,
  ⟨3228700,3541204⟩,
  ⟨3228660,3541169⟩,
  ⟨3228620,3541134⟩,
  ⟨3228579,3541099⟩,
  ⟨3228539,3541064⟩,
  ⟨3228499,3541029⟩,
  ⟨3228459,3540993⟩,
  ⟨3228418,3540958⟩,
  ⟨3228378,3540923⟩,
  ⟨3228338,3540888⟩,
  ⟨3228298,3540853⟩,
  ⟨3228257,3540818⟩,
  ⟨3228217,3540783⟩,
  ⟨3228177,3540748⟩,
  ⟨3228137,3540713⟩
]

theorem screenA198400Block15008_15040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15008 screenA198400Boundary15040 screenA198400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15008 screenA198400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15040_15072 : List CellEndpoint := [
  ⟨3228097,3540678⟩,
  ⟨3228056,3540642⟩,
  ⟨3228016,3540607⟩,
  ⟨3227976,3540572⟩,
  ⟨3227936,3540537⟩,
  ⟨3227895,3540502⟩,
  ⟨3227855,3540467⟩,
  ⟨3227815,3540432⟩,
  ⟨3227775,3540397⟩,
  ⟨3227735,3540362⟩,
  ⟨3227694,3540327⟩,
  ⟨3227654,3540292⟩,
  ⟨3227614,3540257⟩,
  ⟨3227574,3540222⟩,
  ⟨3227534,3540187⟩,
  ⟨3227493,3540151⟩,
  ⟨3227453,3540116⟩,
  ⟨3227413,3540081⟩,
  ⟨3227373,3540046⟩,
  ⟨3227333,3540011⟩,
  ⟨3227292,3539976⟩,
  ⟨3227252,3539941⟩,
  ⟨3227212,3539906⟩,
  ⟨3227172,3539871⟩,
  ⟨3227132,3539836⟩,
  ⟨3227092,3539801⟩,
  ⟨3227051,3539766⟩,
  ⟨3227011,3539731⟩,
  ⟨3226971,3539696⟩,
  ⟨3226931,3539661⟩,
  ⟨3226891,3539626⟩,
  ⟨3226850,3539591⟩
]

theorem screenA198400Block15040_15072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15040 screenA198400Boundary15072 screenA198400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15040 screenA198400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15072_15104 : List CellEndpoint := [
  ⟨3226810,3539556⟩,
  ⟨3226770,3539521⟩,
  ⟨3226730,3539486⟩,
  ⟨3226690,3539451⟩,
  ⟨3226650,3539416⟩,
  ⟨3226610,3539381⟩,
  ⟨3226569,3539346⟩,
  ⟨3226529,3539311⟩,
  ⟨3226489,3539276⟩,
  ⟨3226449,3539241⟩,
  ⟨3226409,3539206⟩,
  ⟨3226369,3539171⟩,
  ⟨3226329,3539136⟩,
  ⟨3226288,3539101⟩,
  ⟨3226248,3539066⟩,
  ⟨3226208,3539031⟩,
  ⟨3226168,3538996⟩,
  ⟨3226128,3538961⟩,
  ⟨3226088,3538926⟩,
  ⟨3226048,3538891⟩,
  ⟨3226007,3538856⟩,
  ⟨3225967,3538821⟩,
  ⟨3225927,3538786⟩,
  ⟨3225887,3538751⟩,
  ⟨3225847,3538716⟩,
  ⟨3225807,3538681⟩,
  ⟨3225767,3538646⟩,
  ⟨3225727,3538611⟩,
  ⟨3225687,3538576⟩,
  ⟨3225646,3538541⟩,
  ⟨3225606,3538506⟩,
  ⟨3225566,3538471⟩
]

theorem screenA198400Block15072_15104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15072 screenA198400Boundary15104 screenA198400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15072 screenA198400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15104_15136 : List CellEndpoint := [
  ⟨3225526,3538436⟩,
  ⟨3225486,3538401⟩,
  ⟨3225446,3538366⟩,
  ⟨3225406,3538331⟩,
  ⟨3225366,3538296⟩,
  ⟨3225326,3538261⟩,
  ⟨3225286,3538226⟩,
  ⟨3225246,3538191⟩,
  ⟨3225205,3538156⟩,
  ⟨3225165,3538121⟩,
  ⟨3225125,3538087⟩,
  ⟨3225085,3538052⟩,
  ⟨3225045,3538017⟩,
  ⟨3225005,3537982⟩,
  ⟨3224965,3537947⟩,
  ⟨3224925,3537912⟩,
  ⟨3224885,3537877⟩,
  ⟨3224845,3537842⟩,
  ⟨3224805,3537807⟩,
  ⟨3224765,3537772⟩,
  ⟨3224725,3537737⟩,
  ⟨3224685,3537702⟩,
  ⟨3224644,3537667⟩,
  ⟨3224604,3537632⟩,
  ⟨3224564,3537598⟩,
  ⟨3224524,3537563⟩,
  ⟨3224484,3537528⟩,
  ⟨3224444,3537493⟩,
  ⟨3224404,3537458⟩,
  ⟨3224364,3537423⟩,
  ⟨3224324,3537388⟩,
  ⟨3224284,3537353⟩
]

theorem screenA198400Block15104_15136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15104 screenA198400Boundary15136 screenA198400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15104 screenA198400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15136_15168 : List CellEndpoint := [
  ⟨3224244,3537318⟩,
  ⟨3224204,3537283⟩,
  ⟨3224164,3537249⟩,
  ⟨3224124,3537214⟩,
  ⟨3224084,3537179⟩,
  ⟨3224044,3537144⟩,
  ⟨3224004,3537109⟩,
  ⟨3223964,3537074⟩,
  ⟨3223924,3537039⟩,
  ⟨3223884,3537004⟩,
  ⟨3223844,3536969⟩,
  ⟨3223804,3536935⟩,
  ⟨3223764,3536900⟩,
  ⟨3223724,3536865⟩,
  ⟨3223684,3536830⟩,
  ⟨3223644,3536795⟩,
  ⟨3223604,3536760⟩,
  ⟨3223564,3536725⟩,
  ⟨3223524,3536691⟩,
  ⟨3223484,3536656⟩,
  ⟨3223444,3536621⟩,
  ⟨3223404,3536586⟩,
  ⟨3223364,3536551⟩,
  ⟨3223324,3536516⟩,
  ⟨3223284,3536481⟩,
  ⟨3223244,3536447⟩,
  ⟨3223204,3536412⟩,
  ⟨3223164,3536377⟩,
  ⟨3223124,3536342⟩,
  ⟨3223084,3536307⟩,
  ⟨3223044,3536272⟩,
  ⟨3223004,3536238⟩
]

theorem screenA198400Block15136_15168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15136 screenA198400Boundary15168 screenA198400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15136 screenA198400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15168_15200 : List CellEndpoint := [
  ⟨3222964,3536203⟩,
  ⟨3222924,3536168⟩,
  ⟨3222884,3536133⟩,
  ⟨3222844,3536098⟩,
  ⟨3222804,3536063⟩,
  ⟨3222764,3536029⟩,
  ⟨3222724,3535994⟩,
  ⟨3222684,3535959⟩,
  ⟨3222644,3535924⟩,
  ⟨3222604,3535889⟩,
  ⟨3222564,3535854⟩,
  ⟨3222524,3535820⟩,
  ⟨3222484,3535785⟩,
  ⟨3222445,3535750⟩,
  ⟨3222405,3535715⟩,
  ⟨3222365,3535680⟩,
  ⟨3222325,3535646⟩,
  ⟨3222285,3535611⟩,
  ⟨3222245,3535576⟩,
  ⟨3222205,3535541⟩,
  ⟨3222165,3535506⟩,
  ⟨3222125,3535472⟩,
  ⟨3222085,3535437⟩,
  ⟨3222045,3535402⟩,
  ⟨3222005,3535367⟩,
  ⟨3221965,3535333⟩,
  ⟨3221925,3535298⟩,
  ⟨3221885,3535263⟩,
  ⟨3221845,3535228⟩,
  ⟨3221806,3535193⟩,
  ⟨3221766,3535159⟩,
  ⟨3221726,3535124⟩
]

theorem screenA198400Block15168_15200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15168 screenA198400Boundary15200 screenA198400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15168 screenA198400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15200_15232 : List CellEndpoint := [
  ⟨3221686,3535089⟩,
  ⟨3221646,3535054⟩,
  ⟨3221606,3535020⟩,
  ⟨3221566,3534985⟩,
  ⟨3221526,3534950⟩,
  ⟨3221486,3534915⟩,
  ⟨3221446,3534881⟩,
  ⟨3221406,3534846⟩,
  ⟨3221366,3534811⟩,
  ⟨3221327,3534776⟩,
  ⟨3221287,3534742⟩,
  ⟨3221247,3534707⟩,
  ⟨3221207,3534672⟩,
  ⟨3221167,3534637⟩,
  ⟨3221127,3534603⟩,
  ⟨3221087,3534568⟩,
  ⟨3221047,3534533⟩,
  ⟨3221007,3534498⟩,
  ⟨3220968,3534464⟩,
  ⟨3220928,3534429⟩,
  ⟨3220888,3534394⟩,
  ⟨3220848,3534359⟩,
  ⟨3220808,3534325⟩,
  ⟨3220768,3534290⟩,
  ⟨3220728,3534255⟩,
  ⟨3220688,3534221⟩,
  ⟨3220649,3534186⟩,
  ⟨3220609,3534151⟩,
  ⟨3220569,3534116⟩,
  ⟨3220529,3534082⟩,
  ⟨3220489,3534047⟩,
  ⟨3220449,3534012⟩
]

theorem screenA198400Block15200_15232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15200 screenA198400Boundary15232 screenA198400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15200 screenA198400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15232_15264 : List CellEndpoint := [
  ⟨3220409,3533978⟩,
  ⟨3220370,3533943⟩,
  ⟨3220330,3533908⟩,
  ⟨3220290,3533873⟩,
  ⟨3220250,3533839⟩,
  ⟨3220210,3533804⟩,
  ⟨3220170,3533769⟩,
  ⟨3220131,3533735⟩,
  ⟨3220091,3533700⟩,
  ⟨3220051,3533665⟩,
  ⟨3220011,3533631⟩,
  ⟨3219971,3533596⟩,
  ⟨3219931,3533561⟩,
  ⟨3219892,3533527⟩,
  ⟨3219852,3533492⟩,
  ⟨3219812,3533457⟩,
  ⟨3219772,3533423⟩,
  ⟨3219732,3533388⟩,
  ⟨3219692,3533353⟩,
  ⟨3219653,3533319⟩,
  ⟨3219613,3533284⟩,
  ⟨3219573,3533249⟩,
  ⟨3219533,3533215⟩,
  ⟨3219493,3533180⟩,
  ⟨3219454,3533145⟩,
  ⟨3219414,3533111⟩,
  ⟨3219374,3533076⟩,
  ⟨3219334,3533041⟩,
  ⟨3219294,3533007⟩,
  ⟨3219255,3532972⟩,
  ⟨3219215,3532937⟩,
  ⟨3219175,3532903⟩
]

theorem screenA198400Block15232_15264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15232 screenA198400Boundary15264 screenA198400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15232 screenA198400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15264_15296 : List CellEndpoint := [
  ⟨3219135,3532868⟩,
  ⟨3219095,3532833⟩,
  ⟨3219056,3532799⟩,
  ⟨3219016,3532764⟩,
  ⟨3218976,3532729⟩,
  ⟨3218936,3532695⟩,
  ⟨3218897,3532660⟩,
  ⟨3218857,3532626⟩,
  ⟨3218817,3532591⟩,
  ⟨3218777,3532556⟩,
  ⟨3218737,3532522⟩,
  ⟨3218698,3532487⟩,
  ⟨3218658,3532452⟩,
  ⟨3218618,3532418⟩,
  ⟨3218578,3532383⟩,
  ⟨3218539,3532349⟩,
  ⟨3218499,3532314⟩,
  ⟨3218459,3532279⟩,
  ⟨3218419,3532245⟩,
  ⟨3218380,3532210⟩,
  ⟨3218340,3532176⟩,
  ⟨3218300,3532141⟩,
  ⟨3218260,3532106⟩,
  ⟨3218221,3532072⟩,
  ⟨3218181,3532037⟩,
  ⟨3218141,3532003⟩,
  ⟨3218101,3531968⟩,
  ⟨3218062,3531933⟩,
  ⟨3218022,3531899⟩,
  ⟨3217982,3531864⟩,
  ⟨3217942,3531830⟩,
  ⟨3217903,3531795⟩
]

theorem screenA198400Block15264_15296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15264 screenA198400Boundary15296 screenA198400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15264 screenA198400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15296_15328 : List CellEndpoint := [
  ⟨3217863,3531761⟩,
  ⟨3217823,3531726⟩,
  ⟨3217784,3531691⟩,
  ⟨3217744,3531657⟩,
  ⟨3217704,3531622⟩,
  ⟨3217664,3531588⟩,
  ⟨3217625,3531553⟩,
  ⟨3217585,3531519⟩,
  ⟨3217545,3531484⟩,
  ⟨3217506,3531449⟩,
  ⟨3217466,3531415⟩,
  ⟨3217426,3531380⟩,
  ⟨3217386,3531346⟩,
  ⟨3217347,3531311⟩,
  ⟨3217307,3531277⟩,
  ⟨3217267,3531242⟩,
  ⟨3217228,3531207⟩,
  ⟨3217188,3531173⟩,
  ⟨3217148,3531138⟩,
  ⟨3217109,3531104⟩,
  ⟨3217069,3531069⟩,
  ⟨3217029,3531035⟩,
  ⟨3216989,3531000⟩,
  ⟨3216950,3530966⟩,
  ⟨3216910,3530931⟩,
  ⟨3216870,3530897⟩,
  ⟨3216831,3530862⟩,
  ⟨3216791,3530828⟩,
  ⟨3216751,3530793⟩,
  ⟨3216712,3530759⟩,
  ⟨3216672,3530724⟩,
  ⟨3216632,3530690⟩
]

theorem screenA198400Block15296_15328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15296 screenA198400Boundary15328 screenA198400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15296 screenA198400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15328_15360 : List CellEndpoint := [
  ⟨3216593,3530655⟩,
  ⟨3216553,3530620⟩,
  ⟨3216513,3530586⟩,
  ⟨3216474,3530551⟩,
  ⟨3216434,3530517⟩,
  ⟨3216394,3530482⟩,
  ⟨3216355,3530448⟩,
  ⟨3216315,3530413⟩,
  ⟨3216275,3530379⟩,
  ⟨3216236,3530344⟩,
  ⟨3216196,3530310⟩,
  ⟨3216156,3530275⟩,
  ⟨3216117,3530241⟩,
  ⟨3216077,3530206⟩,
  ⟨3216038,3530172⟩,
  ⟨3215998,3530137⟩,
  ⟨3215958,3530103⟩,
  ⟨3215919,3530069⟩,
  ⟨3215879,3530034⟩,
  ⟨3215839,3530000⟩,
  ⟨3215800,3529965⟩,
  ⟨3215760,3529931⟩,
  ⟨3215720,3529896⟩,
  ⟨3215681,3529862⟩,
  ⟨3215641,3529827⟩,
  ⟨3215602,3529793⟩,
  ⟨3215562,3529758⟩,
  ⟨3215522,3529724⟩,
  ⟨3215483,3529689⟩,
  ⟨3215443,3529655⟩,
  ⟨3215403,3529620⟩,
  ⟨3215364,3529586⟩
]

theorem screenA198400Block15328_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15328 screenA198400Boundary15360 screenA198400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15328 screenA198400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14848_14912 : List CellEndpoint := screenA198400Rows14848_14880++screenA198400Rows14880_14912
theorem screenA198400Block14848_14912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14848 screenA198400Boundary14912 screenA198400Rows14848_14912 :=
  screenA198400Block14848_14880.append screenA198400Block14880_14912

def screenA198400Rows14912_14976 : List CellEndpoint := screenA198400Rows14912_14944++screenA198400Rows14944_14976
theorem screenA198400Block14912_14976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14912 screenA198400Boundary14976 screenA198400Rows14912_14976 :=
  screenA198400Block14912_14944.append screenA198400Block14944_14976

def screenA198400Rows14848_14976 : List CellEndpoint := screenA198400Rows14848_14912++screenA198400Rows14912_14976
theorem screenA198400Block14848_14976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14848 screenA198400Boundary14976 screenA198400Rows14848_14976 :=
  screenA198400Block14848_14912.append screenA198400Block14912_14976

def screenA198400Rows14976_15040 : List CellEndpoint := screenA198400Rows14976_15008++screenA198400Rows15008_15040
theorem screenA198400Block14976_15040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14976 screenA198400Boundary15040 screenA198400Rows14976_15040 :=
  screenA198400Block14976_15008.append screenA198400Block15008_15040

def screenA198400Rows15040_15104 : List CellEndpoint := screenA198400Rows15040_15072++screenA198400Rows15072_15104
theorem screenA198400Block15040_15104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15040 screenA198400Boundary15104 screenA198400Rows15040_15104 :=
  screenA198400Block15040_15072.append screenA198400Block15072_15104

def screenA198400Rows14976_15104 : List CellEndpoint := screenA198400Rows14976_15040++screenA198400Rows15040_15104
theorem screenA198400Block14976_15104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14976 screenA198400Boundary15104 screenA198400Rows14976_15104 :=
  screenA198400Block14976_15040.append screenA198400Block15040_15104

def screenA198400Rows14848_15104 : List CellEndpoint := screenA198400Rows14848_14976++screenA198400Rows14976_15104
theorem screenA198400Block14848_15104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14848 screenA198400Boundary15104 screenA198400Rows14848_15104 :=
  screenA198400Block14848_14976.append screenA198400Block14976_15104

def screenA198400Rows15104_15168 : List CellEndpoint := screenA198400Rows15104_15136++screenA198400Rows15136_15168
theorem screenA198400Block15104_15168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15104 screenA198400Boundary15168 screenA198400Rows15104_15168 :=
  screenA198400Block15104_15136.append screenA198400Block15136_15168

def screenA198400Rows15168_15232 : List CellEndpoint := screenA198400Rows15168_15200++screenA198400Rows15200_15232
theorem screenA198400Block15168_15232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15168 screenA198400Boundary15232 screenA198400Rows15168_15232 :=
  screenA198400Block15168_15200.append screenA198400Block15200_15232

def screenA198400Rows15104_15232 : List CellEndpoint := screenA198400Rows15104_15168++screenA198400Rows15168_15232
theorem screenA198400Block15104_15232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15104 screenA198400Boundary15232 screenA198400Rows15104_15232 :=
  screenA198400Block15104_15168.append screenA198400Block15168_15232

def screenA198400Rows15232_15296 : List CellEndpoint := screenA198400Rows15232_15264++screenA198400Rows15264_15296
theorem screenA198400Block15232_15296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15232 screenA198400Boundary15296 screenA198400Rows15232_15296 :=
  screenA198400Block15232_15264.append screenA198400Block15264_15296

def screenA198400Rows15296_15360 : List CellEndpoint := screenA198400Rows15296_15328++screenA198400Rows15328_15360
theorem screenA198400Block15296_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15296 screenA198400Boundary15360 screenA198400Rows15296_15360 :=
  screenA198400Block15296_15328.append screenA198400Block15328_15360

def screenA198400Rows15232_15360 : List CellEndpoint := screenA198400Rows15232_15296++screenA198400Rows15296_15360
theorem screenA198400Block15232_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15232 screenA198400Boundary15360 screenA198400Rows15232_15360 :=
  screenA198400Block15232_15296.append screenA198400Block15296_15360

def screenA198400Rows15104_15360 : List CellEndpoint := screenA198400Rows15104_15232++screenA198400Rows15232_15360
theorem screenA198400Block15104_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15104 screenA198400Boundary15360 screenA198400Rows15104_15360 :=
  screenA198400Block15104_15232.append screenA198400Block15232_15360

def screenA198400Rows14848_15360 : List CellEndpoint := screenA198400Rows14848_15104++screenA198400Rows15104_15360
theorem screenA198400Block14848_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14848 screenA198400Boundary15360 screenA198400Rows14848_15360 :=
  screenA198400Block14848_15104.append screenA198400Block15104_15360

end V8.RealModel.ScreenGrid
