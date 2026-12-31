import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows14848_14880 : List CellEndpoint := [
  ⟨3353720,3653437⟩,
  ⟨3353681,3653402⟩,
  ⟨3353642,3653367⟩,
  ⟨3353603,3653333⟩,
  ⟨3353564,3653298⟩,
  ⟨3353525,3653264⟩,
  ⟨3353486,3653229⟩,
  ⟨3353447,3653195⟩,
  ⟨3353408,3653160⟩,
  ⟨3353369,3653126⟩,
  ⟨3353330,3653091⟩,
  ⟨3353292,3653056⟩,
  ⟨3353253,3653022⟩,
  ⟨3353214,3652987⟩,
  ⟨3353175,3652953⟩,
  ⟨3353136,3652918⟩,
  ⟨3353097,3652884⟩,
  ⟨3353058,3652849⟩,
  ⟨3353019,3652815⟩,
  ⟨3352980,3652780⟩,
  ⟨3352941,3652746⟩,
  ⟨3352903,3652711⟩,
  ⟨3352864,3652677⟩,
  ⟨3352825,3652642⟩,
  ⟨3352786,3652607⟩,
  ⟨3352747,3652573⟩,
  ⟨3352708,3652538⟩,
  ⟨3352669,3652504⟩,
  ⟨3352630,3652469⟩,
  ⟨3352592,3652435⟩,
  ⟨3352553,3652400⟩,
  ⟨3352514,3652366⟩
]

theorem screenA294200Block14848_14880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14848 screenA294200Boundary14880 screenA294200Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14848 screenA294200Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14880_14912 : List CellEndpoint := [
  ⟨3352475,3652331⟩,
  ⟨3352436,3652297⟩,
  ⟨3352397,3652262⟩,
  ⟨3352358,3652228⟩,
  ⟨3352320,3652193⟩,
  ⟨3352281,3652159⟩,
  ⟨3352242,3652124⟩,
  ⟨3352203,3652090⟩,
  ⟨3352164,3652055⟩,
  ⟨3352125,3652021⟩,
  ⟨3352087,3651986⟩,
  ⟨3352048,3651952⟩,
  ⟨3352009,3651917⟩,
  ⟨3351970,3651883⟩,
  ⟨3351931,3651849⟩,
  ⟨3351892,3651814⟩,
  ⟨3351854,3651780⟩,
  ⟨3351815,3651745⟩,
  ⟨3351776,3651711⟩,
  ⟨3351737,3651676⟩,
  ⟨3351698,3651642⟩,
  ⟨3351659,3651607⟩,
  ⟨3351621,3651573⟩,
  ⟨3351582,3651538⟩,
  ⟨3351543,3651504⟩,
  ⟨3351504,3651469⟩,
  ⟨3351465,3651435⟩,
  ⟨3351426,3651400⟩,
  ⟨3351388,3651366⟩,
  ⟨3351349,3651332⟩,
  ⟨3351310,3651297⟩,
  ⟨3351271,3651263⟩
]

theorem screenA294200Block14880_14912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14880 screenA294200Boundary14912 screenA294200Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14880 screenA294200Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14912_14944 : List CellEndpoint := [
  ⟨3351232,3651228⟩,
  ⟨3351194,3651194⟩,
  ⟨3351155,3651159⟩,
  ⟨3351116,3651125⟩,
  ⟨3351077,3651091⟩,
  ⟨3351038,3651056⟩,
  ⟨3351000,3651022⟩,
  ⟨3350961,3650987⟩,
  ⟨3350922,3650953⟩,
  ⟨3350883,3650918⟩,
  ⟨3350845,3650884⟩,
  ⟨3350806,3650850⟩,
  ⟨3350767,3650815⟩,
  ⟨3350728,3650781⟩,
  ⟨3350689,3650746⟩,
  ⟨3350651,3650712⟩,
  ⟨3350612,3650677⟩,
  ⟨3350573,3650643⟩,
  ⟨3350534,3650609⟩,
  ⟨3350496,3650574⟩,
  ⟨3350457,3650540⟩,
  ⟨3350418,3650505⟩,
  ⟨3350379,3650471⟩,
  ⟨3350341,3650437⟩,
  ⟨3350302,3650402⟩,
  ⟨3350263,3650368⟩,
  ⟨3350224,3650333⟩,
  ⟨3350186,3650299⟩,
  ⟨3350147,3650265⟩,
  ⟨3350108,3650230⟩,
  ⟨3350069,3650196⟩,
  ⟨3350031,3650162⟩
]

theorem screenA294200Block14912_14944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14912 screenA294200Boundary14944 screenA294200Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14912 screenA294200Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14944_14976 : List CellEndpoint := [
  ⟨3349992,3650127⟩,
  ⟨3349953,3650093⟩,
  ⟨3349914,3650058⟩,
  ⟨3349876,3650024⟩,
  ⟨3349837,3649990⟩,
  ⟨3349798,3649955⟩,
  ⟨3349759,3649921⟩,
  ⟨3349721,3649887⟩,
  ⟨3349682,3649852⟩,
  ⟨3349643,3649818⟩,
  ⟨3349605,3649784⟩,
  ⟨3349566,3649749⟩,
  ⟨3349527,3649715⟩,
  ⟨3349488,3649680⟩,
  ⟨3349450,3649646⟩,
  ⟨3349411,3649612⟩,
  ⟨3349372,3649577⟩,
  ⟨3349334,3649543⟩,
  ⟨3349295,3649509⟩,
  ⟨3349256,3649474⟩,
  ⟨3349217,3649440⟩,
  ⟨3349179,3649406⟩,
  ⟨3349140,3649371⟩,
  ⟨3349101,3649337⟩,
  ⟨3349063,3649303⟩,
  ⟨3349024,3649268⟩,
  ⟨3348985,3649234⟩,
  ⟨3348947,3649200⟩,
  ⟨3348908,3649165⟩,
  ⟨3348869,3649131⟩,
  ⟨3348831,3649097⟩,
  ⟨3348792,3649063⟩
]

theorem screenA294200Block14944_14976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14944 screenA294200Boundary14976 screenA294200Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14944 screenA294200Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14976_15008 : List CellEndpoint := [
  ⟨3348753,3649028⟩,
  ⟨3348715,3648994⟩,
  ⟨3348676,3648960⟩,
  ⟨3348637,3648925⟩,
  ⟨3348599,3648891⟩,
  ⟨3348560,3648857⟩,
  ⟨3348521,3648822⟩,
  ⟨3348483,3648788⟩,
  ⟨3348444,3648754⟩,
  ⟨3348405,3648719⟩,
  ⟨3348367,3648685⟩,
  ⟨3348328,3648651⟩,
  ⟨3348289,3648617⟩,
  ⟨3348251,3648582⟩,
  ⟨3348212,3648548⟩,
  ⟨3348173,3648514⟩,
  ⟨3348135,3648479⟩,
  ⟨3348096,3648445⟩,
  ⟨3348057,3648411⟩,
  ⟨3348019,3648377⟩,
  ⟨3347980,3648342⟩,
  ⟨3347942,3648308⟩,
  ⟨3347903,3648274⟩,
  ⟨3347864,3648240⟩,
  ⟨3347826,3648205⟩,
  ⟨3347787,3648171⟩,
  ⟨3347748,3648137⟩,
  ⟨3347710,3648103⟩,
  ⟨3347671,3648068⟩,
  ⟨3347633,3648034⟩,
  ⟨3347594,3648000⟩,
  ⟨3347555,3647966⟩
]

theorem screenA294200Block14976_15008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14976 screenA294200Boundary15008 screenA294200Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14976 screenA294200Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15008_15040 : List CellEndpoint := [
  ⟨3347517,3647931⟩,
  ⟨3347478,3647897⟩,
  ⟨3347440,3647863⟩,
  ⟨3347401,3647829⟩,
  ⟨3347362,3647794⟩,
  ⟨3347324,3647760⟩,
  ⟨3347285,3647726⟩,
  ⟨3347247,3647692⟩,
  ⟨3347208,3647657⟩,
  ⟨3347169,3647623⟩,
  ⟨3347131,3647589⟩,
  ⟨3347092,3647555⟩,
  ⟨3347054,3647520⟩,
  ⟨3347015,3647486⟩,
  ⟨3346976,3647452⟩,
  ⟨3346938,3647418⟩,
  ⟨3346899,3647384⟩,
  ⟨3346861,3647349⟩,
  ⟨3346822,3647315⟩,
  ⟨3346784,3647281⟩,
  ⟨3346745,3647247⟩,
  ⟨3346706,3647212⟩,
  ⟨3346668,3647178⟩,
  ⟨3346629,3647144⟩,
  ⟨3346591,3647110⟩,
  ⟨3346552,3647076⟩,
  ⟨3346514,3647041⟩,
  ⟨3346475,3647007⟩,
  ⟨3346436,3646973⟩,
  ⟨3346398,3646939⟩,
  ⟨3346359,3646905⟩,
  ⟨3346321,3646871⟩
]

theorem screenA294200Block15008_15040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15008 screenA294200Boundary15040 screenA294200Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15008 screenA294200Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15040_15072 : List CellEndpoint := [
  ⟨3346282,3646836⟩,
  ⟨3346244,3646802⟩,
  ⟨3346205,3646768⟩,
  ⟨3346167,3646734⟩,
  ⟨3346128,3646700⟩,
  ⟨3346089,3646665⟩,
  ⟨3346051,3646631⟩,
  ⟨3346012,3646597⟩,
  ⟨3345974,3646563⟩,
  ⟨3345935,3646529⟩,
  ⟨3345897,3646495⟩,
  ⟨3345858,3646460⟩,
  ⟨3345820,3646426⟩,
  ⟨3345781,3646392⟩,
  ⟨3345743,3646358⟩,
  ⟨3345704,3646324⟩,
  ⟨3345666,3646290⟩,
  ⟨3345627,3646256⟩,
  ⟨3345589,3646221⟩,
  ⟨3345550,3646187⟩,
  ⟨3345512,3646153⟩,
  ⟨3345473,3646119⟩,
  ⟨3345434,3646085⟩,
  ⟨3345396,3646051⟩,
  ⟨3345357,3646017⟩,
  ⟨3345319,3645982⟩,
  ⟨3345280,3645948⟩,
  ⟨3345242,3645914⟩,
  ⟨3345203,3645880⟩,
  ⟨3345165,3645846⟩,
  ⟨3345126,3645812⟩,
  ⟨3345088,3645778⟩
]

theorem screenA294200Block15040_15072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15040 screenA294200Boundary15072 screenA294200Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15040 screenA294200Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15072_15104 : List CellEndpoint := [
  ⟨3345049,3645743⟩,
  ⟨3345011,3645709⟩,
  ⟨3344973,3645675⟩,
  ⟨3344934,3645641⟩,
  ⟨3344896,3645607⟩,
  ⟨3344857,3645573⟩,
  ⟨3344819,3645539⟩,
  ⟨3344780,3645505⟩,
  ⟨3344742,3645471⟩,
  ⟨3344703,3645436⟩,
  ⟨3344665,3645402⟩,
  ⟨3344626,3645368⟩,
  ⟨3344588,3645334⟩,
  ⟨3344549,3645300⟩,
  ⟨3344511,3645266⟩,
  ⟨3344472,3645232⟩,
  ⟨3344434,3645198⟩,
  ⟨3344395,3645164⟩,
  ⟨3344357,3645130⟩,
  ⟨3344319,3645096⟩,
  ⟨3344280,3645061⟩,
  ⟨3344242,3645027⟩,
  ⟨3344203,3644993⟩,
  ⟨3344165,3644959⟩,
  ⟨3344126,3644925⟩,
  ⟨3344088,3644891⟩,
  ⟨3344049,3644857⟩,
  ⟨3344011,3644823⟩,
  ⟨3343973,3644789⟩,
  ⟨3343934,3644755⟩,
  ⟨3343896,3644721⟩,
  ⟨3343857,3644687⟩
]

theorem screenA294200Block15072_15104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15072 screenA294200Boundary15104 screenA294200Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15072 screenA294200Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15104_15136 : List CellEndpoint := [
  ⟨3343819,3644653⟩,
  ⟨3343780,3644619⟩,
  ⟨3343742,3644585⟩,
  ⟨3343704,3644550⟩,
  ⟨3343665,3644516⟩,
  ⟨3343627,3644482⟩,
  ⟨3343588,3644448⟩,
  ⟨3343550,3644414⟩,
  ⟨3343512,3644380⟩,
  ⟨3343473,3644346⟩,
  ⟨3343435,3644312⟩,
  ⟨3343396,3644278⟩,
  ⟨3343358,3644244⟩,
  ⟨3343320,3644210⟩,
  ⟨3343281,3644176⟩,
  ⟨3343243,3644142⟩,
  ⟨3343204,3644108⟩,
  ⟨3343166,3644074⟩,
  ⟨3343128,3644040⟩,
  ⟨3343089,3644006⟩,
  ⟨3343051,3643972⟩,
  ⟨3343012,3643938⟩,
  ⟨3342974,3643904⟩,
  ⟨3342936,3643870⟩,
  ⟨3342897,3643836⟩,
  ⟨3342859,3643802⟩,
  ⟨3342821,3643768⟩,
  ⟨3342782,3643734⟩,
  ⟨3342744,3643700⟩,
  ⟨3342705,3643666⟩,
  ⟨3342667,3643632⟩,
  ⟨3342629,3643598⟩
]

theorem screenA294200Block15104_15136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15104 screenA294200Boundary15136 screenA294200Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15104 screenA294200Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15136_15168 : List CellEndpoint := [
  ⟨3342590,3643564⟩,
  ⟨3342552,3643530⟩,
  ⟨3342514,3643496⟩,
  ⟨3342475,3643462⟩,
  ⟨3342437,3643428⟩,
  ⟨3342399,3643394⟩,
  ⟨3342360,3643360⟩,
  ⟨3342322,3643326⟩,
  ⟨3342284,3643292⟩,
  ⟨3342245,3643258⟩,
  ⟨3342207,3643224⟩,
  ⟨3342168,3643190⟩,
  ⟨3342130,3643156⟩,
  ⟨3342092,3643122⟩,
  ⟨3342053,3643088⟩,
  ⟨3342015,3643054⟩,
  ⟨3341977,3643020⟩,
  ⟨3341938,3642986⟩,
  ⟨3341900,3642952⟩,
  ⟨3341862,3642918⟩,
  ⟨3341823,3642884⟩,
  ⟨3341785,3642850⟩,
  ⟨3341747,3642816⟩,
  ⟨3341709,3642782⟩,
  ⟨3341670,3642749⟩,
  ⟨3341632,3642715⟩,
  ⟨3341594,3642681⟩,
  ⟨3341555,3642647⟩,
  ⟨3341517,3642613⟩,
  ⟨3341479,3642579⟩,
  ⟨3341440,3642545⟩,
  ⟨3341402,3642511⟩
]

theorem screenA294200Block15136_15168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15136 screenA294200Boundary15168 screenA294200Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15136 screenA294200Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15168_15200 : List CellEndpoint := [
  ⟨3341364,3642477⟩,
  ⟨3341325,3642443⟩,
  ⟨3341287,3642409⟩,
  ⟨3341249,3642375⟩,
  ⟨3341211,3642341⟩,
  ⟨3341172,3642307⟩,
  ⟨3341134,3642273⟩,
  ⟨3341096,3642240⟩,
  ⟨3341057,3642206⟩,
  ⟨3341019,3642172⟩,
  ⟨3340981,3642138⟩,
  ⟨3340943,3642104⟩,
  ⟨3340904,3642070⟩,
  ⟨3340866,3642036⟩,
  ⟨3340828,3642002⟩,
  ⟨3340789,3641968⟩,
  ⟨3340751,3641934⟩,
  ⟨3340713,3641900⟩,
  ⟨3340675,3641867⟩,
  ⟨3340636,3641833⟩,
  ⟨3340598,3641799⟩,
  ⟨3340560,3641765⟩,
  ⟨3340521,3641731⟩,
  ⟨3340483,3641697⟩,
  ⟨3340445,3641663⟩,
  ⟨3340407,3641629⟩,
  ⟨3340368,3641595⟩,
  ⟨3340330,3641562⟩,
  ⟨3340292,3641528⟩,
  ⟨3340254,3641494⟩,
  ⟨3340215,3641460⟩,
  ⟨3340177,3641426⟩
]

theorem screenA294200Block15168_15200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15168 screenA294200Boundary15200 screenA294200Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15168 screenA294200Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15200_15232 : List CellEndpoint := [
  ⟨3340139,3641392⟩,
  ⟨3340101,3641358⟩,
  ⟨3340062,3641325⟩,
  ⟨3340024,3641291⟩,
  ⟨3339986,3641257⟩,
  ⟨3339948,3641223⟩,
  ⟨3339909,3641189⟩,
  ⟨3339871,3641155⟩,
  ⟨3339833,3641121⟩,
  ⟨3339795,3641087⟩,
  ⟨3339757,3641054⟩,
  ⟨3339718,3641020⟩,
  ⟨3339680,3640986⟩,
  ⟨3339642,3640952⟩,
  ⟨3339604,3640918⟩,
  ⟨3339565,3640884⟩,
  ⟨3339527,3640851⟩,
  ⟨3339489,3640817⟩,
  ⟨3339451,3640783⟩,
  ⟨3339413,3640749⟩,
  ⟨3339374,3640715⟩,
  ⟨3339336,3640681⟩,
  ⟨3339298,3640648⟩,
  ⟨3339260,3640614⟩,
  ⟨3339222,3640580⟩,
  ⟨3339183,3640546⟩,
  ⟨3339145,3640512⟩,
  ⟨3339107,3640478⟩,
  ⟨3339069,3640445⟩,
  ⟨3339031,3640411⟩,
  ⟨3338992,3640377⟩,
  ⟨3338954,3640343⟩
]

theorem screenA294200Block15200_15232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15200 screenA294200Boundary15232 screenA294200Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15200 screenA294200Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15232_15264 : List CellEndpoint := [
  ⟨3338916,3640309⟩,
  ⟨3338878,3640276⟩,
  ⟨3338840,3640242⟩,
  ⟨3338801,3640208⟩,
  ⟨3338763,3640174⟩,
  ⟨3338725,3640140⟩,
  ⟨3338687,3640107⟩,
  ⟨3338649,3640073⟩,
  ⟨3338611,3640039⟩,
  ⟨3338572,3640005⟩,
  ⟨3338534,3639971⟩,
  ⟨3338496,3639938⟩,
  ⟨3338458,3639904⟩,
  ⟨3338420,3639870⟩,
  ⟨3338382,3639836⟩,
  ⟨3338344,3639803⟩,
  ⟨3338305,3639769⟩,
  ⟨3338267,3639735⟩,
  ⟨3338229,3639701⟩,
  ⟨3338191,3639667⟩,
  ⟨3338153,3639634⟩,
  ⟨3338115,3639600⟩,
  ⟨3338076,3639566⟩,
  ⟨3338038,3639532⟩,
  ⟨3338000,3639499⟩,
  ⟨3337962,3639465⟩,
  ⟨3337924,3639431⟩,
  ⟨3337886,3639397⟩,
  ⟨3337848,3639364⟩,
  ⟨3337810,3639330⟩,
  ⟨3337771,3639296⟩,
  ⟨3337733,3639262⟩
]

theorem screenA294200Block15232_15264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15232 screenA294200Boundary15264 screenA294200Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15232 screenA294200Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15264_15296 : List CellEndpoint := [
  ⟨3337695,3639229⟩,
  ⟨3337657,3639195⟩,
  ⟨3337619,3639161⟩,
  ⟨3337581,3639127⟩,
  ⟨3337543,3639094⟩,
  ⟨3337505,3639060⟩,
  ⟨3337466,3639026⟩,
  ⟨3337428,3638992⟩,
  ⟨3337390,3638959⟩,
  ⟨3337352,3638925⟩,
  ⟨3337314,3638891⟩,
  ⟨3337276,3638858⟩,
  ⟨3337238,3638824⟩,
  ⟨3337200,3638790⟩,
  ⟨3337162,3638756⟩,
  ⟨3337124,3638723⟩,
  ⟨3337086,3638689⟩,
  ⟨3337047,3638655⟩,
  ⟨3337009,3638622⟩,
  ⟨3336971,3638588⟩,
  ⟨3336933,3638554⟩,
  ⟨3336895,3638520⟩,
  ⟨3336857,3638487⟩,
  ⟨3336819,3638453⟩,
  ⟨3336781,3638419⟩,
  ⟨3336743,3638386⟩,
  ⟨3336705,3638352⟩,
  ⟨3336667,3638318⟩,
  ⟨3336629,3638285⟩,
  ⟨3336591,3638251⟩,
  ⟨3336552,3638217⟩,
  ⟨3336514,3638183⟩
]

theorem screenA294200Block15264_15296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15264 screenA294200Boundary15296 screenA294200Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15264 screenA294200Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15296_15328 : List CellEndpoint := [
  ⟨3336476,3638150⟩,
  ⟨3336438,3638116⟩,
  ⟨3336400,3638082⟩,
  ⟨3336362,3638049⟩,
  ⟨3336324,3638015⟩,
  ⟨3336286,3637981⟩,
  ⟨3336248,3637948⟩,
  ⟨3336210,3637914⟩,
  ⟨3336172,3637880⟩,
  ⟨3336134,3637847⟩,
  ⟨3336096,3637813⟩,
  ⟨3336058,3637779⟩,
  ⟨3336020,3637746⟩,
  ⟨3335982,3637712⟩,
  ⟨3335944,3637678⟩,
  ⟨3335906,3637645⟩,
  ⟨3335868,3637611⟩,
  ⟨3335830,3637577⟩,
  ⟨3335792,3637544⟩,
  ⟨3335754,3637510⟩,
  ⟨3335716,3637477⟩,
  ⟨3335678,3637443⟩,
  ⟨3335640,3637409⟩,
  ⟨3335602,3637376⟩,
  ⟨3335563,3637342⟩,
  ⟨3335525,3637308⟩,
  ⟨3335487,3637275⟩,
  ⟨3335449,3637241⟩,
  ⟨3335411,3637207⟩,
  ⟨3335373,3637174⟩,
  ⟨3335335,3637140⟩,
  ⟨3335297,3637107⟩
]

theorem screenA294200Block15296_15328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15296 screenA294200Boundary15328 screenA294200Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15296 screenA294200Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15328_15360 : List CellEndpoint := [
  ⟨3335259,3637073⟩,
  ⟨3335221,3637039⟩,
  ⟨3335183,3637006⟩,
  ⟨3335145,3636972⟩,
  ⟨3335107,3636938⟩,
  ⟨3335069,3636905⟩,
  ⟨3335031,3636871⟩,
  ⟨3334993,3636838⟩,
  ⟨3334955,3636804⟩,
  ⟨3334917,3636770⟩,
  ⟨3334880,3636737⟩,
  ⟨3334842,3636703⟩,
  ⟨3334804,3636670⟩,
  ⟨3334766,3636636⟩,
  ⟨3334728,3636602⟩,
  ⟨3334690,3636569⟩,
  ⟨3334652,3636535⟩,
  ⟨3334614,3636502⟩,
  ⟨3334576,3636468⟩,
  ⟨3334538,3636434⟩,
  ⟨3334500,3636401⟩,
  ⟨3334462,3636367⟩,
  ⟨3334424,3636334⟩,
  ⟨3334386,3636300⟩,
  ⟨3334348,3636267⟩,
  ⟨3334310,3636233⟩,
  ⟨3334272,3636199⟩,
  ⟨3334234,3636166⟩,
  ⟨3334196,3636132⟩,
  ⟨3334158,3636099⟩,
  ⟨3334120,3636065⟩,
  ⟨3334082,3636032⟩
]

theorem screenA294200Block15328_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15328 screenA294200Boundary15360 screenA294200Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15328 screenA294200Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14848_14912 : List CellEndpoint := screenA294200Rows14848_14880++screenA294200Rows14880_14912
theorem screenA294200Block14848_14912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14848 screenA294200Boundary14912 screenA294200Rows14848_14912 :=
  screenA294200Block14848_14880.append screenA294200Block14880_14912

def screenA294200Rows14912_14976 : List CellEndpoint := screenA294200Rows14912_14944++screenA294200Rows14944_14976
theorem screenA294200Block14912_14976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14912 screenA294200Boundary14976 screenA294200Rows14912_14976 :=
  screenA294200Block14912_14944.append screenA294200Block14944_14976

def screenA294200Rows14848_14976 : List CellEndpoint := screenA294200Rows14848_14912++screenA294200Rows14912_14976
theorem screenA294200Block14848_14976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14848 screenA294200Boundary14976 screenA294200Rows14848_14976 :=
  screenA294200Block14848_14912.append screenA294200Block14912_14976

def screenA294200Rows14976_15040 : List CellEndpoint := screenA294200Rows14976_15008++screenA294200Rows15008_15040
theorem screenA294200Block14976_15040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14976 screenA294200Boundary15040 screenA294200Rows14976_15040 :=
  screenA294200Block14976_15008.append screenA294200Block15008_15040

def screenA294200Rows15040_15104 : List CellEndpoint := screenA294200Rows15040_15072++screenA294200Rows15072_15104
theorem screenA294200Block15040_15104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15040 screenA294200Boundary15104 screenA294200Rows15040_15104 :=
  screenA294200Block15040_15072.append screenA294200Block15072_15104

def screenA294200Rows14976_15104 : List CellEndpoint := screenA294200Rows14976_15040++screenA294200Rows15040_15104
theorem screenA294200Block14976_15104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14976 screenA294200Boundary15104 screenA294200Rows14976_15104 :=
  screenA294200Block14976_15040.append screenA294200Block15040_15104

def screenA294200Rows14848_15104 : List CellEndpoint := screenA294200Rows14848_14976++screenA294200Rows14976_15104
theorem screenA294200Block14848_15104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14848 screenA294200Boundary15104 screenA294200Rows14848_15104 :=
  screenA294200Block14848_14976.append screenA294200Block14976_15104

def screenA294200Rows15104_15168 : List CellEndpoint := screenA294200Rows15104_15136++screenA294200Rows15136_15168
theorem screenA294200Block15104_15168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15104 screenA294200Boundary15168 screenA294200Rows15104_15168 :=
  screenA294200Block15104_15136.append screenA294200Block15136_15168

def screenA294200Rows15168_15232 : List CellEndpoint := screenA294200Rows15168_15200++screenA294200Rows15200_15232
theorem screenA294200Block15168_15232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15168 screenA294200Boundary15232 screenA294200Rows15168_15232 :=
  screenA294200Block15168_15200.append screenA294200Block15200_15232

def screenA294200Rows15104_15232 : List CellEndpoint := screenA294200Rows15104_15168++screenA294200Rows15168_15232
theorem screenA294200Block15104_15232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15104 screenA294200Boundary15232 screenA294200Rows15104_15232 :=
  screenA294200Block15104_15168.append screenA294200Block15168_15232

def screenA294200Rows15232_15296 : List CellEndpoint := screenA294200Rows15232_15264++screenA294200Rows15264_15296
theorem screenA294200Block15232_15296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15232 screenA294200Boundary15296 screenA294200Rows15232_15296 :=
  screenA294200Block15232_15264.append screenA294200Block15264_15296

def screenA294200Rows15296_15360 : List CellEndpoint := screenA294200Rows15296_15328++screenA294200Rows15328_15360
theorem screenA294200Block15296_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15296 screenA294200Boundary15360 screenA294200Rows15296_15360 :=
  screenA294200Block15296_15328.append screenA294200Block15328_15360

def screenA294200Rows15232_15360 : List CellEndpoint := screenA294200Rows15232_15296++screenA294200Rows15296_15360
theorem screenA294200Block15232_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15232 screenA294200Boundary15360 screenA294200Rows15232_15360 :=
  screenA294200Block15232_15296.append screenA294200Block15296_15360

def screenA294200Rows15104_15360 : List CellEndpoint := screenA294200Rows15104_15232++screenA294200Rows15232_15360
theorem screenA294200Block15104_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15104 screenA294200Boundary15360 screenA294200Rows15104_15360 :=
  screenA294200Block15104_15232.append screenA294200Block15232_15360

def screenA294200Rows14848_15360 : List CellEndpoint := screenA294200Rows14848_15104++screenA294200Rows15104_15360
theorem screenA294200Block14848_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14848 screenA294200Boundary15360 screenA294200Rows14848_15360 :=
  screenA294200Block14848_15104.append screenA294200Block15104_15360

end V8.RealModel.ScreenGrid
