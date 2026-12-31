import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows13312_13344 : List CellEndpoint := [
  ⟨3149552,3467316⟩,
  ⟨3149505,3467276⟩,
  ⟨3149459,3467236⟩,
  ⟨3149413,3467195⟩,
  ⟨3149367,3467155⟩,
  ⟨3149320,3467114⟩,
  ⟨3149274,3467074⟩,
  ⟨3149228,3467034⟩,
  ⟨3149182,3466993⟩,
  ⟨3149135,3466953⟩,
  ⟨3149089,3466913⟩,
  ⟨3149043,3466872⟩,
  ⟨3148997,3466832⟩,
  ⟨3148950,3466792⟩,
  ⟨3148904,3466751⟩,
  ⟨3148858,3466711⟩,
  ⟨3148812,3466671⟩,
  ⟨3148765,3466630⟩,
  ⟨3148719,3466590⟩,
  ⟨3148673,3466550⟩,
  ⟨3148627,3466509⟩,
  ⟨3148581,3466469⟩,
  ⟨3148534,3466429⟩,
  ⟨3148488,3466388⟩,
  ⟨3148442,3466348⟩,
  ⟨3148396,3466308⟩,
  ⟨3148350,3466267⟩,
  ⟨3148303,3466227⟩,
  ⟨3148257,3466187⟩,
  ⟨3148211,3466146⟩,
  ⟨3148165,3466106⟩,
  ⟨3148119,3466066⟩
]

theorem screenA121100Block13312_13344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary13344 screenA121100Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13312 screenA121100Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13344_13376 : List CellEndpoint := [
  ⟨3148072,3466025⟩,
  ⟨3148026,3465985⟩,
  ⟨3147980,3465945⟩,
  ⟨3147934,3465905⟩,
  ⟨3147888,3465864⟩,
  ⟨3147842,3465824⟩,
  ⟨3147795,3465784⟩,
  ⟨3147749,3465743⟩,
  ⟨3147703,3465703⟩,
  ⟨3147657,3465663⟩,
  ⟨3147611,3465623⟩,
  ⟨3147565,3465582⟩,
  ⟨3147518,3465542⟩,
  ⟨3147472,3465502⟩,
  ⟨3147426,3465462⟩,
  ⟨3147380,3465421⟩,
  ⟨3147334,3465381⟩,
  ⟨3147288,3465341⟩,
  ⟨3147242,3465301⟩,
  ⟨3147195,3465260⟩,
  ⟨3147149,3465220⟩,
  ⟨3147103,3465180⟩,
  ⟨3147057,3465140⟩,
  ⟨3147011,3465099⟩,
  ⟨3146965,3465059⟩,
  ⟨3146919,3465019⟩,
  ⟨3146873,3464979⟩,
  ⟨3146827,3464938⟩,
  ⟨3146780,3464898⟩,
  ⟨3146734,3464858⟩,
  ⟨3146688,3464818⟩,
  ⟨3146642,3464778⟩
]

theorem screenA121100Block13344_13376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13344 screenA121100Boundary13376 screenA121100Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13344 screenA121100Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13376_13408 : List CellEndpoint := [
  ⟨3146596,3464737⟩,
  ⟨3146550,3464697⟩,
  ⟨3146504,3464657⟩,
  ⟨3146458,3464617⟩,
  ⟨3146412,3464576⟩,
  ⟨3146366,3464536⟩,
  ⟨3146319,3464496⟩,
  ⟨3146273,3464456⟩,
  ⟨3146227,3464416⟩,
  ⟨3146181,3464375⟩,
  ⟨3146135,3464335⟩,
  ⟨3146089,3464295⟩,
  ⟨3146043,3464255⟩,
  ⟨3145997,3464215⟩,
  ⟨3145951,3464175⟩,
  ⟨3145905,3464134⟩,
  ⟨3145859,3464094⟩,
  ⟨3145813,3464054⟩,
  ⟨3145767,3464014⟩,
  ⟨3145721,3463974⟩,
  ⟨3145675,3463934⟩,
  ⟨3145628,3463893⟩,
  ⟨3145582,3463853⟩,
  ⟨3145536,3463813⟩,
  ⟨3145490,3463773⟩,
  ⟨3145444,3463733⟩,
  ⟨3145398,3463693⟩,
  ⟨3145352,3463652⟩,
  ⟨3145306,3463612⟩,
  ⟨3145260,3463572⟩,
  ⟨3145214,3463532⟩,
  ⟨3145168,3463492⟩
]

theorem screenA121100Block13376_13408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13376 screenA121100Boundary13408 screenA121100Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13376 screenA121100Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13408_13440 : List CellEndpoint := [
  ⟨3145122,3463452⟩,
  ⟨3145076,3463412⟩,
  ⟨3145030,3463372⟩,
  ⟨3144984,3463331⟩,
  ⟨3144938,3463291⟩,
  ⟨3144892,3463251⟩,
  ⟨3144846,3463211⟩,
  ⟨3144800,3463171⟩,
  ⟨3144754,3463131⟩,
  ⟨3144708,3463091⟩,
  ⟨3144662,3463051⟩,
  ⟨3144616,3463010⟩,
  ⟨3144570,3462970⟩,
  ⟨3144524,3462930⟩,
  ⟨3144478,3462890⟩,
  ⟨3144432,3462850⟩,
  ⟨3144386,3462810⟩,
  ⟨3144340,3462770⟩,
  ⟨3144294,3462730⟩,
  ⟨3144248,3462690⟩,
  ⟨3144202,3462650⟩,
  ⟨3144156,3462610⟩,
  ⟨3144110,3462570⟩,
  ⟨3144064,3462529⟩,
  ⟨3144018,3462489⟩,
  ⟨3143972,3462449⟩,
  ⟨3143926,3462409⟩,
  ⟨3143880,3462369⟩,
  ⟨3143834,3462329⟩,
  ⟨3143788,3462289⟩,
  ⟨3143742,3462249⟩,
  ⟨3143696,3462209⟩
]

theorem screenA121100Block13408_13440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13408 screenA121100Boundary13440 screenA121100Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13408 screenA121100Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13440_13472 : List CellEndpoint := [
  ⟨3143651,3462169⟩,
  ⟨3143605,3462129⟩,
  ⟨3143559,3462089⟩,
  ⟨3143513,3462049⟩,
  ⟨3143467,3462009⟩,
  ⟨3143421,3461969⟩,
  ⟨3143375,3461929⟩,
  ⟨3143329,3461889⟩,
  ⟨3143283,3461849⟩,
  ⟨3143237,3461809⟩,
  ⟨3143191,3461769⟩,
  ⟨3143145,3461729⟩,
  ⟨3143099,3461688⟩,
  ⟨3143053,3461648⟩,
  ⟨3143008,3461608⟩,
  ⟨3142962,3461568⟩,
  ⟨3142916,3461528⟩,
  ⟨3142870,3461488⟩,
  ⟨3142824,3461448⟩,
  ⟨3142778,3461408⟩,
  ⟨3142732,3461368⟩,
  ⟨3142686,3461328⟩,
  ⟨3142640,3461288⟩,
  ⟨3142594,3461248⟩,
  ⟨3142549,3461208⟩,
  ⟨3142503,3461168⟩,
  ⟨3142457,3461129⟩,
  ⟨3142411,3461089⟩,
  ⟨3142365,3461049⟩,
  ⟨3142319,3461009⟩,
  ⟨3142273,3460969⟩,
  ⟨3142227,3460929⟩
]

theorem screenA121100Block13440_13472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13440 screenA121100Boundary13472 screenA121100Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13440 screenA121100Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13472_13504 : List CellEndpoint := [
  ⟨3142182,3460889⟩,
  ⟨3142136,3460849⟩,
  ⟨3142090,3460809⟩,
  ⟨3142044,3460769⟩,
  ⟨3141998,3460729⟩,
  ⟨3141952,3460689⟩,
  ⟨3141906,3460649⟩,
  ⟨3141861,3460609⟩,
  ⟨3141815,3460569⟩,
  ⟨3141769,3460529⟩,
  ⟨3141723,3460489⟩,
  ⟨3141677,3460449⟩,
  ⟨3141631,3460409⟩,
  ⟨3141586,3460369⟩,
  ⟨3141540,3460329⟩,
  ⟨3141494,3460289⟩,
  ⟨3141448,3460250⟩,
  ⟨3141402,3460210⟩,
  ⟨3141356,3460170⟩,
  ⟨3141311,3460130⟩,
  ⟨3141265,3460090⟩,
  ⟨3141219,3460050⟩,
  ⟨3141173,3460010⟩,
  ⟨3141127,3459970⟩,
  ⟨3141082,3459930⟩,
  ⟨3141036,3459890⟩,
  ⟨3140990,3459850⟩,
  ⟨3140944,3459810⟩,
  ⟨3140898,3459771⟩,
  ⟨3140853,3459731⟩,
  ⟨3140807,3459691⟩,
  ⟨3140761,3459651⟩
]

theorem screenA121100Block13472_13504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13472 screenA121100Boundary13504 screenA121100Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13472 screenA121100Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13504_13536 : List CellEndpoint := [
  ⟨3140715,3459611⟩,
  ⟨3140669,3459571⟩,
  ⟨3140624,3459531⟩,
  ⟨3140578,3459491⟩,
  ⟨3140532,3459452⟩,
  ⟨3140486,3459412⟩,
  ⟨3140441,3459372⟩,
  ⟨3140395,3459332⟩,
  ⟨3140349,3459292⟩,
  ⟨3140303,3459252⟩,
  ⟨3140258,3459212⟩,
  ⟨3140212,3459172⟩,
  ⟨3140166,3459133⟩,
  ⟨3140120,3459093⟩,
  ⟨3140075,3459053⟩,
  ⟨3140029,3459013⟩,
  ⟨3139983,3458973⟩,
  ⟨3139937,3458933⟩,
  ⟨3139892,3458894⟩,
  ⟨3139846,3458854⟩,
  ⟨3139800,3458814⟩,
  ⟨3139754,3458774⟩,
  ⟨3139709,3458734⟩,
  ⟨3139663,3458694⟩,
  ⟨3139617,3458655⟩,
  ⟨3139571,3458615⟩,
  ⟨3139526,3458575⟩,
  ⟨3139480,3458535⟩,
  ⟨3139434,3458495⟩,
  ⟨3139389,3458455⟩,
  ⟨3139343,3458416⟩,
  ⟨3139297,3458376⟩
]

theorem screenA121100Block13504_13536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13504 screenA121100Boundary13536 screenA121100Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13504 screenA121100Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13536_13568 : List CellEndpoint := [
  ⟨3139251,3458336⟩,
  ⟨3139206,3458296⟩,
  ⟨3139160,3458256⟩,
  ⟨3139114,3458217⟩,
  ⟨3139069,3458177⟩,
  ⟨3139023,3458137⟩,
  ⟨3138977,3458097⟩,
  ⟨3138932,3458057⟩,
  ⟨3138886,3458018⟩,
  ⟨3138840,3457978⟩,
  ⟨3138795,3457938⟩,
  ⟨3138749,3457898⟩,
  ⟨3138703,3457859⟩,
  ⟨3138658,3457819⟩,
  ⟨3138612,3457779⟩,
  ⟨3138566,3457739⟩,
  ⟨3138521,3457700⟩,
  ⟨3138475,3457660⟩,
  ⟨3138429,3457620⟩,
  ⟨3138384,3457580⟩,
  ⟨3138338,3457540⟩,
  ⟨3138292,3457501⟩,
  ⟨3138247,3457461⟩,
  ⟨3138201,3457421⟩,
  ⟨3138155,3457381⟩,
  ⟨3138110,3457342⟩,
  ⟨3138064,3457302⟩,
  ⟨3138018,3457262⟩,
  ⟨3137973,3457223⟩,
  ⟨3137927,3457183⟩,
  ⟨3137881,3457143⟩,
  ⟨3137836,3457103⟩
]

theorem screenA121100Block13536_13568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13536 screenA121100Boundary13568 screenA121100Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13536 screenA121100Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13568_13600 : List CellEndpoint := [
  ⟨3137790,3457064⟩,
  ⟨3137745,3457024⟩,
  ⟨3137699,3456984⟩,
  ⟨3137653,3456944⟩,
  ⟨3137608,3456905⟩,
  ⟨3137562,3456865⟩,
  ⟨3137516,3456825⟩,
  ⟨3137471,3456786⟩,
  ⟨3137425,3456746⟩,
  ⟨3137380,3456706⟩,
  ⟨3137334,3456667⟩,
  ⟨3137288,3456627⟩,
  ⟨3137243,3456587⟩,
  ⟨3137197,3456547⟩,
  ⟨3137152,3456508⟩,
  ⟨3137106,3456468⟩,
  ⟨3137060,3456428⟩,
  ⟨3137015,3456389⟩,
  ⟨3136969,3456349⟩,
  ⟨3136924,3456309⟩,
  ⟨3136878,3456270⟩,
  ⟨3136832,3456230⟩,
  ⟨3136787,3456190⟩,
  ⟨3136741,3456151⟩,
  ⟨3136696,3456111⟩,
  ⟨3136650,3456071⟩,
  ⟨3136605,3456032⟩,
  ⟨3136559,3455992⟩,
  ⟨3136513,3455952⟩,
  ⟨3136468,3455913⟩,
  ⟨3136422,3455873⟩,
  ⟨3136377,3455833⟩
]

theorem screenA121100Block13568_13600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13568 screenA121100Boundary13600 screenA121100Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13568 screenA121100Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13600_13632 : List CellEndpoint := [
  ⟨3136331,3455794⟩,
  ⟨3136286,3455754⟩,
  ⟨3136240,3455715⟩,
  ⟨3136195,3455675⟩,
  ⟨3136149,3455635⟩,
  ⟨3136103,3455596⟩,
  ⟨3136058,3455556⟩,
  ⟨3136012,3455516⟩,
  ⟨3135967,3455477⟩,
  ⟨3135921,3455437⟩,
  ⟨3135876,3455398⟩,
  ⟨3135830,3455358⟩,
  ⟨3135785,3455318⟩,
  ⟨3135739,3455279⟩,
  ⟨3135694,3455239⟩,
  ⟨3135648,3455199⟩,
  ⟨3135603,3455160⟩,
  ⟨3135557,3455120⟩,
  ⟨3135512,3455081⟩,
  ⟨3135466,3455041⟩,
  ⟨3135421,3455001⟩,
  ⟨3135375,3454962⟩,
  ⟨3135330,3454922⟩,
  ⟨3135284,3454883⟩,
  ⟨3135239,3454843⟩,
  ⟨3135193,3454804⟩,
  ⟨3135148,3454764⟩,
  ⟨3135102,3454724⟩,
  ⟨3135057,3454685⟩,
  ⟨3135011,3454645⟩,
  ⟨3134966,3454606⟩,
  ⟨3134920,3454566⟩
]

theorem screenA121100Block13600_13632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13600 screenA121100Boundary13632 screenA121100Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13600 screenA121100Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13632_13664 : List CellEndpoint := [
  ⟨3134875,3454527⟩,
  ⟨3134829,3454487⟩,
  ⟨3134784,3454447⟩,
  ⟨3134738,3454408⟩,
  ⟨3134693,3454368⟩,
  ⟨3134647,3454329⟩,
  ⟨3134602,3454289⟩,
  ⟨3134557,3454250⟩,
  ⟨3134511,3454210⟩,
  ⟨3134466,3454171⟩,
  ⟨3134420,3454131⟩,
  ⟨3134375,3454092⟩,
  ⟨3134329,3454052⟩,
  ⟨3134284,3454012⟩,
  ⟨3134238,3453973⟩,
  ⟨3134193,3453933⟩,
  ⟨3134148,3453894⟩,
  ⟨3134102,3453854⟩,
  ⟨3134057,3453815⟩,
  ⟨3134011,3453775⟩,
  ⟨3133966,3453736⟩,
  ⟨3133920,3453696⟩,
  ⟨3133875,3453657⟩,
  ⟨3133830,3453617⟩,
  ⟨3133784,3453578⟩,
  ⟨3133739,3453538⟩,
  ⟨3133693,3453499⟩,
  ⟨3133648,3453459⟩,
  ⟨3133602,3453420⟩,
  ⟨3133557,3453380⟩,
  ⟨3133512,3453341⟩,
  ⟨3133466,3453301⟩
]

theorem screenA121100Block13632_13664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13632 screenA121100Boundary13664 screenA121100Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13632 screenA121100Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13664_13696 : List CellEndpoint := [
  ⟨3133421,3453262⟩,
  ⟨3133375,3453222⟩,
  ⟨3133330,3453183⟩,
  ⟨3133285,3453143⟩,
  ⟨3133239,3453104⟩,
  ⟨3133194,3453065⟩,
  ⟨3133149,3453025⟩,
  ⟨3133103,3452986⟩,
  ⟨3133058,3452946⟩,
  ⟨3133012,3452907⟩,
  ⟨3132967,3452867⟩,
  ⟨3132922,3452828⟩,
  ⟨3132876,3452788⟩,
  ⟨3132831,3452749⟩,
  ⟨3132786,3452709⟩,
  ⟨3132740,3452670⟩,
  ⟨3132695,3452631⟩,
  ⟨3132649,3452591⟩,
  ⟨3132604,3452552⟩,
  ⟨3132559,3452512⟩,
  ⟨3132513,3452473⟩,
  ⟨3132468,3452433⟩,
  ⟨3132423,3452394⟩,
  ⟨3132377,3452354⟩,
  ⟨3132332,3452315⟩,
  ⟨3132287,3452276⟩,
  ⟨3132241,3452236⟩,
  ⟨3132196,3452197⟩,
  ⟨3132151,3452157⟩,
  ⟨3132105,3452118⟩,
  ⟨3132060,3452079⟩,
  ⟨3132015,3452039⟩
]

theorem screenA121100Block13664_13696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13664 screenA121100Boundary13696 screenA121100Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13664 screenA121100Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13696_13728 : List CellEndpoint := [
  ⟨3131969,3452000⟩,
  ⟨3131924,3451960⟩,
  ⟨3131879,3451921⟩,
  ⟨3131833,3451882⟩,
  ⟨3131788,3451842⟩,
  ⟨3131743,3451803⟩,
  ⟨3131698,3451763⟩,
  ⟨3131652,3451724⟩,
  ⟨3131607,3451685⟩,
  ⟨3131562,3451645⟩,
  ⟨3131516,3451606⟩,
  ⟨3131471,3451567⟩,
  ⟨3131426,3451527⟩,
  ⟨3131380,3451488⟩,
  ⟨3131335,3451448⟩,
  ⟨3131290,3451409⟩,
  ⟨3131245,3451370⟩,
  ⟨3131199,3451330⟩,
  ⟨3131154,3451291⟩,
  ⟨3131109,3451252⟩,
  ⟨3131064,3451212⟩,
  ⟨3131018,3451173⟩,
  ⟨3130973,3451134⟩,
  ⟨3130928,3451094⟩,
  ⟨3130882,3451055⟩,
  ⟨3130837,3451016⟩,
  ⟨3130792,3450976⟩,
  ⟨3130747,3450937⟩,
  ⟨3130701,3450898⟩,
  ⟨3130656,3450858⟩,
  ⟨3130611,3450819⟩,
  ⟨3130566,3450780⟩
]

theorem screenA121100Block13696_13728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13696 screenA121100Boundary13728 screenA121100Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13696 screenA121100Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13728_13760 : List CellEndpoint := [
  ⟨3130520,3450740⟩,
  ⟨3130475,3450701⟩,
  ⟨3130430,3450662⟩,
  ⟨3130385,3450622⟩,
  ⟨3130339,3450583⟩,
  ⟨3130294,3450544⟩,
  ⟨3130249,3450504⟩,
  ⟨3130204,3450465⟩,
  ⟨3130159,3450426⟩,
  ⟨3130113,3450386⟩,
  ⟨3130068,3450347⟩,
  ⟨3130023,3450308⟩,
  ⟨3129978,3450269⟩,
  ⟨3129932,3450229⟩,
  ⟨3129887,3450190⟩,
  ⟨3129842,3450151⟩,
  ⟨3129797,3450111⟩,
  ⟨3129752,3450072⟩,
  ⟨3129706,3450033⟩,
  ⟨3129661,3449994⟩,
  ⟨3129616,3449954⟩,
  ⟨3129571,3449915⟩,
  ⟨3129526,3449876⟩,
  ⟨3129480,3449836⟩,
  ⟨3129435,3449797⟩,
  ⟨3129390,3449758⟩,
  ⟨3129345,3449719⟩,
  ⟨3129300,3449679⟩,
  ⟨3129254,3449640⟩,
  ⟨3129209,3449601⟩,
  ⟨3129164,3449562⟩,
  ⟨3129119,3449522⟩
]

theorem screenA121100Block13728_13760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13728 screenA121100Boundary13760 screenA121100Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13728 screenA121100Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13760_13792 : List CellEndpoint := [
  ⟨3129074,3449483⟩,
  ⟨3129029,3449444⟩,
  ⟨3128983,3449405⟩,
  ⟨3128938,3449365⟩,
  ⟨3128893,3449326⟩,
  ⟨3128848,3449287⟩,
  ⟨3128803,3449248⟩,
  ⟨3128758,3449209⟩,
  ⟨3128713,3449169⟩,
  ⟨3128667,3449130⟩,
  ⟨3128622,3449091⟩,
  ⟨3128577,3449052⟩,
  ⟨3128532,3449012⟩,
  ⟨3128487,3448973⟩,
  ⟨3128442,3448934⟩,
  ⟨3128397,3448895⟩,
  ⟨3128351,3448856⟩,
  ⟨3128306,3448816⟩,
  ⟨3128261,3448777⟩,
  ⟨3128216,3448738⟩,
  ⟨3128171,3448699⟩,
  ⟨3128126,3448660⟩,
  ⟨3128081,3448620⟩,
  ⟨3128036,3448581⟩,
  ⟨3127990,3448542⟩,
  ⟨3127945,3448503⟩,
  ⟨3127900,3448464⟩,
  ⟨3127855,3448424⟩,
  ⟨3127810,3448385⟩,
  ⟨3127765,3448346⟩,
  ⟨3127720,3448307⟩,
  ⟨3127675,3448268⟩
]

theorem screenA121100Block13760_13792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13760 screenA121100Boundary13792 screenA121100Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13760 screenA121100Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13792_13824 : List CellEndpoint := [
  ⟨3127630,3448229⟩,
  ⟨3127585,3448189⟩,
  ⟨3127539,3448150⟩,
  ⟨3127494,3448111⟩,
  ⟨3127449,3448072⟩,
  ⟨3127404,3448033⟩,
  ⟨3127359,3447994⟩,
  ⟨3127314,3447955⟩,
  ⟨3127269,3447915⟩,
  ⟨3127224,3447876⟩,
  ⟨3127179,3447837⟩,
  ⟨3127134,3447798⟩,
  ⟨3127089,3447759⟩,
  ⟨3127044,3447720⟩,
  ⟨3126999,3447681⟩,
  ⟨3126953,3447641⟩,
  ⟨3126908,3447602⟩,
  ⟨3126863,3447563⟩,
  ⟨3126818,3447524⟩,
  ⟨3126773,3447485⟩,
  ⟨3126728,3447446⟩,
  ⟨3126683,3447407⟩,
  ⟨3126638,3447368⟩,
  ⟨3126593,3447328⟩,
  ⟨3126548,3447289⟩,
  ⟨3126503,3447250⟩,
  ⟨3126458,3447211⟩,
  ⟨3126413,3447172⟩,
  ⟨3126368,3447133⟩,
  ⟨3126323,3447094⟩,
  ⟨3126278,3447055⟩,
  ⟨3126233,3447016⟩
]

theorem screenA121100Block13792_13824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13792 screenA121100Boundary13824 screenA121100Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13792 screenA121100Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13312_13376 : List CellEndpoint := screenA121100Rows13312_13344++screenA121100Rows13344_13376
theorem screenA121100Block13312_13376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary13376 screenA121100Rows13312_13376 :=
  screenA121100Block13312_13344.append screenA121100Block13344_13376

def screenA121100Rows13376_13440 : List CellEndpoint := screenA121100Rows13376_13408++screenA121100Rows13408_13440
theorem screenA121100Block13376_13440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13376 screenA121100Boundary13440 screenA121100Rows13376_13440 :=
  screenA121100Block13376_13408.append screenA121100Block13408_13440

def screenA121100Rows13312_13440 : List CellEndpoint := screenA121100Rows13312_13376++screenA121100Rows13376_13440
theorem screenA121100Block13312_13440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary13440 screenA121100Rows13312_13440 :=
  screenA121100Block13312_13376.append screenA121100Block13376_13440

def screenA121100Rows13440_13504 : List CellEndpoint := screenA121100Rows13440_13472++screenA121100Rows13472_13504
theorem screenA121100Block13440_13504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13440 screenA121100Boundary13504 screenA121100Rows13440_13504 :=
  screenA121100Block13440_13472.append screenA121100Block13472_13504

def screenA121100Rows13504_13568 : List CellEndpoint := screenA121100Rows13504_13536++screenA121100Rows13536_13568
theorem screenA121100Block13504_13568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13504 screenA121100Boundary13568 screenA121100Rows13504_13568 :=
  screenA121100Block13504_13536.append screenA121100Block13536_13568

def screenA121100Rows13440_13568 : List CellEndpoint := screenA121100Rows13440_13504++screenA121100Rows13504_13568
theorem screenA121100Block13440_13568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13440 screenA121100Boundary13568 screenA121100Rows13440_13568 :=
  screenA121100Block13440_13504.append screenA121100Block13504_13568

def screenA121100Rows13312_13568 : List CellEndpoint := screenA121100Rows13312_13440++screenA121100Rows13440_13568
theorem screenA121100Block13312_13568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary13568 screenA121100Rows13312_13568 :=
  screenA121100Block13312_13440.append screenA121100Block13440_13568

def screenA121100Rows13568_13632 : List CellEndpoint := screenA121100Rows13568_13600++screenA121100Rows13600_13632
theorem screenA121100Block13568_13632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13568 screenA121100Boundary13632 screenA121100Rows13568_13632 :=
  screenA121100Block13568_13600.append screenA121100Block13600_13632

def screenA121100Rows13632_13696 : List CellEndpoint := screenA121100Rows13632_13664++screenA121100Rows13664_13696
theorem screenA121100Block13632_13696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13632 screenA121100Boundary13696 screenA121100Rows13632_13696 :=
  screenA121100Block13632_13664.append screenA121100Block13664_13696

def screenA121100Rows13568_13696 : List CellEndpoint := screenA121100Rows13568_13632++screenA121100Rows13632_13696
theorem screenA121100Block13568_13696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13568 screenA121100Boundary13696 screenA121100Rows13568_13696 :=
  screenA121100Block13568_13632.append screenA121100Block13632_13696

def screenA121100Rows13696_13760 : List CellEndpoint := screenA121100Rows13696_13728++screenA121100Rows13728_13760
theorem screenA121100Block13696_13760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13696 screenA121100Boundary13760 screenA121100Rows13696_13760 :=
  screenA121100Block13696_13728.append screenA121100Block13728_13760

def screenA121100Rows13760_13824 : List CellEndpoint := screenA121100Rows13760_13792++screenA121100Rows13792_13824
theorem screenA121100Block13760_13824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13760 screenA121100Boundary13824 screenA121100Rows13760_13824 :=
  screenA121100Block13760_13792.append screenA121100Block13792_13824

def screenA121100Rows13696_13824 : List CellEndpoint := screenA121100Rows13696_13760++screenA121100Rows13760_13824
theorem screenA121100Block13696_13824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13696 screenA121100Boundary13824 screenA121100Rows13696_13824 :=
  screenA121100Block13696_13760.append screenA121100Block13760_13824

def screenA121100Rows13568_13824 : List CellEndpoint := screenA121100Rows13568_13696++screenA121100Rows13696_13824
theorem screenA121100Block13568_13824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13568 screenA121100Boundary13824 screenA121100Rows13568_13824 :=
  screenA121100Block13568_13696.append screenA121100Block13696_13824

def screenA121100Rows13312_13824 : List CellEndpoint := screenA121100Rows13312_13568++screenA121100Rows13568_13824
theorem screenA121100Block13312_13824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary13824 screenA121100Rows13312_13824 :=
  screenA121100Block13312_13568.append screenA121100Block13568_13824

end V8.RealModel.ScreenGrid
