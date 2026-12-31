import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows13824_13856 : List CellEndpoint := [
  ⟨3222934,3533932⟩,
  ⟨3222891,3533894⟩,
  ⟨3222847,3533856⟩,
  ⟨3222804,3533818⟩,
  ⟨3222760,3533779⟩,
  ⟨3222717,3533741⟩,
  ⟨3222673,3533703⟩,
  ⟨3222630,3533665⟩,
  ⟨3222586,3533626⟩,
  ⟨3222543,3533588⟩,
  ⟨3222499,3533550⟩,
  ⟨3222456,3533512⟩,
  ⟨3222413,3533474⟩,
  ⟨3222369,3533435⟩,
  ⟨3222326,3533397⟩,
  ⟨3222282,3533359⟩,
  ⟨3222239,3533321⟩,
  ⟨3222195,3533282⟩,
  ⟨3222152,3533244⟩,
  ⟨3222108,3533206⟩,
  ⟨3222065,3533168⟩,
  ⟨3222022,3533130⟩,
  ⟨3221978,3533092⟩,
  ⟨3221935,3533053⟩,
  ⟨3221891,3533015⟩,
  ⟨3221848,3532977⟩,
  ⟨3221804,3532939⟩,
  ⟨3221761,3532901⟩,
  ⟨3221718,3532862⟩,
  ⟨3221674,3532824⟩,
  ⟨3221631,3532786⟩,
  ⟨3221587,3532748⟩
]

theorem screenA165100Block13824_13856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13824 screenA165100Boundary13856 screenA165100Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13824 screenA165100Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13856_13888 : List CellEndpoint := [
  ⟨3221544,3532710⟩,
  ⟨3221500,3532672⟩,
  ⟨3221457,3532633⟩,
  ⟨3221414,3532595⟩,
  ⟨3221370,3532557⟩,
  ⟨3221327,3532519⟩,
  ⟨3221283,3532481⟩,
  ⟨3221240,3532443⟩,
  ⟨3221197,3532405⟩,
  ⟨3221153,3532366⟩,
  ⟨3221110,3532328⟩,
  ⟨3221067,3532290⟩,
  ⟨3221023,3532252⟩,
  ⟨3220980,3532214⟩,
  ⟨3220936,3532176⟩,
  ⟨3220893,3532138⟩,
  ⟨3220850,3532099⟩,
  ⟨3220806,3532061⟩,
  ⟨3220763,3532023⟩,
  ⟨3220720,3531985⟩,
  ⟨3220676,3531947⟩,
  ⟨3220633,3531909⟩,
  ⟨3220589,3531871⟩,
  ⟨3220546,3531833⟩,
  ⟨3220503,3531795⟩,
  ⟨3220459,3531756⟩,
  ⟨3220416,3531718⟩,
  ⟨3220373,3531680⟩,
  ⟨3220329,3531642⟩,
  ⟨3220286,3531604⟩,
  ⟨3220243,3531566⟩,
  ⟨3220199,3531528⟩
]

theorem screenA165100Block13856_13888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13856 screenA165100Boundary13888 screenA165100Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13856 screenA165100Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13888_13920 : List CellEndpoint := [
  ⟨3220156,3531490⟩,
  ⟨3220113,3531452⟩,
  ⟨3220069,3531414⟩,
  ⟨3220026,3531376⟩,
  ⟨3219983,3531337⟩,
  ⟨3219939,3531299⟩,
  ⟨3219896,3531261⟩,
  ⟨3219853,3531223⟩,
  ⟨3219809,3531185⟩,
  ⟨3219766,3531147⟩,
  ⟨3219723,3531109⟩,
  ⟨3219679,3531071⟩,
  ⟨3219636,3531033⟩,
  ⟨3219593,3530995⟩,
  ⟨3219549,3530957⟩,
  ⟨3219506,3530919⟩,
  ⟨3219463,3530881⟩,
  ⟨3219420,3530843⟩,
  ⟨3219376,3530805⟩,
  ⟨3219333,3530767⟩,
  ⟨3219290,3530729⟩,
  ⟨3219246,3530690⟩,
  ⟨3219203,3530652⟩,
  ⟨3219160,3530614⟩,
  ⟨3219117,3530576⟩,
  ⟨3219073,3530538⟩,
  ⟨3219030,3530500⟩,
  ⟨3218987,3530462⟩,
  ⟨3218943,3530424⟩,
  ⟨3218900,3530386⟩,
  ⟨3218857,3530348⟩,
  ⟨3218814,3530310⟩
]

theorem screenA165100Block13888_13920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13888 screenA165100Boundary13920 screenA165100Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13888 screenA165100Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13920_13952 : List CellEndpoint := [
  ⟨3218770,3530272⟩,
  ⟨3218727,3530234⟩,
  ⟨3218684,3530196⟩,
  ⟨3218641,3530158⟩,
  ⟨3218597,3530120⟩,
  ⟨3218554,3530082⟩,
  ⟨3218511,3530044⟩,
  ⟨3218468,3530006⟩,
  ⟨3218424,3529968⟩,
  ⟨3218381,3529930⟩,
  ⟨3218338,3529892⟩,
  ⟨3218295,3529854⟩,
  ⟨3218251,3529816⟩,
  ⟨3218208,3529778⟩,
  ⟨3218165,3529740⟩,
  ⟨3218122,3529702⟩,
  ⟨3218079,3529664⟩,
  ⟨3218035,3529626⟩,
  ⟨3217992,3529588⟩,
  ⟨3217949,3529550⟩,
  ⟨3217906,3529512⟩,
  ⟨3217862,3529475⟩,
  ⟨3217819,3529437⟩,
  ⟨3217776,3529399⟩,
  ⟨3217733,3529361⟩,
  ⟨3217690,3529323⟩,
  ⟨3217646,3529285⟩,
  ⟨3217603,3529247⟩,
  ⟨3217560,3529209⟩,
  ⟨3217517,3529171⟩,
  ⟨3217474,3529133⟩,
  ⟨3217430,3529095⟩
]

theorem screenA165100Block13920_13952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13920 screenA165100Boundary13952 screenA165100Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13920 screenA165100Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13952_13984 : List CellEndpoint := [
  ⟨3217387,3529057⟩,
  ⟨3217344,3529019⟩,
  ⟨3217301,3528981⟩,
  ⟨3217258,3528943⟩,
  ⟨3217214,3528905⟩,
  ⟨3217171,3528867⟩,
  ⟨3217128,3528830⟩,
  ⟨3217085,3528792⟩,
  ⟨3217042,3528754⟩,
  ⟨3216999,3528716⟩,
  ⟨3216955,3528678⟩,
  ⟨3216912,3528640⟩,
  ⟨3216869,3528602⟩,
  ⟨3216826,3528564⟩,
  ⟨3216783,3528526⟩,
  ⟨3216740,3528488⟩,
  ⟨3216696,3528450⟩,
  ⟨3216653,3528413⟩,
  ⟨3216610,3528375⟩,
  ⟨3216567,3528337⟩,
  ⟨3216524,3528299⟩,
  ⟨3216481,3528261⟩,
  ⟨3216437,3528223⟩,
  ⟨3216394,3528185⟩,
  ⟨3216351,3528147⟩,
  ⟨3216308,3528109⟩,
  ⟨3216265,3528072⟩,
  ⟨3216222,3528034⟩,
  ⟨3216179,3527996⟩,
  ⟨3216136,3527958⟩,
  ⟨3216092,3527920⟩,
  ⟨3216049,3527882⟩
]

theorem screenA165100Block13952_13984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13952 screenA165100Boundary13984 screenA165100Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13952 screenA165100Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13984_14016 : List CellEndpoint := [
  ⟨3216006,3527844⟩,
  ⟨3215963,3527807⟩,
  ⟨3215920,3527769⟩,
  ⟨3215877,3527731⟩,
  ⟨3215834,3527693⟩,
  ⟨3215791,3527655⟩,
  ⟨3215748,3527617⟩,
  ⟨3215704,3527579⟩,
  ⟨3215661,3527542⟩,
  ⟨3215618,3527504⟩,
  ⟨3215575,3527466⟩,
  ⟨3215532,3527428⟩,
  ⟨3215489,3527390⟩,
  ⟨3215446,3527352⟩,
  ⟨3215403,3527315⟩,
  ⟨3215360,3527277⟩,
  ⟨3215317,3527239⟩,
  ⟨3215273,3527201⟩,
  ⟨3215230,3527163⟩,
  ⟨3215187,3527125⟩,
  ⟨3215144,3527088⟩,
  ⟨3215101,3527050⟩,
  ⟨3215058,3527012⟩,
  ⟨3215015,3526974⟩,
  ⟨3214972,3526936⟩,
  ⟨3214929,3526899⟩,
  ⟨3214886,3526861⟩,
  ⟨3214843,3526823⟩,
  ⟨3214800,3526785⟩,
  ⟨3214757,3526747⟩,
  ⟨3214714,3526710⟩,
  ⟨3214671,3526672⟩
]

theorem screenA165100Block13984_14016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13984 screenA165100Boundary14016 screenA165100Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13984 screenA165100Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14016_14048 : List CellEndpoint := [
  ⟨3214628,3526634⟩,
  ⟨3214584,3526596⟩,
  ⟨3214541,3526559⟩,
  ⟨3214498,3526521⟩,
  ⟨3214455,3526483⟩,
  ⟨3214412,3526445⟩,
  ⟨3214369,3526407⟩,
  ⟨3214326,3526370⟩,
  ⟨3214283,3526332⟩,
  ⟨3214240,3526294⟩,
  ⟨3214197,3526256⟩,
  ⟨3214154,3526219⟩,
  ⟨3214111,3526181⟩,
  ⟨3214068,3526143⟩,
  ⟨3214025,3526105⟩,
  ⟨3213982,3526068⟩,
  ⟨3213939,3526030⟩,
  ⟨3213896,3525992⟩,
  ⟨3213853,3525954⟩,
  ⟨3213810,3525917⟩,
  ⟨3213767,3525879⟩,
  ⟨3213724,3525841⟩,
  ⟨3213681,3525803⟩,
  ⟨3213638,3525766⟩,
  ⟨3213595,3525728⟩,
  ⟨3213552,3525690⟩,
  ⟨3213509,3525652⟩,
  ⟨3213466,3525615⟩,
  ⟨3213423,3525577⟩,
  ⟨3213380,3525539⟩,
  ⟨3213337,3525502⟩,
  ⟨3213294,3525464⟩
]

theorem screenA165100Block14016_14048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14016 screenA165100Boundary14048 screenA165100Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14016 screenA165100Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14048_14080 : List CellEndpoint := [
  ⟨3213251,3525426⟩,
  ⟨3213208,3525388⟩,
  ⟨3213165,3525351⟩,
  ⟨3213122,3525313⟩,
  ⟨3213079,3525275⟩,
  ⟨3213036,3525238⟩,
  ⟨3212994,3525200⟩,
  ⟨3212951,3525162⟩,
  ⟨3212908,3525125⟩,
  ⟨3212865,3525087⟩,
  ⟨3212822,3525049⟩,
  ⟨3212779,3525012⟩,
  ⟨3212736,3524974⟩,
  ⟨3212693,3524936⟩,
  ⟨3212650,3524898⟩,
  ⟨3212607,3524861⟩,
  ⟨3212564,3524823⟩,
  ⟨3212521,3524785⟩,
  ⟨3212478,3524748⟩,
  ⟨3212435,3524710⟩,
  ⟨3212392,3524672⟩,
  ⟨3212349,3524635⟩,
  ⟨3212307,3524597⟩,
  ⟨3212264,3524559⟩,
  ⟨3212221,3524522⟩,
  ⟨3212178,3524484⟩,
  ⟨3212135,3524447⟩,
  ⟨3212092,3524409⟩,
  ⟨3212049,3524371⟩,
  ⟨3212006,3524334⟩,
  ⟨3211963,3524296⟩,
  ⟨3211920,3524258⟩
]

theorem screenA165100Block14048_14080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14048 screenA165100Boundary14080 screenA165100Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14048 screenA165100Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14080_14112 : List CellEndpoint := [
  ⟨3211877,3524221⟩,
  ⟨3211835,3524183⟩,
  ⟨3211792,3524145⟩,
  ⟨3211749,3524108⟩,
  ⟨3211706,3524070⟩,
  ⟨3211663,3524033⟩,
  ⟨3211620,3523995⟩,
  ⟨3211577,3523957⟩,
  ⟨3211534,3523920⟩,
  ⟨3211491,3523882⟩,
  ⟨3211449,3523844⟩,
  ⟨3211406,3523807⟩,
  ⟨3211363,3523769⟩,
  ⟨3211320,3523732⟩,
  ⟨3211277,3523694⟩,
  ⟨3211234,3523656⟩,
  ⟨3211191,3523619⟩,
  ⟨3211148,3523581⟩,
  ⟨3211106,3523544⟩,
  ⟨3211063,3523506⟩,
  ⟨3211020,3523468⟩,
  ⟨3210977,3523431⟩,
  ⟨3210934,3523393⟩,
  ⟨3210891,3523356⟩,
  ⟨3210849,3523318⟩,
  ⟨3210806,3523280⟩,
  ⟨3210763,3523243⟩,
  ⟨3210720,3523205⟩,
  ⟨3210677,3523168⟩,
  ⟨3210634,3523130⟩,
  ⟨3210591,3523093⟩,
  ⟨3210549,3523055⟩
]

theorem screenA165100Block14080_14112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14080 screenA165100Boundary14112 screenA165100Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14080 screenA165100Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14112_14144 : List CellEndpoint := [
  ⟨3210506,3523018⟩,
  ⟨3210463,3522980⟩,
  ⟨3210420,3522942⟩,
  ⟨3210377,3522905⟩,
  ⟨3210334,3522867⟩,
  ⟨3210292,3522830⟩,
  ⟨3210249,3522792⟩,
  ⟨3210206,3522755⟩,
  ⟨3210163,3522717⟩,
  ⟨3210120,3522680⟩,
  ⟨3210078,3522642⟩,
  ⟨3210035,3522604⟩,
  ⟨3209992,3522567⟩,
  ⟨3209949,3522529⟩,
  ⟨3209906,3522492⟩,
  ⟨3209864,3522454⟩,
  ⟨3209821,3522417⟩,
  ⟨3209778,3522379⟩,
  ⟨3209735,3522342⟩,
  ⟨3209692,3522304⟩,
  ⟨3209650,3522267⟩,
  ⟨3209607,3522229⟩,
  ⟨3209564,3522192⟩,
  ⟨3209521,3522154⟩,
  ⟨3209478,3522117⟩,
  ⟨3209436,3522079⟩,
  ⟨3209393,3522042⟩,
  ⟨3209350,3522004⟩,
  ⟨3209307,3521967⟩,
  ⟨3209265,3521929⟩,
  ⟨3209222,3521892⟩,
  ⟨3209179,3521854⟩
]

theorem screenA165100Block14112_14144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14112 screenA165100Boundary14144 screenA165100Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14112 screenA165100Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14144_14176 : List CellEndpoint := [
  ⟨3209136,3521817⟩,
  ⟨3209094,3521779⟩,
  ⟨3209051,3521742⟩,
  ⟨3209008,3521704⟩,
  ⟨3208965,3521667⟩,
  ⟨3208923,3521629⟩,
  ⟨3208880,3521592⟩,
  ⟨3208837,3521554⟩,
  ⟨3208794,3521517⟩,
  ⟨3208752,3521479⟩,
  ⟨3208709,3521442⟩,
  ⟨3208666,3521404⟩,
  ⟨3208623,3521367⟩,
  ⟨3208581,3521330⟩,
  ⟨3208538,3521292⟩,
  ⟨3208495,3521255⟩,
  ⟨3208452,3521217⟩,
  ⟨3208410,3521180⟩,
  ⟨3208367,3521142⟩,
  ⟨3208324,3521105⟩,
  ⟨3208282,3521067⟩,
  ⟨3208239,3521030⟩,
  ⟨3208196,3520993⟩,
  ⟨3208153,3520955⟩,
  ⟨3208111,3520918⟩,
  ⟨3208068,3520880⟩,
  ⟨3208025,3520843⟩,
  ⟨3207983,3520805⟩,
  ⟨3207940,3520768⟩,
  ⟨3207897,3520731⟩,
  ⟨3207855,3520693⟩,
  ⟨3207812,3520656⟩
]

theorem screenA165100Block14144_14176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14144 screenA165100Boundary14176 screenA165100Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14144 screenA165100Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14176_14208 : List CellEndpoint := [
  ⟨3207769,3520618⟩,
  ⟨3207726,3520581⟩,
  ⟨3207684,3520543⟩,
  ⟨3207641,3520506⟩,
  ⟨3207598,3520469⟩,
  ⟨3207556,3520431⟩,
  ⟨3207513,3520394⟩,
  ⟨3207470,3520356⟩,
  ⟨3207428,3520319⟩,
  ⟨3207385,3520282⟩,
  ⟨3207342,3520244⟩,
  ⟨3207300,3520207⟩,
  ⟨3207257,3520169⟩,
  ⟨3207214,3520132⟩,
  ⟨3207172,3520095⟩,
  ⟨3207129,3520057⟩,
  ⟨3207086,3520020⟩,
  ⟨3207044,3519983⟩,
  ⟨3207001,3519945⟩,
  ⟨3206959,3519908⟩,
  ⟨3206916,3519870⟩,
  ⟨3206873,3519833⟩,
  ⟨3206831,3519796⟩,
  ⟨3206788,3519758⟩,
  ⟨3206745,3519721⟩,
  ⟨3206703,3519684⟩,
  ⟨3206660,3519646⟩,
  ⟨3206617,3519609⟩,
  ⟨3206575,3519572⟩,
  ⟨3206532,3519534⟩,
  ⟨3206490,3519497⟩,
  ⟨3206447,3519460⟩
]

theorem screenA165100Block14176_14208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14176 screenA165100Boundary14208 screenA165100Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14176 screenA165100Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14208_14240 : List CellEndpoint := [
  ⟨3206404,3519422⟩,
  ⟨3206362,3519385⟩,
  ⟨3206319,3519348⟩,
  ⟨3206277,3519310⟩,
  ⟨3206234,3519273⟩,
  ⟨3206191,3519236⟩,
  ⟨3206149,3519198⟩,
  ⟨3206106,3519161⟩,
  ⟨3206064,3519124⟩,
  ⟨3206021,3519086⟩,
  ⟨3205978,3519049⟩,
  ⟨3205936,3519012⟩,
  ⟨3205893,3518974⟩,
  ⟨3205851,3518937⟩,
  ⟨3205808,3518900⟩,
  ⟨3205765,3518862⟩,
  ⟨3205723,3518825⟩,
  ⟨3205680,3518788⟩,
  ⟨3205638,3518750⟩,
  ⟨3205595,3518713⟩,
  ⟨3205553,3518676⟩,
  ⟨3205510,3518639⟩,
  ⟨3205467,3518601⟩,
  ⟨3205425,3518564⟩,
  ⟨3205382,3518527⟩,
  ⟨3205340,3518489⟩,
  ⟨3205297,3518452⟩,
  ⟨3205255,3518415⟩,
  ⟨3205212,3518378⟩,
  ⟨3205169,3518340⟩,
  ⟨3205127,3518303⟩,
  ⟨3205084,3518266⟩
]

theorem screenA165100Block14208_14240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14208 screenA165100Boundary14240 screenA165100Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14208 screenA165100Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14240_14272 : List CellEndpoint := [
  ⟨3205042,3518228⟩,
  ⟨3204999,3518191⟩,
  ⟨3204957,3518154⟩,
  ⟨3204914,3518117⟩,
  ⟨3204872,3518079⟩,
  ⟨3204829,3518042⟩,
  ⟨3204787,3518005⟩,
  ⟨3204744,3517968⟩,
  ⟨3204702,3517930⟩,
  ⟨3204659,3517893⟩,
  ⟨3204616,3517856⟩,
  ⟨3204574,3517819⟩,
  ⟨3204531,3517781⟩,
  ⟨3204489,3517744⟩,
  ⟨3204446,3517707⟩,
  ⟨3204404,3517670⟩,
  ⟨3204361,3517632⟩,
  ⟨3204319,3517595⟩,
  ⟨3204276,3517558⟩,
  ⟨3204234,3517521⟩,
  ⟨3204191,3517484⟩,
  ⟨3204149,3517446⟩,
  ⟨3204106,3517409⟩,
  ⟨3204064,3517372⟩,
  ⟨3204021,3517335⟩,
  ⟨3203979,3517297⟩,
  ⟨3203936,3517260⟩,
  ⟨3203894,3517223⟩,
  ⟨3203851,3517186⟩,
  ⟨3203809,3517149⟩,
  ⟨3203766,3517111⟩,
  ⟨3203724,3517074⟩
]

theorem screenA165100Block14240_14272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14240 screenA165100Boundary14272 screenA165100Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14240 screenA165100Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14272_14304 : List CellEndpoint := [
  ⟨3203681,3517037⟩,
  ⟨3203639,3517000⟩,
  ⟨3203597,3516963⟩,
  ⟨3203554,3516925⟩,
  ⟨3203512,3516888⟩,
  ⟨3203469,3516851⟩,
  ⟨3203427,3516814⟩,
  ⟨3203384,3516777⟩,
  ⟨3203342,3516740⟩,
  ⟨3203299,3516702⟩,
  ⟨3203257,3516665⟩,
  ⟨3203214,3516628⟩,
  ⟨3203172,3516591⟩,
  ⟨3203129,3516554⟩,
  ⟨3203087,3516516⟩,
  ⟨3203045,3516479⟩,
  ⟨3203002,3516442⟩,
  ⟨3202960,3516405⟩,
  ⟨3202917,3516368⟩,
  ⟨3202875,3516331⟩,
  ⟨3202832,3516294⟩,
  ⟨3202790,3516256⟩,
  ⟨3202748,3516219⟩,
  ⟨3202705,3516182⟩,
  ⟨3202663,3516145⟩,
  ⟨3202620,3516108⟩,
  ⟨3202578,3516071⟩,
  ⟨3202535,3516034⟩,
  ⟨3202493,3515996⟩,
  ⟨3202451,3515959⟩,
  ⟨3202408,3515922⟩,
  ⟨3202366,3515885⟩
]

theorem screenA165100Block14272_14304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14272 screenA165100Boundary14304 screenA165100Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14272 screenA165100Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14304_14336 : List CellEndpoint := [
  ⟨3202323,3515848⟩,
  ⟨3202281,3515811⟩,
  ⟨3202239,3515774⟩,
  ⟨3202196,3515737⟩,
  ⟨3202154,3515699⟩,
  ⟨3202111,3515662⟩,
  ⟨3202069,3515625⟩,
  ⟨3202027,3515588⟩,
  ⟨3201984,3515551⟩,
  ⟨3201942,3515514⟩,
  ⟨3201899,3515477⟩,
  ⟨3201857,3515440⟩,
  ⟨3201815,3515403⟩,
  ⟨3201772,3515365⟩,
  ⟨3201730,3515328⟩,
  ⟨3201688,3515291⟩,
  ⟨3201645,3515254⟩,
  ⟨3201603,3515217⟩,
  ⟨3201560,3515180⟩,
  ⟨3201518,3515143⟩,
  ⟨3201476,3515106⟩,
  ⟨3201433,3515069⟩,
  ⟨3201391,3515032⟩,
  ⟨3201349,3514995⟩,
  ⟨3201306,3514958⟩,
  ⟨3201264,3514920⟩,
  ⟨3201222,3514883⟩,
  ⟨3201179,3514846⟩,
  ⟨3201137,3514809⟩,
  ⟨3201095,3514772⟩,
  ⟨3201052,3514735⟩,
  ⟨3201010,3514698⟩
]

theorem screenA165100Block14304_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14304 screenA165100Boundary14336 screenA165100Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14304 screenA165100Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13824_13888 : List CellEndpoint := screenA165100Rows13824_13856++screenA165100Rows13856_13888
theorem screenA165100Block13824_13888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13824 screenA165100Boundary13888 screenA165100Rows13824_13888 :=
  screenA165100Block13824_13856.append screenA165100Block13856_13888

def screenA165100Rows13888_13952 : List CellEndpoint := screenA165100Rows13888_13920++screenA165100Rows13920_13952
theorem screenA165100Block13888_13952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13888 screenA165100Boundary13952 screenA165100Rows13888_13952 :=
  screenA165100Block13888_13920.append screenA165100Block13920_13952

def screenA165100Rows13824_13952 : List CellEndpoint := screenA165100Rows13824_13888++screenA165100Rows13888_13952
theorem screenA165100Block13824_13952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13824 screenA165100Boundary13952 screenA165100Rows13824_13952 :=
  screenA165100Block13824_13888.append screenA165100Block13888_13952

def screenA165100Rows13952_14016 : List CellEndpoint := screenA165100Rows13952_13984++screenA165100Rows13984_14016
theorem screenA165100Block13952_14016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13952 screenA165100Boundary14016 screenA165100Rows13952_14016 :=
  screenA165100Block13952_13984.append screenA165100Block13984_14016

def screenA165100Rows14016_14080 : List CellEndpoint := screenA165100Rows14016_14048++screenA165100Rows14048_14080
theorem screenA165100Block14016_14080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14016 screenA165100Boundary14080 screenA165100Rows14016_14080 :=
  screenA165100Block14016_14048.append screenA165100Block14048_14080

def screenA165100Rows13952_14080 : List CellEndpoint := screenA165100Rows13952_14016++screenA165100Rows14016_14080
theorem screenA165100Block13952_14080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13952 screenA165100Boundary14080 screenA165100Rows13952_14080 :=
  screenA165100Block13952_14016.append screenA165100Block14016_14080

def screenA165100Rows13824_14080 : List CellEndpoint := screenA165100Rows13824_13952++screenA165100Rows13952_14080
theorem screenA165100Block13824_14080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13824 screenA165100Boundary14080 screenA165100Rows13824_14080 :=
  screenA165100Block13824_13952.append screenA165100Block13952_14080

def screenA165100Rows14080_14144 : List CellEndpoint := screenA165100Rows14080_14112++screenA165100Rows14112_14144
theorem screenA165100Block14080_14144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14080 screenA165100Boundary14144 screenA165100Rows14080_14144 :=
  screenA165100Block14080_14112.append screenA165100Block14112_14144

def screenA165100Rows14144_14208 : List CellEndpoint := screenA165100Rows14144_14176++screenA165100Rows14176_14208
theorem screenA165100Block14144_14208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14144 screenA165100Boundary14208 screenA165100Rows14144_14208 :=
  screenA165100Block14144_14176.append screenA165100Block14176_14208

def screenA165100Rows14080_14208 : List CellEndpoint := screenA165100Rows14080_14144++screenA165100Rows14144_14208
theorem screenA165100Block14080_14208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14080 screenA165100Boundary14208 screenA165100Rows14080_14208 :=
  screenA165100Block14080_14144.append screenA165100Block14144_14208

def screenA165100Rows14208_14272 : List CellEndpoint := screenA165100Rows14208_14240++screenA165100Rows14240_14272
theorem screenA165100Block14208_14272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14208 screenA165100Boundary14272 screenA165100Rows14208_14272 :=
  screenA165100Block14208_14240.append screenA165100Block14240_14272

def screenA165100Rows14272_14336 : List CellEndpoint := screenA165100Rows14272_14304++screenA165100Rows14304_14336
theorem screenA165100Block14272_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14272 screenA165100Boundary14336 screenA165100Rows14272_14336 :=
  screenA165100Block14272_14304.append screenA165100Block14304_14336

def screenA165100Rows14208_14336 : List CellEndpoint := screenA165100Rows14208_14272++screenA165100Rows14272_14336
theorem screenA165100Block14208_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14208 screenA165100Boundary14336 screenA165100Rows14208_14336 :=
  screenA165100Block14208_14272.append screenA165100Block14272_14336

def screenA165100Rows14080_14336 : List CellEndpoint := screenA165100Rows14080_14208++screenA165100Rows14208_14336
theorem screenA165100Block14080_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14080 screenA165100Boundary14336 screenA165100Rows14080_14336 :=
  screenA165100Block14080_14208.append screenA165100Block14208_14336

def screenA165100Rows13824_14336 : List CellEndpoint := screenA165100Rows13824_14080++screenA165100Rows14080_14336
theorem screenA165100Block13824_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13824 screenA165100Boundary14336 screenA165100Rows13824_14336 :=
  screenA165100Block13824_14080.append screenA165100Block14080_14336

end V8.RealModel.ScreenGrid
