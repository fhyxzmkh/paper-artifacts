import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows12800_12832 : List CellEndpoint := [
  ⟨3268743,3574411⟩,
  ⟨3268697,3574370⟩,
  ⟨3268651,3574329⟩,
  ⟨3268605,3574289⟩,
  ⟨3268559,3574248⟩,
  ⟨3268513,3574207⟩,
  ⟨3268467,3574166⟩,
  ⟨3268421,3574125⟩,
  ⟨3268375,3574084⟩,
  ⟨3268329,3574043⟩,
  ⟨3268283,3574003⟩,
  ⟨3268237,3573962⟩,
  ⟨3268191,3573921⟩,
  ⟨3268145,3573880⟩,
  ⟨3268099,3573839⟩,
  ⟨3268053,3573798⟩,
  ⟨3268007,3573757⟩,
  ⟨3267961,3573717⟩,
  ⟨3267915,3573676⟩,
  ⟨3267869,3573635⟩,
  ⟨3267823,3573594⟩,
  ⟨3267777,3573553⟩,
  ⟨3267731,3573512⟩,
  ⟨3267685,3573472⟩,
  ⟨3267639,3573431⟩,
  ⟨3267593,3573390⟩,
  ⟨3267547,3573349⟩,
  ⟨3267501,3573308⟩,
  ⟨3267455,3573268⟩,
  ⟨3267409,3573227⟩,
  ⟨3267363,3573186⟩,
  ⟨3267317,3573145⟩
]

theorem screenA165100Block12800_12832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12800 screenA165100Boundary12832 screenA165100Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12800 screenA165100Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12832_12864 : List CellEndpoint := [
  ⟨3267271,3573104⟩,
  ⟨3267225,3573064⟩,
  ⟨3267179,3573023⟩,
  ⟨3267133,3572982⟩,
  ⟨3267087,3572941⟩,
  ⟨3267041,3572900⟩,
  ⟨3266995,3572860⟩,
  ⟨3266949,3572819⟩,
  ⟨3266903,3572778⟩,
  ⟨3266857,3572737⟩,
  ⟨3266812,3572697⟩,
  ⟨3266766,3572656⟩,
  ⟨3266720,3572615⟩,
  ⟨3266674,3572574⟩,
  ⟨3266628,3572533⟩,
  ⟨3266582,3572493⟩,
  ⟨3266536,3572452⟩,
  ⟨3266490,3572411⟩,
  ⟨3266444,3572370⟩,
  ⟨3266398,3572330⟩,
  ⟨3266352,3572289⟩,
  ⟨3266306,3572248⟩,
  ⟨3266260,3572207⟩,
  ⟨3266215,3572167⟩,
  ⟨3266169,3572126⟩,
  ⟨3266123,3572085⟩,
  ⟨3266077,3572045⟩,
  ⟨3266031,3572004⟩,
  ⟨3265985,3571963⟩,
  ⟨3265939,3571922⟩,
  ⟨3265893,3571882⟩,
  ⟨3265847,3571841⟩
]

theorem screenA165100Block12832_12864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12832 screenA165100Boundary12864 screenA165100Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12832 screenA165100Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12864_12896 : List CellEndpoint := [
  ⟨3265802,3571800⟩,
  ⟨3265756,3571760⟩,
  ⟨3265710,3571719⟩,
  ⟨3265664,3571678⟩,
  ⟨3265618,3571637⟩,
  ⟨3265572,3571597⟩,
  ⟨3265526,3571556⟩,
  ⟨3265480,3571515⟩,
  ⟨3265435,3571475⟩,
  ⟨3265389,3571434⟩,
  ⟨3265343,3571393⟩,
  ⟨3265297,3571353⟩,
  ⟨3265251,3571312⟩,
  ⟨3265205,3571271⟩,
  ⟨3265159,3571231⟩,
  ⟨3265114,3571190⟩,
  ⟨3265068,3571149⟩,
  ⟨3265022,3571109⟩,
  ⟨3264976,3571068⟩,
  ⟨3264930,3571027⟩,
  ⟨3264884,3570987⟩,
  ⟨3264839,3570946⟩,
  ⟨3264793,3570905⟩,
  ⟨3264747,3570865⟩,
  ⟨3264701,3570824⟩,
  ⟨3264655,3570783⟩,
  ⟨3264610,3570743⟩,
  ⟨3264564,3570702⟩,
  ⟨3264518,3570661⟩,
  ⟨3264472,3570621⟩,
  ⟨3264426,3570580⟩,
  ⟨3264380,3570540⟩
]

theorem screenA165100Block12864_12896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12864 screenA165100Boundary12896 screenA165100Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12864 screenA165100Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12896_12928 : List CellEndpoint := [
  ⟨3264335,3570499⟩,
  ⟨3264289,3570458⟩,
  ⟨3264243,3570418⟩,
  ⟨3264197,3570377⟩,
  ⟨3264152,3570337⟩,
  ⟨3264106,3570296⟩,
  ⟨3264060,3570255⟩,
  ⟨3264014,3570215⟩,
  ⟨3263968,3570174⟩,
  ⟨3263923,3570134⟩,
  ⟨3263877,3570093⟩,
  ⟨3263831,3570052⟩,
  ⟨3263785,3570012⟩,
  ⟨3263740,3569971⟩,
  ⟨3263694,3569931⟩,
  ⟨3263648,3569890⟩,
  ⟨3263602,3569849⟩,
  ⟨3263557,3569809⟩,
  ⟨3263511,3569768⟩,
  ⟨3263465,3569728⟩,
  ⟨3263419,3569687⟩,
  ⟨3263374,3569647⟩,
  ⟨3263328,3569606⟩,
  ⟨3263282,3569565⟩,
  ⟨3263236,3569525⟩,
  ⟨3263191,3569484⟩,
  ⟨3263145,3569444⟩,
  ⟨3263099,3569403⟩,
  ⟨3263054,3569363⟩,
  ⟨3263008,3569322⟩,
  ⟨3262962,3569282⟩,
  ⟨3262916,3569241⟩
]

theorem screenA165100Block12896_12928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12896 screenA165100Boundary12928 screenA165100Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12896 screenA165100Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12928_12960 : List CellEndpoint := [
  ⟨3262871,3569201⟩,
  ⟨3262825,3569160⟩,
  ⟨3262779,3569119⟩,
  ⟨3262734,3569079⟩,
  ⟨3262688,3569038⟩,
  ⟨3262642,3568998⟩,
  ⟨3262597,3568957⟩,
  ⟨3262551,3568917⟩,
  ⟨3262505,3568876⟩,
  ⟨3262459,3568836⟩,
  ⟨3262414,3568795⟩,
  ⟨3262368,3568755⟩,
  ⟨3262322,3568714⟩,
  ⟨3262277,3568674⟩,
  ⟨3262231,3568633⟩,
  ⟨3262185,3568593⟩,
  ⟨3262140,3568552⟩,
  ⟨3262094,3568512⟩,
  ⟨3262048,3568471⟩,
  ⟨3262003,3568431⟩,
  ⟨3261957,3568390⟩,
  ⟨3261911,3568350⟩,
  ⟨3261866,3568309⟩,
  ⟨3261820,3568269⟩,
  ⟨3261775,3568229⟩,
  ⟨3261729,3568188⟩,
  ⟨3261683,3568148⟩,
  ⟨3261638,3568107⟩,
  ⟨3261592,3568067⟩,
  ⟨3261546,3568026⟩,
  ⟨3261501,3567986⟩,
  ⟨3261455,3567945⟩
]

theorem screenA165100Block12928_12960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12928 screenA165100Boundary12960 screenA165100Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12928 screenA165100Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12960_12992 : List CellEndpoint := [
  ⟨3261410,3567905⟩,
  ⟨3261364,3567864⟩,
  ⟨3261318,3567824⟩,
  ⟨3261273,3567784⟩,
  ⟨3261227,3567743⟩,
  ⟨3261181,3567703⟩,
  ⟨3261136,3567662⟩,
  ⟨3261090,3567622⟩,
  ⟨3261045,3567581⟩,
  ⟨3260999,3567541⟩,
  ⟨3260953,3567501⟩,
  ⟨3260908,3567460⟩,
  ⟨3260862,3567420⟩,
  ⟨3260817,3567379⟩,
  ⟨3260771,3567339⟩,
  ⟨3260725,3567298⟩,
  ⟨3260680,3567258⟩,
  ⟨3260634,3567218⟩,
  ⟨3260589,3567177⟩,
  ⟨3260543,3567137⟩,
  ⟨3260498,3567096⟩,
  ⟨3260452,3567056⟩,
  ⟨3260406,3567016⟩,
  ⟨3260361,3566975⟩,
  ⟨3260315,3566935⟩,
  ⟨3260270,3566895⟩,
  ⟨3260224,3566854⟩,
  ⟨3260179,3566814⟩,
  ⟨3260133,3566773⟩,
  ⟨3260088,3566733⟩,
  ⟨3260042,3566693⟩,
  ⟨3259996,3566652⟩
]

theorem screenA165100Block12960_12992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12960 screenA165100Boundary12992 screenA165100Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12960 screenA165100Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12992_13024 : List CellEndpoint := [
  ⟨3259951,3566612⟩,
  ⟨3259905,3566572⟩,
  ⟨3259860,3566531⟩,
  ⟨3259814,3566491⟩,
  ⟨3259769,3566451⟩,
  ⟨3259723,3566410⟩,
  ⟨3259678,3566370⟩,
  ⟨3259632,3566330⟩,
  ⟨3259587,3566289⟩,
  ⟨3259541,3566249⟩,
  ⟨3259496,3566209⟩,
  ⟨3259450,3566168⟩,
  ⟨3259405,3566128⟩,
  ⟨3259359,3566088⟩,
  ⟨3259314,3566047⟩,
  ⟨3259268,3566007⟩,
  ⟨3259223,3565967⟩,
  ⟨3259177,3565926⟩,
  ⟨3259132,3565886⟩,
  ⟨3259086,3565846⟩,
  ⟨3259041,3565805⟩,
  ⟨3258995,3565765⟩,
  ⟨3258950,3565725⟩,
  ⟨3258904,3565684⟩,
  ⟨3258859,3565644⟩,
  ⟨3258813,3565604⟩,
  ⟨3258768,3565564⟩,
  ⟨3258722,3565523⟩,
  ⟨3258677,3565483⟩,
  ⟨3258631,3565443⟩,
  ⟨3258586,3565402⟩,
  ⟨3258540,3565362⟩
]

theorem screenA165100Block12992_13024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12992 screenA165100Boundary13024 screenA165100Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12992 screenA165100Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13024_13056 : List CellEndpoint := [
  ⟨3258495,3565322⟩,
  ⟨3258450,3565282⟩,
  ⟨3258404,3565241⟩,
  ⟨3258359,3565201⟩,
  ⟨3258313,3565161⟩,
  ⟨3258268,3565121⟩,
  ⟨3258222,3565080⟩,
  ⟨3258177,3565040⟩,
  ⟨3258131,3565000⟩,
  ⟨3258086,3564960⟩,
  ⟨3258041,3564919⟩,
  ⟨3257995,3564879⟩,
  ⟨3257950,3564839⟩,
  ⟨3257904,3564799⟩,
  ⟨3257859,3564758⟩,
  ⟨3257813,3564718⟩,
  ⟨3257768,3564678⟩,
  ⟨3257723,3564638⟩,
  ⟨3257677,3564597⟩,
  ⟨3257632,3564557⟩,
  ⟨3257586,3564517⟩,
  ⟨3257541,3564477⟩,
  ⟨3257496,3564437⟩,
  ⟨3257450,3564396⟩,
  ⟨3257405,3564356⟩,
  ⟨3257359,3564316⟩,
  ⟨3257314,3564276⟩,
  ⟨3257269,3564235⟩,
  ⟨3257223,3564195⟩,
  ⟨3257178,3564155⟩,
  ⟨3257133,3564115⟩,
  ⟨3257087,3564075⟩
]

theorem screenA165100Block13024_13056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13024 screenA165100Boundary13056 screenA165100Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13024 screenA165100Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13056_13088 : List CellEndpoint := [
  ⟨3257042,3564035⟩,
  ⟨3256996,3563994⟩,
  ⟨3256951,3563954⟩,
  ⟨3256906,3563914⟩,
  ⟨3256860,3563874⟩,
  ⟨3256815,3563834⟩,
  ⟨3256770,3563793⟩,
  ⟨3256724,3563753⟩,
  ⟨3256679,3563713⟩,
  ⟨3256634,3563673⟩,
  ⟨3256588,3563633⟩,
  ⟨3256543,3563593⟩,
  ⟨3256497,3563552⟩,
  ⟨3256452,3563512⟩,
  ⟨3256407,3563472⟩,
  ⟨3256361,3563432⟩,
  ⟨3256316,3563392⟩,
  ⟨3256271,3563352⟩,
  ⟨3256225,3563312⟩,
  ⟨3256180,3563271⟩,
  ⟨3256135,3563231⟩,
  ⟨3256089,3563191⟩,
  ⟨3256044,3563151⟩,
  ⟨3255999,3563111⟩,
  ⟨3255954,3563071⟩,
  ⟨3255908,3563031⟩,
  ⟨3255863,3562991⟩,
  ⟨3255818,3562950⟩,
  ⟨3255772,3562910⟩,
  ⟨3255727,3562870⟩,
  ⟨3255682,3562830⟩,
  ⟨3255636,3562790⟩
]

theorem screenA165100Block13056_13088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13056 screenA165100Boundary13088 screenA165100Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13056 screenA165100Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13088_13120 : List CellEndpoint := [
  ⟨3255591,3562750⟩,
  ⟨3255546,3562710⟩,
  ⟨3255501,3562670⟩,
  ⟨3255455,3562630⟩,
  ⟨3255410,3562590⟩,
  ⟨3255365,3562549⟩,
  ⟨3255319,3562509⟩,
  ⟨3255274,3562469⟩,
  ⟨3255229,3562429⟩,
  ⟨3255184,3562389⟩,
  ⟨3255138,3562349⟩,
  ⟨3255093,3562309⟩,
  ⟨3255048,3562269⟩,
  ⟨3255003,3562229⟩,
  ⟨3254957,3562189⟩,
  ⟨3254912,3562149⟩,
  ⟨3254867,3562109⟩,
  ⟨3254822,3562069⟩,
  ⟨3254776,3562028⟩,
  ⟨3254731,3561988⟩,
  ⟨3254686,3561948⟩,
  ⟨3254641,3561908⟩,
  ⟨3254595,3561868⟩,
  ⟨3254550,3561828⟩,
  ⟨3254505,3561788⟩,
  ⟨3254460,3561748⟩,
  ⟨3254414,3561708⟩,
  ⟨3254369,3561668⟩,
  ⟨3254324,3561628⟩,
  ⟨3254279,3561588⟩,
  ⟨3254234,3561548⟩,
  ⟨3254188,3561508⟩
]

theorem screenA165100Block13088_13120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13088 screenA165100Boundary13120 screenA165100Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13088 screenA165100Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13120_13152 : List CellEndpoint := [
  ⟨3254143,3561468⟩,
  ⟨3254098,3561428⟩,
  ⟨3254053,3561388⟩,
  ⟨3254008,3561348⟩,
  ⟨3253962,3561308⟩,
  ⟨3253917,3561268⟩,
  ⟨3253872,3561228⟩,
  ⟨3253827,3561188⟩,
  ⟨3253782,3561148⟩,
  ⟨3253736,3561108⟩,
  ⟨3253691,3561068⟩,
  ⟨3253646,3561028⟩,
  ⟨3253601,3560988⟩,
  ⟨3253556,3560948⟩,
  ⟨3253511,3560908⟩,
  ⟨3253465,3560868⟩,
  ⟨3253420,3560828⟩,
  ⟨3253375,3560788⟩,
  ⟨3253330,3560748⟩,
  ⟨3253285,3560708⟩,
  ⟨3253240,3560668⟩,
  ⟨3253195,3560628⟩,
  ⟨3253149,3560588⟩,
  ⟨3253104,3560548⟩,
  ⟨3253059,3560508⟩,
  ⟨3253014,3560468⟩,
  ⟨3252969,3560428⟩,
  ⟨3252924,3560389⟩,
  ⟨3252879,3560349⟩,
  ⟨3252833,3560309⟩,
  ⟨3252788,3560269⟩,
  ⟨3252743,3560229⟩
]

theorem screenA165100Block13120_13152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13120 screenA165100Boundary13152 screenA165100Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13120 screenA165100Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13152_13184 : List CellEndpoint := [
  ⟨3252698,3560189⟩,
  ⟨3252653,3560149⟩,
  ⟨3252608,3560109⟩,
  ⟨3252563,3560069⟩,
  ⟨3252518,3560029⟩,
  ⟨3252472,3559989⟩,
  ⟨3252427,3559949⟩,
  ⟨3252382,3559909⟩,
  ⟨3252337,3559869⟩,
  ⟨3252292,3559830⟩,
  ⟨3252247,3559790⟩,
  ⟨3252202,3559750⟩,
  ⟨3252157,3559710⟩,
  ⟨3252112,3559670⟩,
  ⟨3252067,3559630⟩,
  ⟨3252021,3559590⟩,
  ⟨3251976,3559550⟩,
  ⟨3251931,3559510⟩,
  ⟨3251886,3559470⟩,
  ⟨3251841,3559431⟩,
  ⟨3251796,3559391⟩,
  ⟨3251751,3559351⟩,
  ⟨3251706,3559311⟩,
  ⟨3251661,3559271⟩,
  ⟨3251616,3559231⟩,
  ⟨3251571,3559191⟩,
  ⟨3251526,3559151⟩,
  ⟨3251481,3559112⟩,
  ⟨3251436,3559072⟩,
  ⟨3251391,3559032⟩,
  ⟨3251345,3558992⟩,
  ⟨3251300,3558952⟩
]

theorem screenA165100Block13152_13184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13152 screenA165100Boundary13184 screenA165100Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13152 screenA165100Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13184_13216 : List CellEndpoint := [
  ⟨3251255,3558912⟩,
  ⟨3251210,3558873⟩,
  ⟨3251165,3558833⟩,
  ⟨3251120,3558793⟩,
  ⟨3251075,3558753⟩,
  ⟨3251030,3558713⟩,
  ⟨3250985,3558673⟩,
  ⟨3250940,3558633⟩,
  ⟨3250895,3558594⟩,
  ⟨3250850,3558554⟩,
  ⟨3250805,3558514⟩,
  ⟨3250760,3558474⟩,
  ⟨3250715,3558434⟩,
  ⟨3250670,3558395⟩,
  ⟨3250625,3558355⟩,
  ⟨3250580,3558315⟩,
  ⟨3250535,3558275⟩,
  ⟨3250490,3558235⟩,
  ⟨3250445,3558196⟩,
  ⟨3250400,3558156⟩,
  ⟨3250355,3558116⟩,
  ⟨3250310,3558076⟩,
  ⟨3250265,3558036⟩,
  ⟨3250220,3557997⟩,
  ⟨3250175,3557957⟩,
  ⟨3250130,3557917⟩,
  ⟨3250085,3557877⟩,
  ⟨3250040,3557837⟩,
  ⟨3249995,3557798⟩,
  ⟨3249950,3557758⟩,
  ⟨3249905,3557718⟩,
  ⟨3249860,3557678⟩
]

theorem screenA165100Block13184_13216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13184 screenA165100Boundary13216 screenA165100Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13184 screenA165100Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13216_13248 : List CellEndpoint := [
  ⟨3249815,3557639⟩,
  ⟨3249770,3557599⟩,
  ⟨3249725,3557559⟩,
  ⟨3249680,3557519⟩,
  ⟨3249635,3557480⟩,
  ⟨3249590,3557440⟩,
  ⟨3249545,3557400⟩,
  ⟨3249501,3557360⟩,
  ⟨3249456,3557321⟩,
  ⟨3249411,3557281⟩,
  ⟨3249366,3557241⟩,
  ⟨3249321,3557201⟩,
  ⟨3249276,3557162⟩,
  ⟨3249231,3557122⟩,
  ⟨3249186,3557082⟩,
  ⟨3249141,3557042⟩,
  ⟨3249096,3557003⟩,
  ⟨3249051,3556963⟩,
  ⟨3249006,3556923⟩,
  ⟨3248961,3556884⟩,
  ⟨3248916,3556844⟩,
  ⟨3248872,3556804⟩,
  ⟨3248827,3556764⟩,
  ⟨3248782,3556725⟩,
  ⟨3248737,3556685⟩,
  ⟨3248692,3556645⟩,
  ⟨3248647,3556606⟩,
  ⟨3248602,3556566⟩,
  ⟨3248557,3556526⟩,
  ⟨3248512,3556487⟩,
  ⟨3248468,3556447⟩,
  ⟨3248423,3556407⟩
]

theorem screenA165100Block13216_13248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13216 screenA165100Boundary13248 screenA165100Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13216 screenA165100Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13248_13280 : List CellEndpoint := [
  ⟨3248378,3556367⟩,
  ⟨3248333,3556328⟩,
  ⟨3248288,3556288⟩,
  ⟨3248243,3556248⟩,
  ⟨3248198,3556209⟩,
  ⟨3248153,3556169⟩,
  ⟨3248109,3556129⟩,
  ⟨3248064,3556090⟩,
  ⟨3248019,3556050⟩,
  ⟨3247974,3556010⟩,
  ⟨3247929,3555971⟩,
  ⟨3247884,3555931⟩,
  ⟨3247839,3555892⟩,
  ⟨3247795,3555852⟩,
  ⟨3247750,3555812⟩,
  ⟨3247705,3555773⟩,
  ⟨3247660,3555733⟩,
  ⟨3247615,3555693⟩,
  ⟨3247570,3555654⟩,
  ⟨3247526,3555614⟩,
  ⟨3247481,3555574⟩,
  ⟨3247436,3555535⟩,
  ⟨3247391,3555495⟩,
  ⟨3247346,3555456⟩,
  ⟨3247301,3555416⟩,
  ⟨3247257,3555376⟩,
  ⟨3247212,3555337⟩,
  ⟨3247167,3555297⟩,
  ⟨3247122,3555257⟩,
  ⟨3247077,3555218⟩,
  ⟨3247033,3555178⟩,
  ⟨3246988,3555139⟩
]

theorem screenA165100Block13248_13280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13248 screenA165100Boundary13280 screenA165100Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13248 screenA165100Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13280_13312 : List CellEndpoint := [
  ⟨3246943,3555099⟩,
  ⟨3246898,3555059⟩,
  ⟨3246853,3555020⟩,
  ⟨3246809,3554980⟩,
  ⟨3246764,3554941⟩,
  ⟨3246719,3554901⟩,
  ⟨3246674,3554862⟩,
  ⟨3246629,3554822⟩,
  ⟨3246585,3554782⟩,
  ⟨3246540,3554743⟩,
  ⟨3246495,3554703⟩,
  ⟨3246450,3554664⟩,
  ⟨3246406,3554624⟩,
  ⟨3246361,3554585⟩,
  ⟨3246316,3554545⟩,
  ⟨3246271,3554505⟩,
  ⟨3246226,3554466⟩,
  ⟨3246182,3554426⟩,
  ⟨3246137,3554387⟩,
  ⟨3246092,3554347⟩,
  ⟨3246047,3554308⟩,
  ⟨3246003,3554268⟩,
  ⟨3245958,3554229⟩,
  ⟨3245913,3554189⟩,
  ⟨3245868,3554149⟩,
  ⟨3245824,3554110⟩,
  ⟨3245779,3554070⟩,
  ⟨3245734,3554031⟩,
  ⟨3245689,3553991⟩,
  ⟨3245645,3553952⟩,
  ⟨3245600,3553912⟩,
  ⟨3245555,3553873⟩
]

theorem screenA165100Block13280_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13280 screenA165100Boundary13312 screenA165100Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13280 screenA165100Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12800_12864 : List CellEndpoint := screenA165100Rows12800_12832++screenA165100Rows12832_12864
theorem screenA165100Block12800_12864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12800 screenA165100Boundary12864 screenA165100Rows12800_12864 :=
  screenA165100Block12800_12832.append screenA165100Block12832_12864

def screenA165100Rows12864_12928 : List CellEndpoint := screenA165100Rows12864_12896++screenA165100Rows12896_12928
theorem screenA165100Block12864_12928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12864 screenA165100Boundary12928 screenA165100Rows12864_12928 :=
  screenA165100Block12864_12896.append screenA165100Block12896_12928

def screenA165100Rows12800_12928 : List CellEndpoint := screenA165100Rows12800_12864++screenA165100Rows12864_12928
theorem screenA165100Block12800_12928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12800 screenA165100Boundary12928 screenA165100Rows12800_12928 :=
  screenA165100Block12800_12864.append screenA165100Block12864_12928

def screenA165100Rows12928_12992 : List CellEndpoint := screenA165100Rows12928_12960++screenA165100Rows12960_12992
theorem screenA165100Block12928_12992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12928 screenA165100Boundary12992 screenA165100Rows12928_12992 :=
  screenA165100Block12928_12960.append screenA165100Block12960_12992

def screenA165100Rows12992_13056 : List CellEndpoint := screenA165100Rows12992_13024++screenA165100Rows13024_13056
theorem screenA165100Block12992_13056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12992 screenA165100Boundary13056 screenA165100Rows12992_13056 :=
  screenA165100Block12992_13024.append screenA165100Block13024_13056

def screenA165100Rows12928_13056 : List CellEndpoint := screenA165100Rows12928_12992++screenA165100Rows12992_13056
theorem screenA165100Block12928_13056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12928 screenA165100Boundary13056 screenA165100Rows12928_13056 :=
  screenA165100Block12928_12992.append screenA165100Block12992_13056

def screenA165100Rows12800_13056 : List CellEndpoint := screenA165100Rows12800_12928++screenA165100Rows12928_13056
theorem screenA165100Block12800_13056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12800 screenA165100Boundary13056 screenA165100Rows12800_13056 :=
  screenA165100Block12800_12928.append screenA165100Block12928_13056

def screenA165100Rows13056_13120 : List CellEndpoint := screenA165100Rows13056_13088++screenA165100Rows13088_13120
theorem screenA165100Block13056_13120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13056 screenA165100Boundary13120 screenA165100Rows13056_13120 :=
  screenA165100Block13056_13088.append screenA165100Block13088_13120

def screenA165100Rows13120_13184 : List CellEndpoint := screenA165100Rows13120_13152++screenA165100Rows13152_13184
theorem screenA165100Block13120_13184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13120 screenA165100Boundary13184 screenA165100Rows13120_13184 :=
  screenA165100Block13120_13152.append screenA165100Block13152_13184

def screenA165100Rows13056_13184 : List CellEndpoint := screenA165100Rows13056_13120++screenA165100Rows13120_13184
theorem screenA165100Block13056_13184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13056 screenA165100Boundary13184 screenA165100Rows13056_13184 :=
  screenA165100Block13056_13120.append screenA165100Block13120_13184

def screenA165100Rows13184_13248 : List CellEndpoint := screenA165100Rows13184_13216++screenA165100Rows13216_13248
theorem screenA165100Block13184_13248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13184 screenA165100Boundary13248 screenA165100Rows13184_13248 :=
  screenA165100Block13184_13216.append screenA165100Block13216_13248

def screenA165100Rows13248_13312 : List CellEndpoint := screenA165100Rows13248_13280++screenA165100Rows13280_13312
theorem screenA165100Block13248_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13248 screenA165100Boundary13312 screenA165100Rows13248_13312 :=
  screenA165100Block13248_13280.append screenA165100Block13280_13312

def screenA165100Rows13184_13312 : List CellEndpoint := screenA165100Rows13184_13248++screenA165100Rows13248_13312
theorem screenA165100Block13184_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13184 screenA165100Boundary13312 screenA165100Rows13184_13312 :=
  screenA165100Block13184_13248.append screenA165100Block13248_13312

def screenA165100Rows13056_13312 : List CellEndpoint := screenA165100Rows13056_13184++screenA165100Rows13184_13312
theorem screenA165100Block13056_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13056 screenA165100Boundary13312 screenA165100Rows13056_13312 :=
  screenA165100Block13056_13184.append screenA165100Block13184_13312

def screenA165100Rows12800_13312 : List CellEndpoint := screenA165100Rows12800_13056++screenA165100Rows13056_13312
theorem screenA165100Block12800_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12800 screenA165100Boundary13312 screenA165100Rows12800_13312 :=
  screenA165100Block12800_13056.append screenA165100Block13056_13312

end V8.RealModel.ScreenGrid
