import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows14848_14880 : List CellEndpoint := [
  ⟨3258507,3567294⟩,
  ⟨3258467,3567258⟩,
  ⟨3258426,3567223⟩,
  ⟨3258386,3567188⟩,
  ⟨3258346,3567153⟩,
  ⟨3258306,3567117⟩,
  ⟨3258266,3567082⟩,
  ⟨3258225,3567047⟩,
  ⟨3258185,3567011⟩,
  ⟨3258145,3566976⟩,
  ⟨3258105,3566941⟩,
  ⟨3258065,3566906⟩,
  ⟨3258024,3566870⟩,
  ⟨3257984,3566835⟩,
  ⟨3257944,3566800⟩,
  ⟨3257904,3566764⟩,
  ⟨3257864,3566729⟩,
  ⟨3257824,3566694⟩,
  ⟨3257783,3566659⟩,
  ⟨3257743,3566623⟩,
  ⟨3257703,3566588⟩,
  ⟨3257663,3566553⟩,
  ⟨3257623,3566517⟩,
  ⟨3257583,3566482⟩,
  ⟨3257542,3566447⟩,
  ⟨3257502,3566412⟩,
  ⟨3257462,3566376⟩,
  ⟨3257422,3566341⟩,
  ⟨3257382,3566306⟩,
  ⟨3257342,3566271⟩,
  ⟨3257302,3566235⟩,
  ⟨3257261,3566200⟩
]

theorem screenA213700Block14848_14880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14848 screenA213700Boundary14880 screenA213700Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14848 screenA213700Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14880_14912 : List CellEndpoint := [
  ⟨3257221,3566165⟩,
  ⟨3257181,3566130⟩,
  ⟨3257141,3566094⟩,
  ⟨3257101,3566059⟩,
  ⟨3257061,3566024⟩,
  ⟨3257021,3565989⟩,
  ⟨3256980,3565954⟩,
  ⟨3256940,3565918⟩,
  ⟨3256900,3565883⟩,
  ⟨3256860,3565848⟩,
  ⟨3256820,3565813⟩,
  ⟨3256780,3565777⟩,
  ⟨3256740,3565742⟩,
  ⟨3256700,3565707⟩,
  ⟨3256660,3565672⟩,
  ⟨3256619,3565637⟩,
  ⟨3256579,3565601⟩,
  ⟨3256539,3565566⟩,
  ⟨3256499,3565531⟩,
  ⟨3256459,3565496⟩,
  ⟨3256419,3565461⟩,
  ⟨3256379,3565425⟩,
  ⟨3256339,3565390⟩,
  ⟨3256299,3565355⟩,
  ⟨3256259,3565320⟩,
  ⟨3256218,3565285⟩,
  ⟨3256178,3565249⟩,
  ⟨3256138,3565214⟩,
  ⟨3256098,3565179⟩,
  ⟨3256058,3565144⟩,
  ⟨3256018,3565109⟩,
  ⟨3255978,3565073⟩
]

theorem screenA213700Block14880_14912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14880 screenA213700Boundary14912 screenA213700Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14880 screenA213700Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14912_14944 : List CellEndpoint := [
  ⟨3255938,3565038⟩,
  ⟨3255898,3565003⟩,
  ⟨3255858,3564968⟩,
  ⟨3255818,3564933⟩,
  ⟨3255778,3564898⟩,
  ⟨3255737,3564862⟩,
  ⟨3255697,3564827⟩,
  ⟨3255657,3564792⟩,
  ⟨3255617,3564757⟩,
  ⟨3255577,3564722⟩,
  ⟨3255537,3564687⟩,
  ⟨3255497,3564651⟩,
  ⟨3255457,3564616⟩,
  ⟨3255417,3564581⟩,
  ⟨3255377,3564546⟩,
  ⟨3255337,3564511⟩,
  ⟨3255297,3564476⟩,
  ⟨3255257,3564441⟩,
  ⟨3255217,3564405⟩,
  ⟨3255177,3564370⟩,
  ⟨3255137,3564335⟩,
  ⟨3255097,3564300⟩,
  ⟨3255057,3564265⟩,
  ⟨3255017,3564230⟩,
  ⟨3254976,3564195⟩,
  ⟨3254936,3564159⟩,
  ⟨3254896,3564124⟩,
  ⟨3254856,3564089⟩,
  ⟨3254816,3564054⟩,
  ⟨3254776,3564019⟩,
  ⟨3254736,3563984⟩,
  ⟨3254696,3563949⟩
]

theorem screenA213700Block14912_14944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14912 screenA213700Boundary14944 screenA213700Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14912 screenA213700Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14944_14976 : List CellEndpoint := [
  ⟨3254656,3563914⟩,
  ⟨3254616,3563879⟩,
  ⟨3254576,3563843⟩,
  ⟨3254536,3563808⟩,
  ⟨3254496,3563773⟩,
  ⟨3254456,3563738⟩,
  ⟨3254416,3563703⟩,
  ⟨3254376,3563668⟩,
  ⟨3254336,3563633⟩,
  ⟨3254296,3563598⟩,
  ⟨3254256,3563563⟩,
  ⟨3254216,3563528⟩,
  ⟨3254176,3563492⟩,
  ⟨3254136,3563457⟩,
  ⟨3254096,3563422⟩,
  ⟨3254056,3563387⟩,
  ⟨3254016,3563352⟩,
  ⟨3253976,3563317⟩,
  ⟨3253936,3563282⟩,
  ⟨3253896,3563247⟩,
  ⟨3253856,3563212⟩,
  ⟨3253816,3563177⟩,
  ⟨3253776,3563142⟩,
  ⟨3253736,3563107⟩,
  ⟨3253696,3563072⟩,
  ⟨3253657,3563037⟩,
  ⟨3253617,3563001⟩,
  ⟨3253577,3562966⟩,
  ⟨3253537,3562931⟩,
  ⟨3253497,3562896⟩,
  ⟨3253457,3562861⟩,
  ⟨3253417,3562826⟩
]

theorem screenA213700Block14944_14976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14944 screenA213700Boundary14976 screenA213700Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14944 screenA213700Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14976_15008 : List CellEndpoint := [
  ⟨3253377,3562791⟩,
  ⟨3253337,3562756⟩,
  ⟨3253297,3562721⟩,
  ⟨3253257,3562686⟩,
  ⟨3253217,3562651⟩,
  ⟨3253177,3562616⟩,
  ⟨3253137,3562581⟩,
  ⟨3253097,3562546⟩,
  ⟨3253057,3562511⟩,
  ⟨3253017,3562476⟩,
  ⟨3252977,3562441⟩,
  ⟨3252938,3562406⟩,
  ⟨3252898,3562371⟩,
  ⟨3252858,3562336⟩,
  ⟨3252818,3562301⟩,
  ⟨3252778,3562266⟩,
  ⟨3252738,3562231⟩,
  ⟨3252698,3562196⟩,
  ⟨3252658,3562161⟩,
  ⟨3252618,3562126⟩,
  ⟨3252578,3562091⟩,
  ⟨3252538,3562056⟩,
  ⟨3252498,3562021⟩,
  ⟨3252458,3561986⟩,
  ⟨3252419,3561951⟩,
  ⟨3252379,3561916⟩,
  ⟨3252339,3561881⟩,
  ⟨3252299,3561846⟩,
  ⟨3252259,3561811⟩,
  ⟨3252219,3561776⟩,
  ⟨3252179,3561741⟩,
  ⟨3252139,3561706⟩
]

theorem screenA213700Block14976_15008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14976 screenA213700Boundary15008 screenA213700Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14976 screenA213700Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15008_15040 : List CellEndpoint := [
  ⟨3252099,3561671⟩,
  ⟨3252060,3561636⟩,
  ⟨3252020,3561601⟩,
  ⟨3251980,3561566⟩,
  ⟨3251940,3561531⟩,
  ⟨3251900,3561496⟩,
  ⟨3251860,3561461⟩,
  ⟨3251820,3561426⟩,
  ⟨3251780,3561391⟩,
  ⟨3251741,3561356⟩,
  ⟨3251701,3561321⟩,
  ⟨3251661,3561286⟩,
  ⟨3251621,3561251⟩,
  ⟨3251581,3561216⟩,
  ⟨3251541,3561181⟩,
  ⟨3251501,3561146⟩,
  ⟨3251461,3561111⟩,
  ⟨3251422,3561076⟩,
  ⟨3251382,3561041⟩,
  ⟨3251342,3561006⟩,
  ⟨3251302,3560972⟩,
  ⟨3251262,3560937⟩,
  ⟨3251222,3560902⟩,
  ⟨3251183,3560867⟩,
  ⟨3251143,3560832⟩,
  ⟨3251103,3560797⟩,
  ⟨3251063,3560762⟩,
  ⟨3251023,3560727⟩,
  ⟨3250983,3560692⟩,
  ⟨3250944,3560657⟩,
  ⟨3250904,3560622⟩,
  ⟨3250864,3560587⟩
]

theorem screenA213700Block15008_15040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15008 screenA213700Boundary15040 screenA213700Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15008 screenA213700Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15040_15072 : List CellEndpoint := [
  ⟨3250824,3560552⟩,
  ⟨3250784,3560517⟩,
  ⟨3250744,3560483⟩,
  ⟨3250705,3560448⟩,
  ⟨3250665,3560413⟩,
  ⟨3250625,3560378⟩,
  ⟨3250585,3560343⟩,
  ⟨3250545,3560308⟩,
  ⟨3250505,3560273⟩,
  ⟨3250466,3560238⟩,
  ⟨3250426,3560203⟩,
  ⟨3250386,3560168⟩,
  ⟨3250346,3560134⟩,
  ⟨3250306,3560099⟩,
  ⟨3250267,3560064⟩,
  ⟨3250227,3560029⟩,
  ⟨3250187,3559994⟩,
  ⟨3250147,3559959⟩,
  ⟨3250107,3559924⟩,
  ⟨3250068,3559889⟩,
  ⟨3250028,3559854⟩,
  ⟨3249988,3559820⟩,
  ⟨3249948,3559785⟩,
  ⟨3249909,3559750⟩,
  ⟨3249869,3559715⟩,
  ⟨3249829,3559680⟩,
  ⟨3249789,3559645⟩,
  ⟨3249749,3559610⟩,
  ⟨3249710,3559576⟩,
  ⟨3249670,3559541⟩,
  ⟨3249630,3559506⟩,
  ⟨3249590,3559471⟩
]

theorem screenA213700Block15040_15072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15040 screenA213700Boundary15072 screenA213700Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15040 screenA213700Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15072_15104 : List CellEndpoint := [
  ⟨3249551,3559436⟩,
  ⟨3249511,3559401⟩,
  ⟨3249471,3559366⟩,
  ⟨3249431,3559332⟩,
  ⟨3249391,3559297⟩,
  ⟨3249352,3559262⟩,
  ⟨3249312,3559227⟩,
  ⟨3249272,3559192⟩,
  ⟨3249232,3559157⟩,
  ⟨3249193,3559123⟩,
  ⟨3249153,3559088⟩,
  ⟨3249113,3559053⟩,
  ⟨3249073,3559018⟩,
  ⟨3249034,3558983⟩,
  ⟨3248994,3558948⟩,
  ⟨3248954,3558914⟩,
  ⟨3248915,3558879⟩,
  ⟨3248875,3558844⟩,
  ⟨3248835,3558809⟩,
  ⟨3248795,3558774⟩,
  ⟨3248756,3558739⟩,
  ⟨3248716,3558705⟩,
  ⟨3248676,3558670⟩,
  ⟨3248636,3558635⟩,
  ⟨3248597,3558600⟩,
  ⟨3248557,3558565⟩,
  ⟨3248517,3558531⟩,
  ⟨3248478,3558496⟩,
  ⟨3248438,3558461⟩,
  ⟨3248398,3558426⟩,
  ⟨3248358,3558391⟩,
  ⟨3248319,3558357⟩
]

theorem screenA213700Block15072_15104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15072 screenA213700Boundary15104 screenA213700Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15072 screenA213700Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15104_15136 : List CellEndpoint := [
  ⟨3248279,3558322⟩,
  ⟨3248239,3558287⟩,
  ⟨3248200,3558252⟩,
  ⟨3248160,3558218⟩,
  ⟨3248120,3558183⟩,
  ⟨3248081,3558148⟩,
  ⟨3248041,3558113⟩,
  ⟨3248001,3558078⟩,
  ⟨3247962,3558044⟩,
  ⟨3247922,3558009⟩,
  ⟨3247882,3557974⟩,
  ⟨3247842,3557939⟩,
  ⟨3247803,3557905⟩,
  ⟨3247763,3557870⟩,
  ⟨3247723,3557835⟩,
  ⟨3247684,3557800⟩,
  ⟨3247644,3557766⟩,
  ⟨3247604,3557731⟩,
  ⟨3247565,3557696⟩,
  ⟨3247525,3557661⟩,
  ⟨3247485,3557627⟩,
  ⟨3247446,3557592⟩,
  ⟨3247406,3557557⟩,
  ⟨3247367,3557522⟩,
  ⟨3247327,3557488⟩,
  ⟨3247287,3557453⟩,
  ⟨3247248,3557418⟩,
  ⟨3247208,3557383⟩,
  ⟨3247168,3557349⟩,
  ⟨3247129,3557314⟩,
  ⟨3247089,3557279⟩,
  ⟨3247049,3557244⟩
]

theorem screenA213700Block15104_15136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15104 screenA213700Boundary15136 screenA213700Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15104 screenA213700Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15136_15168 : List CellEndpoint := [
  ⟨3247010,3557210⟩,
  ⟨3246970,3557175⟩,
  ⟨3246930,3557140⟩,
  ⟨3246891,3557106⟩,
  ⟨3246851,3557071⟩,
  ⟨3246812,3557036⟩,
  ⟨3246772,3557001⟩,
  ⟨3246732,3556967⟩,
  ⟨3246693,3556932⟩,
  ⟨3246653,3556897⟩,
  ⟨3246613,3556863⟩,
  ⟨3246574,3556828⟩,
  ⟨3246534,3556793⟩,
  ⟨3246495,3556758⟩,
  ⟨3246455,3556724⟩,
  ⟨3246415,3556689⟩,
  ⟨3246376,3556654⟩,
  ⟨3246336,3556620⟩,
  ⟨3246297,3556585⟩,
  ⟨3246257,3556550⟩,
  ⟨3246217,3556516⟩,
  ⟨3246178,3556481⟩,
  ⟨3246138,3556446⟩,
  ⟨3246099,3556412⟩,
  ⟨3246059,3556377⟩,
  ⟨3246019,3556342⟩,
  ⟨3245980,3556308⟩,
  ⟨3245940,3556273⟩,
  ⟨3245901,3556238⟩,
  ⟨3245861,3556204⟩,
  ⟨3245821,3556169⟩,
  ⟨3245782,3556134⟩
]

theorem screenA213700Block15136_15168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15136 screenA213700Boundary15168 screenA213700Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15136 screenA213700Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15168_15200 : List CellEndpoint := [
  ⟨3245742,3556100⟩,
  ⟨3245703,3556065⟩,
  ⟨3245663,3556030⟩,
  ⟨3245624,3555996⟩,
  ⟨3245584,3555961⟩,
  ⟨3245544,3555926⟩,
  ⟨3245505,3555892⟩,
  ⟨3245465,3555857⟩,
  ⟨3245426,3555822⟩,
  ⟨3245386,3555788⟩,
  ⟨3245347,3555753⟩,
  ⟨3245307,3555718⟩,
  ⟨3245268,3555684⟩,
  ⟨3245228,3555649⟩,
  ⟨3245188,3555615⟩,
  ⟨3245149,3555580⟩,
  ⟨3245109,3555545⟩,
  ⟨3245070,3555511⟩,
  ⟨3245030,3555476⟩,
  ⟨3244991,3555441⟩,
  ⟨3244951,3555407⟩,
  ⟨3244912,3555372⟩,
  ⟨3244872,3555338⟩,
  ⟨3244833,3555303⟩,
  ⟨3244793,3555268⟩,
  ⟨3244754,3555234⟩,
  ⟨3244714,3555199⟩,
  ⟨3244674,3555165⟩,
  ⟨3244635,3555130⟩,
  ⟨3244595,3555095⟩,
  ⟨3244556,3555061⟩,
  ⟨3244516,3555026⟩
]

theorem screenA213700Block15168_15200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15168 screenA213700Boundary15200 screenA213700Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15168 screenA213700Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15200_15232 : List CellEndpoint := [
  ⟨3244477,3554992⟩,
  ⟨3244437,3554957⟩,
  ⟨3244398,3554922⟩,
  ⟨3244358,3554888⟩,
  ⟨3244319,3554853⟩,
  ⟨3244279,3554819⟩,
  ⟨3244240,3554784⟩,
  ⟨3244200,3554749⟩,
  ⟨3244161,3554715⟩,
  ⟨3244121,3554680⟩,
  ⟨3244082,3554646⟩,
  ⟨3244042,3554611⟩,
  ⟨3244003,3554577⟩,
  ⟨3243963,3554542⟩,
  ⟨3243924,3554507⟩,
  ⟨3243884,3554473⟩,
  ⟨3243845,3554438⟩,
  ⟨3243805,3554404⟩,
  ⟨3243766,3554369⟩,
  ⟨3243726,3554335⟩,
  ⟨3243687,3554300⟩,
  ⟨3243647,3554265⟩,
  ⟨3243608,3554231⟩,
  ⟨3243568,3554196⟩,
  ⟨3243529,3554162⟩,
  ⟨3243489,3554127⟩,
  ⟨3243450,3554093⟩,
  ⟨3243411,3554058⟩,
  ⟨3243371,3554024⟩,
  ⟨3243332,3553989⟩,
  ⟨3243292,3553955⟩,
  ⟨3243253,3553920⟩
]

theorem screenA213700Block15200_15232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15200 screenA213700Boundary15232 screenA213700Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15200 screenA213700Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15232_15264 : List CellEndpoint := [
  ⟨3243213,3553885⟩,
  ⟨3243174,3553851⟩,
  ⟨3243134,3553816⟩,
  ⟨3243095,3553782⟩,
  ⟨3243055,3553747⟩,
  ⟨3243016,3553713⟩,
  ⟨3242977,3553678⟩,
  ⟨3242937,3553644⟩,
  ⟨3242898,3553609⟩,
  ⟨3242858,3553575⟩,
  ⟨3242819,3553540⟩,
  ⟨3242779,3553506⟩,
  ⟨3242740,3553471⟩,
  ⟨3242700,3553437⟩,
  ⟨3242661,3553402⟩,
  ⟨3242622,3553368⟩,
  ⟨3242582,3553333⟩,
  ⟨3242543,3553299⟩,
  ⟨3242503,3553264⟩,
  ⟨3242464,3553230⟩,
  ⟨3242424,3553195⟩,
  ⟨3242385,3553161⟩,
  ⟨3242346,3553126⟩,
  ⟨3242306,3553092⟩,
  ⟨3242267,3553057⟩,
  ⟨3242227,3553023⟩,
  ⟨3242188,3552988⟩,
  ⟨3242149,3552954⟩,
  ⟨3242109,3552919⟩,
  ⟨3242070,3552885⟩,
  ⟨3242030,3552850⟩,
  ⟨3241991,3552816⟩
]

theorem screenA213700Block15232_15264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15232 screenA213700Boundary15264 screenA213700Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15232 screenA213700Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15264_15296 : List CellEndpoint := [
  ⟨3241952,3552781⟩,
  ⟨3241912,3552747⟩,
  ⟨3241873,3552712⟩,
  ⟨3241833,3552678⟩,
  ⟨3241794,3552644⟩,
  ⟨3241755,3552609⟩,
  ⟨3241715,3552575⟩,
  ⟨3241676,3552540⟩,
  ⟨3241637,3552506⟩,
  ⟨3241597,3552471⟩,
  ⟨3241558,3552437⟩,
  ⟨3241518,3552402⟩,
  ⟨3241479,3552368⟩,
  ⟨3241440,3552333⟩,
  ⟨3241400,3552299⟩,
  ⟨3241361,3552265⟩,
  ⟨3241322,3552230⟩,
  ⟨3241282,3552196⟩,
  ⟨3241243,3552161⟩,
  ⟨3241204,3552127⟩,
  ⟨3241164,3552092⟩,
  ⟨3241125,3552058⟩,
  ⟨3241085,3552024⟩,
  ⟨3241046,3551989⟩,
  ⟨3241007,3551955⟩,
  ⟨3240967,3551920⟩,
  ⟨3240928,3551886⟩,
  ⟨3240889,3551851⟩,
  ⟨3240849,3551817⟩,
  ⟨3240810,3551783⟩,
  ⟨3240771,3551748⟩,
  ⟨3240731,3551714⟩
]

theorem screenA213700Block15264_15296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15264 screenA213700Boundary15296 screenA213700Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15264 screenA213700Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15296_15328 : List CellEndpoint := [
  ⟨3240692,3551679⟩,
  ⟨3240653,3551645⟩,
  ⟨3240613,3551611⟩,
  ⟨3240574,3551576⟩,
  ⟨3240535,3551542⟩,
  ⟨3240495,3551507⟩,
  ⟨3240456,3551473⟩,
  ⟨3240417,3551439⟩,
  ⟨3240377,3551404⟩,
  ⟨3240338,3551370⟩,
  ⟨3240299,3551335⟩,
  ⟨3240260,3551301⟩,
  ⟨3240220,3551267⟩,
  ⟨3240181,3551232⟩,
  ⟨3240142,3551198⟩,
  ⟨3240102,3551163⟩,
  ⟨3240063,3551129⟩,
  ⟨3240024,3551095⟩,
  ⟨3239984,3551060⟩,
  ⟨3239945,3551026⟩,
  ⟨3239906,3550992⟩,
  ⟨3239867,3550957⟩,
  ⟨3239827,3550923⟩,
  ⟨3239788,3550889⟩,
  ⟨3239749,3550854⟩,
  ⟨3239709,3550820⟩,
  ⟨3239670,3550785⟩,
  ⟨3239631,3550751⟩,
  ⟨3239592,3550717⟩,
  ⟨3239552,3550682⟩,
  ⟨3239513,3550648⟩,
  ⟨3239474,3550614⟩
]

theorem screenA213700Block15296_15328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15296 screenA213700Boundary15328 screenA213700Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15296 screenA213700Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15328_15360 : List CellEndpoint := [
  ⟨3239434,3550579⟩,
  ⟨3239395,3550545⟩,
  ⟨3239356,3550511⟩,
  ⟨3239317,3550476⟩,
  ⟨3239277,3550442⟩,
  ⟨3239238,3550408⟩,
  ⟨3239199,3550373⟩,
  ⟨3239160,3550339⟩,
  ⟨3239120,3550305⟩,
  ⟨3239081,3550270⟩,
  ⟨3239042,3550236⟩,
  ⟨3239003,3550202⟩,
  ⟨3238963,3550167⟩,
  ⟨3238924,3550133⟩,
  ⟨3238885,3550099⟩,
  ⟨3238846,3550064⟩,
  ⟨3238806,3550030⟩,
  ⟨3238767,3549996⟩,
  ⟨3238728,3549961⟩,
  ⟨3238689,3549927⟩,
  ⟨3238649,3549893⟩,
  ⟨3238610,3549859⟩,
  ⟨3238571,3549824⟩,
  ⟨3238532,3549790⟩,
  ⟨3238493,3549756⟩,
  ⟨3238453,3549721⟩,
  ⟨3238414,3549687⟩,
  ⟨3238375,3549653⟩,
  ⟨3238336,3549618⟩,
  ⟨3238296,3549584⟩,
  ⟨3238257,3549550⟩,
  ⟨3238218,3549516⟩
]

theorem screenA213700Block15328_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15328 screenA213700Boundary15360 screenA213700Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15328 screenA213700Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14848_14912 : List CellEndpoint := screenA213700Rows14848_14880++screenA213700Rows14880_14912
theorem screenA213700Block14848_14912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14848 screenA213700Boundary14912 screenA213700Rows14848_14912 :=
  screenA213700Block14848_14880.append screenA213700Block14880_14912

def screenA213700Rows14912_14976 : List CellEndpoint := screenA213700Rows14912_14944++screenA213700Rows14944_14976
theorem screenA213700Block14912_14976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14912 screenA213700Boundary14976 screenA213700Rows14912_14976 :=
  screenA213700Block14912_14944.append screenA213700Block14944_14976

def screenA213700Rows14848_14976 : List CellEndpoint := screenA213700Rows14848_14912++screenA213700Rows14912_14976
theorem screenA213700Block14848_14976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14848 screenA213700Boundary14976 screenA213700Rows14848_14976 :=
  screenA213700Block14848_14912.append screenA213700Block14912_14976

def screenA213700Rows14976_15040 : List CellEndpoint := screenA213700Rows14976_15008++screenA213700Rows15008_15040
theorem screenA213700Block14976_15040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14976 screenA213700Boundary15040 screenA213700Rows14976_15040 :=
  screenA213700Block14976_15008.append screenA213700Block15008_15040

def screenA213700Rows15040_15104 : List CellEndpoint := screenA213700Rows15040_15072++screenA213700Rows15072_15104
theorem screenA213700Block15040_15104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15040 screenA213700Boundary15104 screenA213700Rows15040_15104 :=
  screenA213700Block15040_15072.append screenA213700Block15072_15104

def screenA213700Rows14976_15104 : List CellEndpoint := screenA213700Rows14976_15040++screenA213700Rows15040_15104
theorem screenA213700Block14976_15104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14976 screenA213700Boundary15104 screenA213700Rows14976_15104 :=
  screenA213700Block14976_15040.append screenA213700Block15040_15104

def screenA213700Rows14848_15104 : List CellEndpoint := screenA213700Rows14848_14976++screenA213700Rows14976_15104
theorem screenA213700Block14848_15104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14848 screenA213700Boundary15104 screenA213700Rows14848_15104 :=
  screenA213700Block14848_14976.append screenA213700Block14976_15104

def screenA213700Rows15104_15168 : List CellEndpoint := screenA213700Rows15104_15136++screenA213700Rows15136_15168
theorem screenA213700Block15104_15168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15104 screenA213700Boundary15168 screenA213700Rows15104_15168 :=
  screenA213700Block15104_15136.append screenA213700Block15136_15168

def screenA213700Rows15168_15232 : List CellEndpoint := screenA213700Rows15168_15200++screenA213700Rows15200_15232
theorem screenA213700Block15168_15232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15168 screenA213700Boundary15232 screenA213700Rows15168_15232 :=
  screenA213700Block15168_15200.append screenA213700Block15200_15232

def screenA213700Rows15104_15232 : List CellEndpoint := screenA213700Rows15104_15168++screenA213700Rows15168_15232
theorem screenA213700Block15104_15232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15104 screenA213700Boundary15232 screenA213700Rows15104_15232 :=
  screenA213700Block15104_15168.append screenA213700Block15168_15232

def screenA213700Rows15232_15296 : List CellEndpoint := screenA213700Rows15232_15264++screenA213700Rows15264_15296
theorem screenA213700Block15232_15296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15232 screenA213700Boundary15296 screenA213700Rows15232_15296 :=
  screenA213700Block15232_15264.append screenA213700Block15264_15296

def screenA213700Rows15296_15360 : List CellEndpoint := screenA213700Rows15296_15328++screenA213700Rows15328_15360
theorem screenA213700Block15296_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15296 screenA213700Boundary15360 screenA213700Rows15296_15360 :=
  screenA213700Block15296_15328.append screenA213700Block15328_15360

def screenA213700Rows15232_15360 : List CellEndpoint := screenA213700Rows15232_15296++screenA213700Rows15296_15360
theorem screenA213700Block15232_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15232 screenA213700Boundary15360 screenA213700Rows15232_15360 :=
  screenA213700Block15232_15296.append screenA213700Block15296_15360

def screenA213700Rows15104_15360 : List CellEndpoint := screenA213700Rows15104_15232++screenA213700Rows15232_15360
theorem screenA213700Block15104_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15104 screenA213700Boundary15360 screenA213700Rows15104_15360 :=
  screenA213700Block15104_15232.append screenA213700Block15232_15360

def screenA213700Rows14848_15360 : List CellEndpoint := screenA213700Rows14848_15104++screenA213700Rows15104_15360
theorem screenA213700Block14848_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14848 screenA213700Boundary15360 screenA213700Rows14848_15360 :=
  screenA213700Block14848_15104.append screenA213700Block15104_15360

end V8.RealModel.ScreenGrid
