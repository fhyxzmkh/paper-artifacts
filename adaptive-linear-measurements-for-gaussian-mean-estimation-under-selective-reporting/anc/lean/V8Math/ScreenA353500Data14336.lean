import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows14336_14368 : List CellEndpoint := [
  ⟨3427793,3721374⟩,
  ⟨3427753,3721339⟩,
  ⟨3427714,3721303⟩,
  ⟨3427674,3721268⟩,
  ⟨3427635,3721233⟩,
  ⟨3427596,3721198⟩,
  ⟨3427556,3721162⟩,
  ⟨3427517,3721127⟩,
  ⟨3427478,3721092⟩,
  ⟨3427438,3721057⟩,
  ⟨3427399,3721022⟩,
  ⟨3427359,3720986⟩,
  ⟨3427320,3720951⟩,
  ⟨3427281,3720916⟩,
  ⟨3427241,3720881⟩,
  ⟨3427202,3720846⟩,
  ⟨3427163,3720810⟩,
  ⟨3427123,3720775⟩,
  ⟨3427084,3720740⟩,
  ⟨3427044,3720705⟩,
  ⟨3427005,3720670⟩,
  ⟨3426966,3720635⟩,
  ⟨3426926,3720599⟩,
  ⟨3426887,3720564⟩,
  ⟨3426848,3720529⟩,
  ⟨3426808,3720494⟩,
  ⟨3426769,3720459⟩,
  ⟨3426730,3720423⟩,
  ⟨3426690,3720388⟩,
  ⟨3426651,3720353⟩,
  ⟨3426612,3720318⟩,
  ⟨3426572,3720283⟩
]

theorem screenA353500Block14336_14368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary14368 screenA353500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14336 screenA353500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14368_14400 : List CellEndpoint := [
  ⟨3426533,3720248⟩,
  ⟨3426494,3720213⟩,
  ⟨3426454,3720177⟩,
  ⟨3426415,3720142⟩,
  ⟨3426376,3720107⟩,
  ⟨3426336,3720072⟩,
  ⟨3426297,3720037⟩,
  ⟨3426258,3720002⟩,
  ⟨3426219,3719967⟩,
  ⟨3426179,3719931⟩,
  ⟨3426140,3719896⟩,
  ⟨3426101,3719861⟩,
  ⟨3426061,3719826⟩,
  ⟨3426022,3719791⟩,
  ⟨3425983,3719756⟩,
  ⟨3425943,3719721⟩,
  ⟨3425904,3719685⟩,
  ⟨3425865,3719650⟩,
  ⟨3425826,3719615⟩,
  ⟨3425786,3719580⟩,
  ⟨3425747,3719545⟩,
  ⟨3425708,3719510⟩,
  ⟨3425668,3719475⟩,
  ⟨3425629,3719440⟩,
  ⟨3425590,3719405⟩,
  ⟨3425551,3719370⟩,
  ⟨3425511,3719334⟩,
  ⟨3425472,3719299⟩,
  ⟨3425433,3719264⟩,
  ⟨3425393,3719229⟩,
  ⟨3425354,3719194⟩,
  ⟨3425315,3719159⟩
]

theorem screenA353500Block14368_14400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14368 screenA353500Boundary14400 screenA353500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14368 screenA353500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14400_14432 : List CellEndpoint := [
  ⟨3425276,3719124⟩,
  ⟨3425236,3719089⟩,
  ⟨3425197,3719054⟩,
  ⟨3425158,3719019⟩,
  ⟨3425119,3718984⟩,
  ⟨3425079,3718948⟩,
  ⟨3425040,3718913⟩,
  ⟨3425001,3718878⟩,
  ⟨3424962,3718843⟩,
  ⟨3424922,3718808⟩,
  ⟨3424883,3718773⟩,
  ⟨3424844,3718738⟩,
  ⟨3424805,3718703⟩,
  ⟨3424765,3718668⟩,
  ⟨3424726,3718633⟩,
  ⟨3424687,3718598⟩,
  ⟨3424648,3718563⟩,
  ⟨3424609,3718528⟩,
  ⟨3424569,3718493⟩,
  ⟨3424530,3718458⟩,
  ⟨3424491,3718423⟩,
  ⟨3424452,3718388⟩,
  ⟨3424413,3718352⟩,
  ⟨3424373,3718317⟩,
  ⟨3424334,3718282⟩,
  ⟨3424295,3718247⟩,
  ⟨3424256,3718212⟩,
  ⟨3424216,3718177⟩,
  ⟨3424177,3718142⟩,
  ⟨3424138,3718107⟩,
  ⟨3424099,3718072⟩,
  ⟨3424060,3718037⟩
]

theorem screenA353500Block14400_14432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14400 screenA353500Boundary14432 screenA353500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14400 screenA353500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14432_14464 : List CellEndpoint := [
  ⟨3424020,3718002⟩,
  ⟨3423981,3717967⟩,
  ⟨3423942,3717932⟩,
  ⟨3423903,3717897⟩,
  ⟨3423864,3717862⟩,
  ⟨3423825,3717827⟩,
  ⟨3423785,3717792⟩,
  ⟨3423746,3717757⟩,
  ⟨3423707,3717722⟩,
  ⟨3423668,3717687⟩,
  ⟨3423629,3717652⟩,
  ⟨3423590,3717617⟩,
  ⟨3423550,3717582⟩,
  ⟨3423511,3717547⟩,
  ⟨3423472,3717512⟩,
  ⟨3423433,3717477⟩,
  ⟨3423394,3717442⟩,
  ⟨3423355,3717407⟩,
  ⟨3423315,3717372⟩,
  ⟨3423276,3717337⟩,
  ⟨3423237,3717302⟩,
  ⟨3423198,3717267⟩,
  ⟨3423159,3717232⟩,
  ⟨3423120,3717197⟩,
  ⟨3423081,3717162⟩,
  ⟨3423041,3717127⟩,
  ⟨3423002,3717092⟩,
  ⟨3422963,3717058⟩,
  ⟨3422924,3717023⟩,
  ⟨3422885,3716988⟩,
  ⟨3422846,3716953⟩,
  ⟨3422807,3716918⟩
]

theorem screenA353500Block14432_14464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14432 screenA353500Boundary14464 screenA353500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14432 screenA353500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14464_14496 : List CellEndpoint := [
  ⟨3422768,3716883⟩,
  ⟨3422728,3716848⟩,
  ⟨3422689,3716813⟩,
  ⟨3422650,3716778⟩,
  ⟨3422611,3716743⟩,
  ⟨3422572,3716708⟩,
  ⟨3422533,3716673⟩,
  ⟨3422494,3716638⟩,
  ⟨3422455,3716603⟩,
  ⟨3422415,3716568⟩,
  ⟨3422376,3716533⟩,
  ⟨3422337,3716498⟩,
  ⟨3422298,3716464⟩,
  ⟨3422259,3716429⟩,
  ⟨3422220,3716394⟩,
  ⟨3422181,3716359⟩,
  ⟨3422142,3716324⟩,
  ⟨3422103,3716289⟩,
  ⟨3422064,3716254⟩,
  ⟨3422025,3716219⟩,
  ⟨3421985,3716184⟩,
  ⟨3421946,3716149⟩,
  ⟨3421907,3716114⟩,
  ⟨3421868,3716079⟩,
  ⟨3421829,3716045⟩,
  ⟨3421790,3716010⟩,
  ⟨3421751,3715975⟩,
  ⟨3421712,3715940⟩,
  ⟨3421673,3715905⟩,
  ⟨3421634,3715870⟩,
  ⟨3421595,3715835⟩,
  ⟨3421556,3715800⟩
]

theorem screenA353500Block14464_14496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14464 screenA353500Boundary14496 screenA353500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14464 screenA353500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14496_14528 : List CellEndpoint := [
  ⟨3421517,3715765⟩,
  ⟨3421477,3715731⟩,
  ⟨3421438,3715696⟩,
  ⟨3421399,3715661⟩,
  ⟨3421360,3715626⟩,
  ⟨3421321,3715591⟩,
  ⟨3421282,3715556⟩,
  ⟨3421243,3715521⟩,
  ⟨3421204,3715486⟩,
  ⟨3421165,3715452⟩,
  ⟨3421126,3715417⟩,
  ⟨3421087,3715382⟩,
  ⟨3421048,3715347⟩,
  ⟨3421009,3715312⟩,
  ⟨3420970,3715277⟩,
  ⟨3420931,3715242⟩,
  ⟨3420892,3715208⟩,
  ⟨3420853,3715173⟩,
  ⟨3420814,3715138⟩,
  ⟨3420775,3715103⟩,
  ⟨3420736,3715068⟩,
  ⟨3420697,3715033⟩,
  ⟨3420658,3714999⟩,
  ⟨3420619,3714964⟩,
  ⟨3420580,3714929⟩,
  ⟨3420541,3714894⟩,
  ⟨3420502,3714859⟩,
  ⟨3420463,3714824⟩,
  ⟨3420424,3714790⟩,
  ⟨3420385,3714755⟩,
  ⟨3420346,3714720⟩,
  ⟨3420307,3714685⟩
]

theorem screenA353500Block14496_14528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14496 screenA353500Boundary14528 screenA353500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14496 screenA353500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14528_14560 : List CellEndpoint := [
  ⟨3420268,3714650⟩,
  ⟨3420229,3714616⟩,
  ⟨3420190,3714581⟩,
  ⟨3420151,3714546⟩,
  ⟨3420112,3714511⟩,
  ⟨3420073,3714476⟩,
  ⟨3420034,3714442⟩,
  ⟨3419995,3714407⟩,
  ⟨3419956,3714372⟩,
  ⟨3419917,3714337⟩,
  ⟨3419878,3714302⟩,
  ⟨3419839,3714268⟩,
  ⟨3419800,3714233⟩,
  ⟨3419761,3714198⟩,
  ⟨3419722,3714163⟩,
  ⟨3419683,3714128⟩,
  ⟨3419644,3714094⟩,
  ⟨3419605,3714059⟩,
  ⟨3419566,3714024⟩,
  ⟨3419527,3713989⟩,
  ⟨3419488,3713955⟩,
  ⟨3419449,3713920⟩,
  ⟨3419410,3713885⟩,
  ⟨3419371,3713850⟩,
  ⟨3419332,3713815⟩,
  ⟨3419293,3713781⟩,
  ⟨3419255,3713746⟩,
  ⟨3419216,3713711⟩,
  ⟨3419177,3713676⟩,
  ⟨3419138,3713642⟩,
  ⟨3419099,3713607⟩,
  ⟨3419060,3713572⟩
]

theorem screenA353500Block14528_14560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14528 screenA353500Boundary14560 screenA353500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14528 screenA353500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14560_14592 : List CellEndpoint := [
  ⟨3419021,3713537⟩,
  ⟨3418982,3713503⟩,
  ⟨3418943,3713468⟩,
  ⟨3418904,3713433⟩,
  ⟨3418865,3713398⟩,
  ⟨3418826,3713364⟩,
  ⟨3418787,3713329⟩,
  ⟨3418748,3713294⟩,
  ⟨3418710,3713259⟩,
  ⟨3418671,3713225⟩,
  ⟨3418632,3713190⟩,
  ⟨3418593,3713155⟩,
  ⟨3418554,3713121⟩,
  ⟨3418515,3713086⟩,
  ⟨3418476,3713051⟩,
  ⟨3418437,3713016⟩,
  ⟨3418398,3712982⟩,
  ⟨3418359,3712947⟩,
  ⟨3418321,3712912⟩,
  ⟨3418282,3712878⟩,
  ⟨3418243,3712843⟩,
  ⟨3418204,3712808⟩,
  ⟨3418165,3712773⟩,
  ⟨3418126,3712739⟩,
  ⟨3418087,3712704⟩,
  ⟨3418048,3712669⟩,
  ⟨3418010,3712635⟩,
  ⟨3417971,3712600⟩,
  ⟨3417932,3712565⟩,
  ⟨3417893,3712531⟩,
  ⟨3417854,3712496⟩,
  ⟨3417815,3712461⟩
]

theorem screenA353500Block14560_14592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14560 screenA353500Boundary14592 screenA353500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14560 screenA353500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14592_14624 : List CellEndpoint := [
  ⟨3417776,3712427⟩,
  ⟨3417738,3712392⟩,
  ⟨3417699,3712357⟩,
  ⟨3417660,3712323⟩,
  ⟨3417621,3712288⟩,
  ⟨3417582,3712253⟩,
  ⟨3417543,3712219⟩,
  ⟨3417504,3712184⟩,
  ⟨3417466,3712149⟩,
  ⟨3417427,3712115⟩,
  ⟨3417388,3712080⟩,
  ⟨3417349,3712045⟩,
  ⟨3417310,3712011⟩,
  ⟨3417271,3711976⟩,
  ⟨3417233,3711941⟩,
  ⟨3417194,3711907⟩,
  ⟨3417155,3711872⟩,
  ⟨3417116,3711837⟩,
  ⟨3417077,3711803⟩,
  ⟨3417038,3711768⟩,
  ⟨3417000,3711733⟩,
  ⟨3416961,3711699⟩,
  ⟨3416922,3711664⟩,
  ⟨3416883,3711630⟩,
  ⟨3416844,3711595⟩,
  ⟨3416806,3711560⟩,
  ⟨3416767,3711526⟩,
  ⟨3416728,3711491⟩,
  ⟨3416689,3711456⟩,
  ⟨3416650,3711422⟩,
  ⟨3416611,3711387⟩,
  ⟨3416573,3711353⟩
]

theorem screenA353500Block14592_14624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14592 screenA353500Boundary14624 screenA353500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14592 screenA353500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14624_14656 : List CellEndpoint := [
  ⟨3416534,3711318⟩,
  ⟨3416495,3711283⟩,
  ⟨3416456,3711249⟩,
  ⟨3416418,3711214⟩,
  ⟨3416379,3711179⟩,
  ⟨3416340,3711145⟩,
  ⟨3416301,3711110⟩,
  ⟨3416262,3711076⟩,
  ⟨3416224,3711041⟩,
  ⟨3416185,3711006⟩,
  ⟨3416146,3710972⟩,
  ⟨3416107,3710937⟩,
  ⟨3416068,3710903⟩,
  ⟨3416030,3710868⟩,
  ⟨3415991,3710834⟩,
  ⟨3415952,3710799⟩,
  ⟨3415913,3710764⟩,
  ⟨3415875,3710730⟩,
  ⟨3415836,3710695⟩,
  ⟨3415797,3710661⟩,
  ⟨3415758,3710626⟩,
  ⟨3415720,3710591⟩,
  ⟨3415681,3710557⟩,
  ⟨3415642,3710522⟩,
  ⟨3415603,3710488⟩,
  ⟨3415565,3710453⟩,
  ⟨3415526,3710419⟩,
  ⟨3415487,3710384⟩,
  ⟨3415448,3710350⟩,
  ⟨3415410,3710315⟩,
  ⟨3415371,3710280⟩,
  ⟨3415332,3710246⟩
]

theorem screenA353500Block14624_14656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14624 screenA353500Boundary14656 screenA353500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14624 screenA353500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14656_14688 : List CellEndpoint := [
  ⟨3415293,3710211⟩,
  ⟨3415255,3710177⟩,
  ⟨3415216,3710142⟩,
  ⟨3415177,3710108⟩,
  ⟨3415138,3710073⟩,
  ⟨3415100,3710039⟩,
  ⟨3415061,3710004⟩,
  ⟨3415022,3709970⟩,
  ⟨3414984,3709935⟩,
  ⟨3414945,3709901⟩,
  ⟨3414906,3709866⟩,
  ⟨3414867,3709831⟩,
  ⟨3414829,3709797⟩,
  ⟨3414790,3709762⟩,
  ⟨3414751,3709728⟩,
  ⟨3414713,3709693⟩,
  ⟨3414674,3709659⟩,
  ⟨3414635,3709624⟩,
  ⟨3414596,3709590⟩,
  ⟨3414558,3709555⟩,
  ⟨3414519,3709521⟩,
  ⟨3414480,3709486⟩,
  ⟨3414442,3709452⟩,
  ⟨3414403,3709417⟩,
  ⟨3414364,3709383⟩,
  ⟨3414326,3709348⟩,
  ⟨3414287,3709314⟩,
  ⟨3414248,3709279⟩,
  ⟨3414210,3709245⟩,
  ⟨3414171,3709210⟩,
  ⟨3414132,3709176⟩,
  ⟨3414094,3709141⟩
]

theorem screenA353500Block14656_14688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14656 screenA353500Boundary14688 screenA353500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14656 screenA353500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14688_14720 : List CellEndpoint := [
  ⟨3414055,3709107⟩,
  ⟨3414016,3709072⟩,
  ⟨3413978,3709038⟩,
  ⟨3413939,3709003⟩,
  ⟨3413900,3708969⟩,
  ⟨3413862,3708935⟩,
  ⟨3413823,3708900⟩,
  ⟨3413784,3708866⟩,
  ⟨3413746,3708831⟩,
  ⟨3413707,3708797⟩,
  ⟨3413668,3708762⟩,
  ⟨3413630,3708728⟩,
  ⟨3413591,3708693⟩,
  ⟨3413552,3708659⟩,
  ⟨3413514,3708624⟩,
  ⟨3413475,3708590⟩,
  ⟨3413436,3708556⟩,
  ⟨3413398,3708521⟩,
  ⟨3413359,3708487⟩,
  ⟨3413321,3708452⟩,
  ⟨3413282,3708418⟩,
  ⟨3413243,3708383⟩,
  ⟨3413205,3708349⟩,
  ⟨3413166,3708314⟩,
  ⟨3413127,3708280⟩,
  ⟨3413089,3708246⟩,
  ⟨3413050,3708211⟩,
  ⟨3413012,3708177⟩,
  ⟨3412973,3708142⟩,
  ⟨3412934,3708108⟩,
  ⟨3412896,3708073⟩,
  ⟨3412857,3708039⟩
]

theorem screenA353500Block14688_14720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14688 screenA353500Boundary14720 screenA353500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14688 screenA353500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14720_14752 : List CellEndpoint := [
  ⟨3412819,3708005⟩,
  ⟨3412780,3707970⟩,
  ⟨3412741,3707936⟩,
  ⟨3412703,3707901⟩,
  ⟨3412664,3707867⟩,
  ⟨3412626,3707833⟩,
  ⟨3412587,3707798⟩,
  ⟨3412548,3707764⟩,
  ⟨3412510,3707729⟩,
  ⟨3412471,3707695⟩,
  ⟨3412433,3707661⟩,
  ⟨3412394,3707626⟩,
  ⟨3412356,3707592⟩,
  ⟨3412317,3707557⟩,
  ⟨3412278,3707523⟩,
  ⟨3412240,3707489⟩,
  ⟨3412201,3707454⟩,
  ⟨3412163,3707420⟩,
  ⟨3412124,3707385⟩,
  ⟨3412086,3707351⟩,
  ⟨3412047,3707317⟩,
  ⟨3412008,3707282⟩,
  ⟨3411970,3707248⟩,
  ⟨3411931,3707214⟩,
  ⟨3411893,3707179⟩,
  ⟨3411854,3707145⟩,
  ⟨3411816,3707111⟩,
  ⟨3411777,3707076⟩,
  ⟨3411739,3707042⟩,
  ⟨3411700,3707007⟩,
  ⟨3411661,3706973⟩,
  ⟨3411623,3706939⟩
]

theorem screenA353500Block14720_14752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14720 screenA353500Boundary14752 screenA353500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14720 screenA353500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14752_14784 : List CellEndpoint := [
  ⟨3411584,3706904⟩,
  ⟨3411546,3706870⟩,
  ⟨3411507,3706836⟩,
  ⟨3411469,3706801⟩,
  ⟨3411430,3706767⟩,
  ⟨3411392,3706733⟩,
  ⟨3411353,3706698⟩,
  ⟨3411315,3706664⟩,
  ⟨3411276,3706630⟩,
  ⟨3411238,3706595⟩,
  ⟨3411199,3706561⟩,
  ⟨3411161,3706527⟩,
  ⟨3411122,3706492⟩,
  ⟨3411084,3706458⟩,
  ⟨3411045,3706424⟩,
  ⟨3411007,3706389⟩,
  ⟨3410968,3706355⟩,
  ⟨3410930,3706321⟩,
  ⟨3410891,3706286⟩,
  ⟨3410853,3706252⟩,
  ⟨3410814,3706218⟩,
  ⟨3410776,3706184⟩,
  ⟨3410737,3706149⟩,
  ⟨3410699,3706115⟩,
  ⟨3410660,3706081⟩,
  ⟨3410622,3706046⟩,
  ⟨3410583,3706012⟩,
  ⟨3410545,3705978⟩,
  ⟨3410506,3705943⟩,
  ⟨3410468,3705909⟩,
  ⟨3410429,3705875⟩,
  ⟨3410391,3705841⟩
]

theorem screenA353500Block14752_14784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14752 screenA353500Boundary14784 screenA353500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14752 screenA353500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14784_14816 : List CellEndpoint := [
  ⟨3410352,3705806⟩,
  ⟨3410314,3705772⟩,
  ⟨3410275,3705738⟩,
  ⟨3410237,3705703⟩,
  ⟨3410198,3705669⟩,
  ⟨3410160,3705635⟩,
  ⟨3410121,3705601⟩,
  ⟨3410083,3705566⟩,
  ⟨3410044,3705532⟩,
  ⟨3410006,3705498⟩,
  ⟨3409968,3705464⟩,
  ⟨3409929,3705429⟩,
  ⟨3409891,3705395⟩,
  ⟨3409852,3705361⟩,
  ⟨3409814,3705327⟩,
  ⟨3409775,3705292⟩,
  ⟨3409737,3705258⟩,
  ⟨3409698,3705224⟩,
  ⟨3409660,3705190⟩,
  ⟨3409622,3705155⟩,
  ⟨3409583,3705121⟩,
  ⟨3409545,3705087⟩,
  ⟨3409506,3705053⟩,
  ⟨3409468,3705018⟩,
  ⟨3409429,3704984⟩,
  ⟨3409391,3704950⟩,
  ⟨3409353,3704916⟩,
  ⟨3409314,3704881⟩,
  ⟨3409276,3704847⟩,
  ⟨3409237,3704813⟩,
  ⟨3409199,3704779⟩,
  ⟨3409160,3704744⟩
]

theorem screenA353500Block14784_14816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14784 screenA353500Boundary14816 screenA353500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14784 screenA353500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14816_14848 : List CellEndpoint := [
  ⟨3409122,3704710⟩,
  ⟨3409084,3704676⟩,
  ⟨3409045,3704642⟩,
  ⟨3409007,3704608⟩,
  ⟨3408968,3704573⟩,
  ⟨3408930,3704539⟩,
  ⟨3408892,3704505⟩,
  ⟨3408853,3704471⟩,
  ⟨3408815,3704437⟩,
  ⟨3408776,3704402⟩,
  ⟨3408738,3704368⟩,
  ⟨3408700,3704334⟩,
  ⟨3408661,3704300⟩,
  ⟨3408623,3704266⟩,
  ⟨3408584,3704231⟩,
  ⟨3408546,3704197⟩,
  ⟨3408508,3704163⟩,
  ⟨3408469,3704129⟩,
  ⟨3408431,3704095⟩,
  ⟨3408392,3704060⟩,
  ⟨3408354,3704026⟩,
  ⟨3408316,3703992⟩,
  ⟨3408277,3703958⟩,
  ⟨3408239,3703924⟩,
  ⟨3408201,3703890⟩,
  ⟨3408162,3703855⟩,
  ⟨3408124,3703821⟩,
  ⟨3408086,3703787⟩,
  ⟨3408047,3703753⟩,
  ⟨3408009,3703719⟩,
  ⟨3407970,3703685⟩,
  ⟨3407932,3703650⟩
]

theorem screenA353500Block14816_14848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14816 screenA353500Boundary14848 screenA353500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14816 screenA353500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14336_14400 : List CellEndpoint := screenA353500Rows14336_14368++screenA353500Rows14368_14400
theorem screenA353500Block14336_14400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary14400 screenA353500Rows14336_14400 :=
  screenA353500Block14336_14368.append screenA353500Block14368_14400

def screenA353500Rows14400_14464 : List CellEndpoint := screenA353500Rows14400_14432++screenA353500Rows14432_14464
theorem screenA353500Block14400_14464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14400 screenA353500Boundary14464 screenA353500Rows14400_14464 :=
  screenA353500Block14400_14432.append screenA353500Block14432_14464

def screenA353500Rows14336_14464 : List CellEndpoint := screenA353500Rows14336_14400++screenA353500Rows14400_14464
theorem screenA353500Block14336_14464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary14464 screenA353500Rows14336_14464 :=
  screenA353500Block14336_14400.append screenA353500Block14400_14464

def screenA353500Rows14464_14528 : List CellEndpoint := screenA353500Rows14464_14496++screenA353500Rows14496_14528
theorem screenA353500Block14464_14528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14464 screenA353500Boundary14528 screenA353500Rows14464_14528 :=
  screenA353500Block14464_14496.append screenA353500Block14496_14528

def screenA353500Rows14528_14592 : List CellEndpoint := screenA353500Rows14528_14560++screenA353500Rows14560_14592
theorem screenA353500Block14528_14592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14528 screenA353500Boundary14592 screenA353500Rows14528_14592 :=
  screenA353500Block14528_14560.append screenA353500Block14560_14592

def screenA353500Rows14464_14592 : List CellEndpoint := screenA353500Rows14464_14528++screenA353500Rows14528_14592
theorem screenA353500Block14464_14592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14464 screenA353500Boundary14592 screenA353500Rows14464_14592 :=
  screenA353500Block14464_14528.append screenA353500Block14528_14592

def screenA353500Rows14336_14592 : List CellEndpoint := screenA353500Rows14336_14464++screenA353500Rows14464_14592
theorem screenA353500Block14336_14592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary14592 screenA353500Rows14336_14592 :=
  screenA353500Block14336_14464.append screenA353500Block14464_14592

def screenA353500Rows14592_14656 : List CellEndpoint := screenA353500Rows14592_14624++screenA353500Rows14624_14656
theorem screenA353500Block14592_14656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14592 screenA353500Boundary14656 screenA353500Rows14592_14656 :=
  screenA353500Block14592_14624.append screenA353500Block14624_14656

def screenA353500Rows14656_14720 : List CellEndpoint := screenA353500Rows14656_14688++screenA353500Rows14688_14720
theorem screenA353500Block14656_14720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14656 screenA353500Boundary14720 screenA353500Rows14656_14720 :=
  screenA353500Block14656_14688.append screenA353500Block14688_14720

def screenA353500Rows14592_14720 : List CellEndpoint := screenA353500Rows14592_14656++screenA353500Rows14656_14720
theorem screenA353500Block14592_14720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14592 screenA353500Boundary14720 screenA353500Rows14592_14720 :=
  screenA353500Block14592_14656.append screenA353500Block14656_14720

def screenA353500Rows14720_14784 : List CellEndpoint := screenA353500Rows14720_14752++screenA353500Rows14752_14784
theorem screenA353500Block14720_14784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14720 screenA353500Boundary14784 screenA353500Rows14720_14784 :=
  screenA353500Block14720_14752.append screenA353500Block14752_14784

def screenA353500Rows14784_14848 : List CellEndpoint := screenA353500Rows14784_14816++screenA353500Rows14816_14848
theorem screenA353500Block14784_14848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14784 screenA353500Boundary14848 screenA353500Rows14784_14848 :=
  screenA353500Block14784_14816.append screenA353500Block14816_14848

def screenA353500Rows14720_14848 : List CellEndpoint := screenA353500Rows14720_14784++screenA353500Rows14784_14848
theorem screenA353500Block14720_14848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14720 screenA353500Boundary14848 screenA353500Rows14720_14848 :=
  screenA353500Block14720_14784.append screenA353500Block14784_14848

def screenA353500Rows14592_14848 : List CellEndpoint := screenA353500Rows14592_14720++screenA353500Rows14720_14848
theorem screenA353500Block14592_14848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14592 screenA353500Boundary14848 screenA353500Rows14592_14848 :=
  screenA353500Block14592_14720.append screenA353500Block14720_14848

def screenA353500Rows14336_14848 : List CellEndpoint := screenA353500Rows14336_14592++screenA353500Rows14592_14848
theorem screenA353500Block14336_14848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary14848 screenA353500Rows14336_14848 :=
  screenA353500Block14336_14592.append screenA353500Block14592_14848

end V8.RealModel.ScreenGrid
