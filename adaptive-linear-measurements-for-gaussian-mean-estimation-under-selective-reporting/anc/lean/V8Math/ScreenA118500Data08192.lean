import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows08192_08224 : List CellEndpoint := [
  ⟨3422640,3711712⟩,
  ⟨3422573,3711651⟩,
  ⟨3422506,3711589⟩,
  ⟨3422439,3711527⟩,
  ⟨3422372,3711465⟩,
  ⟨3422305,3711404⟩,
  ⟨3422238,3711342⟩,
  ⟨3422171,3711280⟩,
  ⟨3422104,3711218⟩,
  ⟨3422037,3711157⟩,
  ⟨3421970,3711095⟩,
  ⟨3421903,3711033⟩,
  ⟨3421836,3710972⟩,
  ⟨3421769,3710910⟩,
  ⟨3421702,3710848⟩,
  ⟨3421636,3710786⟩,
  ⟨3421569,3710725⟩,
  ⟨3421502,3710663⟩,
  ⟨3421435,3710601⟩,
  ⟨3421368,3710540⟩,
  ⟨3421301,3710478⟩,
  ⟨3421234,3710416⟩,
  ⟨3421167,3710355⟩,
  ⟨3421100,3710293⟩,
  ⟨3421033,3710232⟩,
  ⟨3420967,3710170⟩,
  ⟨3420900,3710108⟩,
  ⟨3420833,3710047⟩,
  ⟨3420766,3709985⟩,
  ⟨3420699,3709924⟩,
  ⟨3420632,3709862⟩,
  ⟨3420566,3709800⟩
]

theorem screenA118500Block08192_08224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary08224 screenA118500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8192 screenA118500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08224_08256 : List CellEndpoint := [
  ⟨3420499,3709739⟩,
  ⟨3420432,3709677⟩,
  ⟨3420365,3709616⟩,
  ⟨3420298,3709554⟩,
  ⟨3420232,3709493⟩,
  ⟨3420165,3709431⟩,
  ⟨3420098,3709369⟩,
  ⟨3420031,3709308⟩,
  ⟨3419965,3709246⟩,
  ⟨3419898,3709185⟩,
  ⟨3419831,3709123⟩,
  ⟨3419764,3709062⟩,
  ⟨3419698,3709000⟩,
  ⟨3419631,3708939⟩,
  ⟨3419564,3708877⟩,
  ⟨3419497,3708816⟩,
  ⟨3419431,3708754⟩,
  ⟨3419364,3708693⟩,
  ⟨3419297,3708632⟩,
  ⟨3419231,3708570⟩,
  ⟨3419164,3708509⟩,
  ⟨3419097,3708447⟩,
  ⟨3419031,3708386⟩,
  ⟨3418964,3708324⟩,
  ⟨3418897,3708263⟩,
  ⟨3418831,3708202⟩,
  ⟨3418764,3708140⟩,
  ⟨3418697,3708079⟩,
  ⟨3418631,3708017⟩,
  ⟨3418564,3707956⟩,
  ⟨3418498,3707895⟩,
  ⟨3418431,3707833⟩
]

theorem screenA118500Block08224_08256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08224 screenA118500Boundary08256 screenA118500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8224 screenA118500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08256_08288 : List CellEndpoint := [
  ⟨3418364,3707772⟩,
  ⟨3418298,3707710⟩,
  ⟨3418231,3707649⟩,
  ⟨3418165,3707588⟩,
  ⟨3418098,3707526⟩,
  ⟨3418031,3707465⟩,
  ⟨3417965,3707404⟩,
  ⟨3417898,3707342⟩,
  ⟨3417832,3707281⟩,
  ⟨3417765,3707220⟩,
  ⟨3417699,3707159⟩,
  ⟨3417632,3707097⟩,
  ⟨3417566,3707036⟩,
  ⟨3417499,3706975⟩,
  ⟨3417433,3706913⟩,
  ⟨3417366,3706852⟩,
  ⟨3417300,3706791⟩,
  ⟨3417233,3706730⟩,
  ⟨3417167,3706668⟩,
  ⟨3417100,3706607⟩,
  ⟨3417034,3706546⟩,
  ⟨3416967,3706485⟩,
  ⟨3416901,3706423⟩,
  ⟨3416834,3706362⟩,
  ⟨3416768,3706301⟩,
  ⟨3416701,3706240⟩,
  ⟨3416635,3706179⟩,
  ⟨3416569,3706117⟩,
  ⟨3416502,3706056⟩,
  ⟨3416436,3705995⟩,
  ⟨3416369,3705934⟩,
  ⟨3416303,3705873⟩
]

theorem screenA118500Block08256_08288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08256 screenA118500Boundary08288 screenA118500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8256 screenA118500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08288_08320 : List CellEndpoint := [
  ⟨3416237,3705812⟩,
  ⟨3416170,3705750⟩,
  ⟨3416104,3705689⟩,
  ⟨3416037,3705628⟩,
  ⟨3415971,3705567⟩,
  ⟨3415905,3705506⟩,
  ⟨3415838,3705445⟩,
  ⟨3415772,3705384⟩,
  ⟨3415706,3705323⟩,
  ⟨3415639,3705261⟩,
  ⟨3415573,3705200⟩,
  ⟨3415507,3705139⟩,
  ⟨3415440,3705078⟩,
  ⟨3415374,3705017⟩,
  ⟨3415308,3704956⟩,
  ⟨3415241,3704895⟩,
  ⟨3415175,3704834⟩,
  ⟨3415109,3704773⟩,
  ⟨3415043,3704712⟩,
  ⟨3414976,3704651⟩,
  ⟨3414910,3704590⟩,
  ⟨3414844,3704529⟩,
  ⟨3414778,3704468⟩,
  ⟨3414711,3704407⟩,
  ⟨3414645,3704346⟩,
  ⟨3414579,3704285⟩,
  ⟨3414513,3704224⟩,
  ⟨3414447,3704163⟩,
  ⟨3414380,3704102⟩,
  ⟨3414314,3704041⟩,
  ⟨3414248,3703980⟩,
  ⟨3414182,3703919⟩
]

theorem screenA118500Block08288_08320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08288 screenA118500Boundary08320 screenA118500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8288 screenA118500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08320_08352 : List CellEndpoint := [
  ⟨3414116,3703858⟩,
  ⟨3414049,3703797⟩,
  ⟨3413983,3703736⟩,
  ⟨3413917,3703675⟩,
  ⟨3413851,3703614⟩,
  ⟨3413785,3703553⟩,
  ⟨3413719,3703492⟩,
  ⟨3413652,3703431⟩,
  ⟨3413586,3703371⟩,
  ⟨3413520,3703310⟩,
  ⟨3413454,3703249⟩,
  ⟨3413388,3703188⟩,
  ⟨3413322,3703127⟩,
  ⟨3413256,3703066⟩,
  ⟨3413190,3703005⟩,
  ⟨3413124,3702944⟩,
  ⟨3413057,3702884⟩,
  ⟨3412991,3702823⟩,
  ⟨3412925,3702762⟩,
  ⟨3412859,3702701⟩,
  ⟨3412793,3702640⟩,
  ⟨3412727,3702579⟩,
  ⟨3412661,3702519⟩,
  ⟨3412595,3702458⟩,
  ⟨3412529,3702397⟩,
  ⟨3412463,3702336⟩,
  ⟨3412397,3702275⟩,
  ⟨3412331,3702215⟩,
  ⟨3412265,3702154⟩,
  ⟨3412199,3702093⟩,
  ⟨3412133,3702032⟩,
  ⟨3412067,3701972⟩
]

theorem screenA118500Block08320_08352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08320 screenA118500Boundary08352 screenA118500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8320 screenA118500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08352_08384 : List CellEndpoint := [
  ⟨3412001,3701911⟩,
  ⟨3411935,3701850⟩,
  ⟨3411869,3701789⟩,
  ⟨3411803,3701729⟩,
  ⟨3411737,3701668⟩,
  ⟨3411671,3701607⟩,
  ⟨3411605,3701547⟩,
  ⟨3411539,3701486⟩,
  ⟨3411474,3701425⟩,
  ⟨3411408,3701364⟩,
  ⟨3411342,3701304⟩,
  ⟨3411276,3701243⟩,
  ⟨3411210,3701182⟩,
  ⟨3411144,3701122⟩,
  ⟨3411078,3701061⟩,
  ⟨3411012,3701000⟩,
  ⟨3410946,3700940⟩,
  ⟨3410880,3700879⟩,
  ⟨3410815,3700819⟩,
  ⟨3410749,3700758⟩,
  ⟨3410683,3700697⟩,
  ⟨3410617,3700637⟩,
  ⟨3410551,3700576⟩,
  ⟨3410485,3700516⟩,
  ⟨3410420,3700455⟩,
  ⟨3410354,3700394⟩,
  ⟨3410288,3700334⟩,
  ⟨3410222,3700273⟩,
  ⟨3410156,3700213⟩,
  ⟨3410091,3700152⟩,
  ⟨3410025,3700091⟩,
  ⟨3409959,3700031⟩
]

theorem screenA118500Block08352_08384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08352 screenA118500Boundary08384 screenA118500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8352 screenA118500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08384_08416 : List CellEndpoint := [
  ⟨3409893,3699970⟩,
  ⟨3409827,3699910⟩,
  ⟨3409762,3699849⟩,
  ⟨3409696,3699789⟩,
  ⟨3409630,3699728⟩,
  ⟨3409564,3699668⟩,
  ⟨3409499,3699607⟩,
  ⟨3409433,3699547⟩,
  ⟨3409367,3699486⟩,
  ⟨3409302,3699426⟩,
  ⟨3409236,3699365⟩,
  ⟨3409170,3699305⟩,
  ⟨3409104,3699244⟩,
  ⟨3409039,3699184⟩,
  ⟨3408973,3699123⟩,
  ⟨3408907,3699063⟩,
  ⟨3408842,3699003⟩,
  ⟨3408776,3698942⟩,
  ⟨3408710,3698882⟩,
  ⟨3408645,3698821⟩,
  ⟨3408579,3698761⟩,
  ⟨3408513,3698700⟩,
  ⟨3408448,3698640⟩,
  ⟨3408382,3698580⟩,
  ⟨3408317,3698519⟩,
  ⟨3408251,3698459⟩,
  ⟨3408185,3698399⟩,
  ⟨3408120,3698338⟩,
  ⟨3408054,3698278⟩,
  ⟨3407989,3698217⟩,
  ⟨3407923,3698157⟩,
  ⟨3407857,3698097⟩
]

theorem screenA118500Block08384_08416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08384 screenA118500Boundary08416 screenA118500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8384 screenA118500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08416_08448 : List CellEndpoint := [
  ⟨3407792,3698036⟩,
  ⟨3407726,3697976⟩,
  ⟨3407661,3697916⟩,
  ⟨3407595,3697855⟩,
  ⟨3407530,3697795⟩,
  ⟨3407464,3697735⟩,
  ⟨3407399,3697674⟩,
  ⟨3407333,3697614⟩,
  ⟨3407268,3697554⟩,
  ⟨3407202,3697494⟩,
  ⟨3407137,3697433⟩,
  ⟨3407071,3697373⟩,
  ⟨3407006,3697313⟩,
  ⟨3406940,3697253⟩,
  ⟨3406875,3697192⟩,
  ⟨3406809,3697132⟩,
  ⟨3406744,3697072⟩,
  ⟨3406678,3697012⟩,
  ⟨3406613,3696951⟩,
  ⟨3406547,3696891⟩,
  ⟨3406482,3696831⟩,
  ⟨3406416,3696771⟩,
  ⟨3406351,3696711⟩,
  ⟨3406286,3696650⟩,
  ⟨3406220,3696590⟩,
  ⟨3406155,3696530⟩,
  ⟨3406089,3696470⟩,
  ⟨3406024,3696410⟩,
  ⟨3405959,3696349⟩,
  ⟨3405893,3696289⟩,
  ⟨3405828,3696229⟩,
  ⟨3405762,3696169⟩
]

theorem screenA118500Block08416_08448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08416 screenA118500Boundary08448 screenA118500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8416 screenA118500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08448_08480 : List CellEndpoint := [
  ⟨3405697,3696109⟩,
  ⟨3405632,3696049⟩,
  ⟨3405566,3695989⟩,
  ⟨3405501,3695928⟩,
  ⟨3405436,3695868⟩,
  ⟨3405370,3695808⟩,
  ⟨3405305,3695748⟩,
  ⟨3405240,3695688⟩,
  ⟨3405174,3695628⟩,
  ⟨3405109,3695568⟩,
  ⟨3405044,3695508⟩,
  ⟨3404978,3695448⟩,
  ⟨3404913,3695388⟩,
  ⟨3404848,3695328⟩,
  ⟨3404783,3695268⟩,
  ⟨3404717,3695207⟩,
  ⟨3404652,3695147⟩,
  ⟨3404587,3695087⟩,
  ⟨3404522,3695027⟩,
  ⟨3404456,3694967⟩,
  ⟨3404391,3694907⟩,
  ⟨3404326,3694847⟩,
  ⟨3404261,3694787⟩,
  ⟨3404195,3694727⟩,
  ⟨3404130,3694667⟩,
  ⟨3404065,3694607⟩,
  ⟨3404000,3694547⟩,
  ⟨3403935,3694487⟩,
  ⟨3403869,3694427⟩,
  ⟨3403804,3694367⟩,
  ⟨3403739,3694308⟩,
  ⟨3403674,3694248⟩
]

theorem screenA118500Block08448_08480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08448 screenA118500Boundary08480 screenA118500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8448 screenA118500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08480_08512 : List CellEndpoint := [
  ⟨3403609,3694188⟩,
  ⟨3403543,3694128⟩,
  ⟨3403478,3694068⟩,
  ⟨3403413,3694008⟩,
  ⟨3403348,3693948⟩,
  ⟨3403283,3693888⟩,
  ⟨3403218,3693828⟩,
  ⟨3403153,3693768⟩,
  ⟨3403088,3693708⟩,
  ⟨3403022,3693648⟩,
  ⟨3402957,3693589⟩,
  ⟨3402892,3693529⟩,
  ⟨3402827,3693469⟩,
  ⟨3402762,3693409⟩,
  ⟨3402697,3693349⟩,
  ⟨3402632,3693289⟩,
  ⟨3402567,3693229⟩,
  ⟨3402502,3693170⟩,
  ⟨3402437,3693110⟩,
  ⟨3402372,3693050⟩,
  ⟨3402307,3692990⟩,
  ⟨3402242,3692930⟩,
  ⟨3402177,3692871⟩,
  ⟨3402112,3692811⟩,
  ⟨3402047,3692751⟩,
  ⟨3401982,3692691⟩,
  ⟨3401917,3692631⟩,
  ⟨3401852,3692572⟩,
  ⟨3401787,3692512⟩,
  ⟨3401722,3692452⟩,
  ⟨3401657,3692392⟩,
  ⟨3401592,3692333⟩
]

theorem screenA118500Block08480_08512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08480 screenA118500Boundary08512 screenA118500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8480 screenA118500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08512_08544 : List CellEndpoint := [
  ⟨3401527,3692273⟩,
  ⟨3401462,3692213⟩,
  ⟨3401397,3692153⟩,
  ⟨3401332,3692094⟩,
  ⟨3401267,3692034⟩,
  ⟨3401202,3691974⟩,
  ⟨3401137,3691915⟩,
  ⟨3401072,3691855⟩,
  ⟨3401007,3691795⟩,
  ⟨3400942,3691735⟩,
  ⟨3400877,3691676⟩,
  ⟨3400812,3691616⟩,
  ⟨3400748,3691556⟩,
  ⟨3400683,3691497⟩,
  ⟨3400618,3691437⟩,
  ⟨3400553,3691377⟩,
  ⟨3400488,3691318⟩,
  ⟨3400423,3691258⟩,
  ⟨3400358,3691199⟩,
  ⟨3400293,3691139⟩,
  ⟨3400229,3691079⟩,
  ⟨3400164,3691020⟩,
  ⟨3400099,3690960⟩,
  ⟨3400034,3690900⟩,
  ⟨3399969,3690841⟩,
  ⟨3399905,3690781⟩,
  ⟨3399840,3690722⟩,
  ⟨3399775,3690662⟩,
  ⟨3399710,3690603⟩,
  ⟨3399645,3690543⟩,
  ⟨3399581,3690483⟩,
  ⟨3399516,3690424⟩
]

theorem screenA118500Block08512_08544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08512 screenA118500Boundary08544 screenA118500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8512 screenA118500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08544_08576 : List CellEndpoint := [
  ⟨3399451,3690364⟩,
  ⟨3399386,3690305⟩,
  ⟨3399321,3690245⟩,
  ⟨3399257,3690186⟩,
  ⟨3399192,3690126⟩,
  ⟨3399127,3690067⟩,
  ⟨3399063,3690007⟩,
  ⟨3398998,3689948⟩,
  ⟨3398933,3689888⟩,
  ⟨3398868,3689829⟩,
  ⟨3398804,3689769⟩,
  ⟨3398739,3689710⟩,
  ⟨3398674,3689650⟩,
  ⟨3398610,3689591⟩,
  ⟨3398545,3689531⟩,
  ⟨3398480,3689472⟩,
  ⟨3398416,3689412⟩,
  ⟨3398351,3689353⟩,
  ⟨3398286,3689294⟩,
  ⟨3398222,3689234⟩,
  ⟨3398157,3689175⟩,
  ⟨3398092,3689115⟩,
  ⟨3398028,3689056⟩,
  ⟨3397963,3688996⟩,
  ⟨3397898,3688937⟩,
  ⟨3397834,3688878⟩,
  ⟨3397769,3688818⟩,
  ⟨3397705,3688759⟩,
  ⟨3397640,3688700⟩,
  ⟨3397575,3688640⟩,
  ⟨3397511,3688581⟩,
  ⟨3397446,3688521⟩
]

theorem screenA118500Block08544_08576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08544 screenA118500Boundary08576 screenA118500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8544 screenA118500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08576_08608 : List CellEndpoint := [
  ⟨3397382,3688462⟩,
  ⟨3397317,3688403⟩,
  ⟨3397252,3688343⟩,
  ⟨3397188,3688284⟩,
  ⟨3397123,3688225⟩,
  ⟨3397059,3688165⟩,
  ⟨3396994,3688106⟩,
  ⟨3396930,3688047⟩,
  ⟨3396865,3687987⟩,
  ⟨3396801,3687928⟩,
  ⟨3396736,3687869⟩,
  ⟨3396672,3687810⟩,
  ⟨3396607,3687750⟩,
  ⟨3396543,3687691⟩,
  ⟨3396478,3687632⟩,
  ⟨3396414,3687573⟩,
  ⟨3396349,3687513⟩,
  ⟨3396285,3687454⟩,
  ⟨3396220,3687395⟩,
  ⟨3396156,3687336⟩,
  ⟨3396091,3687276⟩,
  ⟨3396027,3687217⟩,
  ⟨3395962,3687158⟩,
  ⟨3395898,3687099⟩,
  ⟨3395834,3687039⟩,
  ⟨3395769,3686980⟩,
  ⟨3395705,3686921⟩,
  ⟨3395640,3686862⟩,
  ⟨3395576,3686803⟩,
  ⟨3395512,3686744⟩,
  ⟨3395447,3686684⟩,
  ⟨3395383,3686625⟩
]

theorem screenA118500Block08576_08608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08576 screenA118500Boundary08608 screenA118500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8576 screenA118500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08608_08640 : List CellEndpoint := [
  ⟨3395318,3686566⟩,
  ⟨3395254,3686507⟩,
  ⟨3395190,3686448⟩,
  ⟨3395125,3686389⟩,
  ⟨3395061,3686329⟩,
  ⟨3394997,3686270⟩,
  ⟨3394932,3686211⟩,
  ⟨3394868,3686152⟩,
  ⟨3394804,3686093⟩,
  ⟨3394739,3686034⟩,
  ⟨3394675,3685975⟩,
  ⟨3394611,3685916⟩,
  ⟨3394546,3685857⟩,
  ⟨3394482,3685798⟩,
  ⟨3394418,3685738⟩,
  ⟨3394353,3685679⟩,
  ⟨3394289,3685620⟩,
  ⟨3394225,3685561⟩,
  ⟨3394161,3685502⟩,
  ⟨3394096,3685443⟩,
  ⟨3394032,3685384⟩,
  ⟨3393968,3685325⟩,
  ⟨3393904,3685266⟩,
  ⟨3393839,3685207⟩,
  ⟨3393775,3685148⟩,
  ⟨3393711,3685089⟩,
  ⟨3393647,3685030⟩,
  ⟨3393582,3684971⟩,
  ⟨3393518,3684912⟩,
  ⟨3393454,3684853⟩,
  ⟨3393390,3684794⟩,
  ⟨3393326,3684735⟩
]

theorem screenA118500Block08608_08640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08608 screenA118500Boundary08640 screenA118500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8608 screenA118500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08640_08672 : List CellEndpoint := [
  ⟨3393261,3684676⟩,
  ⟨3393197,3684617⟩,
  ⟨3393133,3684558⟩,
  ⟨3393069,3684499⟩,
  ⟨3393005,3684440⟩,
  ⟨3392941,3684381⟩,
  ⟨3392876,3684323⟩,
  ⟨3392812,3684264⟩,
  ⟨3392748,3684205⟩,
  ⟨3392684,3684146⟩,
  ⟨3392620,3684087⟩,
  ⟨3392556,3684028⟩,
  ⟨3392492,3683969⟩,
  ⟨3392428,3683910⟩,
  ⟨3392364,3683851⟩,
  ⟨3392299,3683792⟩,
  ⟨3392235,3683734⟩,
  ⟨3392171,3683675⟩,
  ⟨3392107,3683616⟩,
  ⟨3392043,3683557⟩,
  ⟨3391979,3683498⟩,
  ⟨3391915,3683439⟩,
  ⟨3391851,3683380⟩,
  ⟨3391787,3683322⟩,
  ⟨3391723,3683263⟩,
  ⟨3391659,3683204⟩,
  ⟨3391595,3683145⟩,
  ⟨3391531,3683086⟩,
  ⟨3391467,3683028⟩,
  ⟨3391403,3682969⟩,
  ⟨3391339,3682910⟩,
  ⟨3391275,3682851⟩
]

theorem screenA118500Block08640_08672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08640 screenA118500Boundary08672 screenA118500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8640 screenA118500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08672_08704 : List CellEndpoint := [
  ⟨3391211,3682792⟩,
  ⟨3391147,3682734⟩,
  ⟨3391083,3682675⟩,
  ⟨3391019,3682616⟩,
  ⟨3390955,3682557⟩,
  ⟨3390891,3682499⟩,
  ⟨3390827,3682440⟩,
  ⟨3390763,3682381⟩,
  ⟨3390699,3682322⟩,
  ⟨3390635,3682264⟩,
  ⟨3390571,3682205⟩,
  ⟨3390507,3682146⟩,
  ⟨3390443,3682088⟩,
  ⟨3390379,3682029⟩,
  ⟨3390315,3681970⟩,
  ⟨3390251,3681912⟩,
  ⟨3390188,3681853⟩,
  ⟨3390124,3681794⟩,
  ⟨3390060,3681736⟩,
  ⟨3389996,3681677⟩,
  ⟨3389932,3681618⟩,
  ⟨3389868,3681560⟩,
  ⟨3389804,3681501⟩,
  ⟨3389740,3681442⟩,
  ⟨3389677,3681384⟩,
  ⟨3389613,3681325⟩,
  ⟨3389549,3681266⟩,
  ⟨3389485,3681208⟩,
  ⟨3389421,3681149⟩,
  ⟨3389357,3681091⟩,
  ⟨3389294,3681032⟩,
  ⟨3389230,3680973⟩
]

theorem screenA118500Block08672_08704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08672 screenA118500Boundary08704 screenA118500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8672 screenA118500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08192_08256 : List CellEndpoint := screenA118500Rows08192_08224++screenA118500Rows08224_08256
theorem screenA118500Block08192_08256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary08256 screenA118500Rows08192_08256 :=
  screenA118500Block08192_08224.append screenA118500Block08224_08256

def screenA118500Rows08256_08320 : List CellEndpoint := screenA118500Rows08256_08288++screenA118500Rows08288_08320
theorem screenA118500Block08256_08320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08256 screenA118500Boundary08320 screenA118500Rows08256_08320 :=
  screenA118500Block08256_08288.append screenA118500Block08288_08320

def screenA118500Rows08192_08320 : List CellEndpoint := screenA118500Rows08192_08256++screenA118500Rows08256_08320
theorem screenA118500Block08192_08320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary08320 screenA118500Rows08192_08320 :=
  screenA118500Block08192_08256.append screenA118500Block08256_08320

def screenA118500Rows08320_08384 : List CellEndpoint := screenA118500Rows08320_08352++screenA118500Rows08352_08384
theorem screenA118500Block08320_08384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08320 screenA118500Boundary08384 screenA118500Rows08320_08384 :=
  screenA118500Block08320_08352.append screenA118500Block08352_08384

def screenA118500Rows08384_08448 : List CellEndpoint := screenA118500Rows08384_08416++screenA118500Rows08416_08448
theorem screenA118500Block08384_08448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08384 screenA118500Boundary08448 screenA118500Rows08384_08448 :=
  screenA118500Block08384_08416.append screenA118500Block08416_08448

def screenA118500Rows08320_08448 : List CellEndpoint := screenA118500Rows08320_08384++screenA118500Rows08384_08448
theorem screenA118500Block08320_08448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08320 screenA118500Boundary08448 screenA118500Rows08320_08448 :=
  screenA118500Block08320_08384.append screenA118500Block08384_08448

def screenA118500Rows08192_08448 : List CellEndpoint := screenA118500Rows08192_08320++screenA118500Rows08320_08448
theorem screenA118500Block08192_08448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary08448 screenA118500Rows08192_08448 :=
  screenA118500Block08192_08320.append screenA118500Block08320_08448

def screenA118500Rows08448_08512 : List CellEndpoint := screenA118500Rows08448_08480++screenA118500Rows08480_08512
theorem screenA118500Block08448_08512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08448 screenA118500Boundary08512 screenA118500Rows08448_08512 :=
  screenA118500Block08448_08480.append screenA118500Block08480_08512

def screenA118500Rows08512_08576 : List CellEndpoint := screenA118500Rows08512_08544++screenA118500Rows08544_08576
theorem screenA118500Block08512_08576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08512 screenA118500Boundary08576 screenA118500Rows08512_08576 :=
  screenA118500Block08512_08544.append screenA118500Block08544_08576

def screenA118500Rows08448_08576 : List CellEndpoint := screenA118500Rows08448_08512++screenA118500Rows08512_08576
theorem screenA118500Block08448_08576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08448 screenA118500Boundary08576 screenA118500Rows08448_08576 :=
  screenA118500Block08448_08512.append screenA118500Block08512_08576

def screenA118500Rows08576_08640 : List CellEndpoint := screenA118500Rows08576_08608++screenA118500Rows08608_08640
theorem screenA118500Block08576_08640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08576 screenA118500Boundary08640 screenA118500Rows08576_08640 :=
  screenA118500Block08576_08608.append screenA118500Block08608_08640

def screenA118500Rows08640_08704 : List CellEndpoint := screenA118500Rows08640_08672++screenA118500Rows08672_08704
theorem screenA118500Block08640_08704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08640 screenA118500Boundary08704 screenA118500Rows08640_08704 :=
  screenA118500Block08640_08672.append screenA118500Block08672_08704

def screenA118500Rows08576_08704 : List CellEndpoint := screenA118500Rows08576_08640++screenA118500Rows08640_08704
theorem screenA118500Block08576_08704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08576 screenA118500Boundary08704 screenA118500Rows08576_08704 :=
  screenA118500Block08576_08640.append screenA118500Block08640_08704

def screenA118500Rows08448_08704 : List CellEndpoint := screenA118500Rows08448_08576++screenA118500Rows08576_08704
theorem screenA118500Block08448_08704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08448 screenA118500Boundary08704 screenA118500Rows08448_08704 :=
  screenA118500Block08448_08576.append screenA118500Block08576_08704

def screenA118500Rows08192_08704 : List CellEndpoint := screenA118500Rows08192_08448++screenA118500Rows08448_08704
theorem screenA118500Block08192_08704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary08704 screenA118500Rows08192_08704 :=
  screenA118500Block08192_08448.append screenA118500Block08448_08704

end V8.RealModel.ScreenGrid
