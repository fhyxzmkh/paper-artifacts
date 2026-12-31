import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows14336_14368 : List CellEndpoint := [
  ⟨3373915,3671410⟩,
  ⟨3373875,3671374⟩,
  ⟨3373836,3671338⟩,
  ⟨3373796,3671303⟩,
  ⟨3373756,3671267⟩,
  ⟨3373716,3671231⟩,
  ⟨3373676,3671196⟩,
  ⟨3373636,3671160⟩,
  ⟨3373596,3671125⟩,
  ⟨3373556,3671089⟩,
  ⟨3373516,3671053⟩,
  ⟨3373476,3671018⟩,
  ⟨3373436,3670982⟩,
  ⟨3373396,3670946⟩,
  ⟨3373356,3670911⟩,
  ⟨3373316,3670875⟩,
  ⟨3373276,3670840⟩,
  ⟨3373236,3670804⟩,
  ⟨3373196,3670768⟩,
  ⟨3373156,3670733⟩,
  ⟨3373116,3670697⟩,
  ⟨3373076,3670662⟩,
  ⟨3373037,3670626⟩,
  ⟨3372997,3670590⟩,
  ⟨3372957,3670555⟩,
  ⟨3372917,3670519⟩,
  ⟨3372877,3670484⟩,
  ⟨3372837,3670448⟩,
  ⟨3372797,3670412⟩,
  ⟨3372757,3670377⟩,
  ⟨3372717,3670341⟩,
  ⟨3372677,3670306⟩
]

theorem screenA294200Block14336_14368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary14368 screenA294200Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14336 screenA294200Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14368_14400 : List CellEndpoint := [
  ⟨3372637,3670270⟩,
  ⟨3372597,3670234⟩,
  ⟨3372558,3670199⟩,
  ⟨3372518,3670163⟩,
  ⟨3372478,3670128⟩,
  ⟨3372438,3670092⟩,
  ⟨3372398,3670057⟩,
  ⟨3372358,3670021⟩,
  ⟨3372318,3669985⟩,
  ⟨3372278,3669950⟩,
  ⟨3372238,3669914⟩,
  ⟨3372199,3669879⟩,
  ⟨3372159,3669843⟩,
  ⟨3372119,3669808⟩,
  ⟨3372079,3669772⟩,
  ⟨3372039,3669737⟩,
  ⟨3371999,3669701⟩,
  ⟨3371959,3669666⟩,
  ⟨3371919,3669630⟩,
  ⟨3371880,3669594⟩,
  ⟨3371840,3669559⟩,
  ⟨3371800,3669523⟩,
  ⟨3371760,3669488⟩,
  ⟨3371720,3669452⟩,
  ⟨3371680,3669417⟩,
  ⟨3371640,3669381⟩,
  ⟨3371600,3669346⟩,
  ⟨3371561,3669310⟩,
  ⟨3371521,3669275⟩,
  ⟨3371481,3669239⟩,
  ⟨3371441,3669204⟩,
  ⟨3371401,3669168⟩
]

theorem screenA294200Block14368_14400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14368 screenA294200Boundary14400 screenA294200Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14368 screenA294200Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14400_14432 : List CellEndpoint := [
  ⟨3371361,3669133⟩,
  ⟨3371322,3669097⟩,
  ⟨3371282,3669062⟩,
  ⟨3371242,3669026⟩,
  ⟨3371202,3668991⟩,
  ⟨3371162,3668955⟩,
  ⟨3371122,3668920⟩,
  ⟨3371082,3668884⟩,
  ⟨3371043,3668849⟩,
  ⟨3371003,3668813⟩,
  ⟨3370963,3668778⟩,
  ⟨3370923,3668742⟩,
  ⟨3370883,3668707⟩,
  ⟨3370844,3668671⟩,
  ⟨3370804,3668636⟩,
  ⟨3370764,3668600⟩,
  ⟨3370724,3668565⟩,
  ⟨3370684,3668529⟩,
  ⟨3370644,3668494⟩,
  ⟨3370605,3668458⟩,
  ⟨3370565,3668423⟩,
  ⟨3370525,3668387⟩,
  ⟨3370485,3668352⟩,
  ⟨3370445,3668316⟩,
  ⟨3370406,3668281⟩,
  ⟨3370366,3668246⟩,
  ⟨3370326,3668210⟩,
  ⟨3370286,3668175⟩,
  ⟨3370247,3668139⟩,
  ⟨3370207,3668104⟩,
  ⟨3370167,3668068⟩,
  ⟨3370127,3668033⟩
]

theorem screenA294200Block14400_14432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14400 screenA294200Boundary14432 screenA294200Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14400 screenA294200Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14432_14464 : List CellEndpoint := [
  ⟨3370087,3667997⟩,
  ⟨3370048,3667962⟩,
  ⟨3370008,3667927⟩,
  ⟨3369968,3667891⟩,
  ⟨3369928,3667856⟩,
  ⟨3369889,3667820⟩,
  ⟨3369849,3667785⟩,
  ⟨3369809,3667749⟩,
  ⟨3369769,3667714⟩,
  ⟨3369730,3667678⟩,
  ⟨3369690,3667643⟩,
  ⟨3369650,3667608⟩,
  ⟨3369610,3667572⟩,
  ⟨3369571,3667537⟩,
  ⟨3369531,3667501⟩,
  ⟨3369491,3667466⟩,
  ⟨3369451,3667431⟩,
  ⟨3369412,3667395⟩,
  ⟨3369372,3667360⟩,
  ⟨3369332,3667324⟩,
  ⟨3369292,3667289⟩,
  ⟨3369253,3667254⟩,
  ⟨3369213,3667218⟩,
  ⟨3369173,3667183⟩,
  ⟨3369133,3667147⟩,
  ⟨3369094,3667112⟩,
  ⟨3369054,3667077⟩,
  ⟨3369014,3667041⟩,
  ⟨3368975,3667006⟩,
  ⟨3368935,3666970⟩,
  ⟨3368895,3666935⟩,
  ⟨3368855,3666900⟩
]

theorem screenA294200Block14432_14464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14432 screenA294200Boundary14464 screenA294200Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14432 screenA294200Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14464_14496 : List CellEndpoint := [
  ⟨3368816,3666864⟩,
  ⟨3368776,3666829⟩,
  ⟨3368736,3666794⟩,
  ⟨3368697,3666758⟩,
  ⟨3368657,3666723⟩,
  ⟨3368617,3666688⟩,
  ⟨3368578,3666652⟩,
  ⟨3368538,3666617⟩,
  ⟨3368498,3666581⟩,
  ⟨3368458,3666546⟩,
  ⟨3368419,3666511⟩,
  ⟨3368379,3666475⟩,
  ⟨3368339,3666440⟩,
  ⟨3368300,3666405⟩,
  ⟨3368260,3666369⟩,
  ⟨3368220,3666334⟩,
  ⟨3368181,3666299⟩,
  ⟨3368141,3666263⟩,
  ⟨3368101,3666228⟩,
  ⟨3368062,3666193⟩,
  ⟨3368022,3666157⟩,
  ⟨3367982,3666122⟩,
  ⟨3367943,3666087⟩,
  ⟨3367903,3666051⟩,
  ⟨3367863,3666016⟩,
  ⟨3367824,3665981⟩,
  ⟨3367784,3665945⟩,
  ⟨3367744,3665910⟩,
  ⟨3367705,3665875⟩,
  ⟨3367665,3665839⟩,
  ⟨3367626,3665804⟩,
  ⟨3367586,3665769⟩
]

theorem screenA294200Block14464_14496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14464 screenA294200Boundary14496 screenA294200Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14464 screenA294200Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14496_14528 : List CellEndpoint := [
  ⟨3367546,3665734⟩,
  ⟨3367507,3665698⟩,
  ⟨3367467,3665663⟩,
  ⟨3367427,3665628⟩,
  ⟨3367388,3665592⟩,
  ⟨3367348,3665557⟩,
  ⟨3367309,3665522⟩,
  ⟨3367269,3665486⟩,
  ⟨3367229,3665451⟩,
  ⟨3367190,3665416⟩,
  ⟨3367150,3665381⟩,
  ⟨3367110,3665345⟩,
  ⟨3367071,3665310⟩,
  ⟨3367031,3665275⟩,
  ⟨3366992,3665239⟩,
  ⟨3366952,3665204⟩,
  ⟨3366912,3665169⟩,
  ⟨3366873,3665134⟩,
  ⟨3366833,3665098⟩,
  ⟨3366794,3665063⟩,
  ⟨3366754,3665028⟩,
  ⟨3366714,3664993⟩,
  ⟨3366675,3664957⟩,
  ⟨3366635,3664922⟩,
  ⟨3366596,3664887⟩,
  ⟨3366556,3664852⟩,
  ⟨3366516,3664816⟩,
  ⟨3366477,3664781⟩,
  ⟨3366437,3664746⟩,
  ⟨3366398,3664711⟩,
  ⟨3366358,3664675⟩,
  ⟨3366318,3664640⟩
]

theorem screenA294200Block14496_14528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14496 screenA294200Boundary14528 screenA294200Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14496 screenA294200Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14528_14560 : List CellEndpoint := [
  ⟨3366279,3664605⟩,
  ⟨3366239,3664570⟩,
  ⟨3366200,3664534⟩,
  ⟨3366160,3664499⟩,
  ⟨3366121,3664464⟩,
  ⟨3366081,3664429⟩,
  ⟨3366041,3664394⟩,
  ⟨3366002,3664358⟩,
  ⟨3365962,3664323⟩,
  ⟨3365923,3664288⟩,
  ⟨3365883,3664253⟩,
  ⟨3365844,3664217⟩,
  ⟨3365804,3664182⟩,
  ⟨3365765,3664147⟩,
  ⟨3365725,3664112⟩,
  ⟨3365686,3664077⟩,
  ⟨3365646,3664041⟩,
  ⟨3365606,3664006⟩,
  ⟨3365567,3663971⟩,
  ⟨3365527,3663936⟩,
  ⟨3365488,3663901⟩,
  ⟨3365448,3663865⟩,
  ⟨3365409,3663830⟩,
  ⟨3365369,3663795⟩,
  ⟨3365330,3663760⟩,
  ⟨3365290,3663725⟩,
  ⟨3365251,3663689⟩,
  ⟨3365211,3663654⟩,
  ⟨3365172,3663619⟩,
  ⟨3365132,3663584⟩,
  ⟨3365093,3663549⟩,
  ⟨3365053,3663514⟩
]

theorem screenA294200Block14528_14560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14528 screenA294200Boundary14560 screenA294200Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14528 screenA294200Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14560_14592 : List CellEndpoint := [
  ⟨3365013,3663478⟩,
  ⟨3364974,3663443⟩,
  ⟨3364934,3663408⟩,
  ⟨3364895,3663373⟩,
  ⟨3364855,3663338⟩,
  ⟨3364816,3663303⟩,
  ⟨3364776,3663267⟩,
  ⟨3364737,3663232⟩,
  ⟨3364697,3663197⟩,
  ⟨3364658,3663162⟩,
  ⟨3364618,3663127⟩,
  ⟨3364579,3663092⟩,
  ⟨3364539,3663057⟩,
  ⟨3364500,3663021⟩,
  ⟨3364461,3662986⟩,
  ⟨3364421,3662951⟩,
  ⟨3364382,3662916⟩,
  ⟨3364342,3662881⟩,
  ⟨3364303,3662846⟩,
  ⟨3364263,3662811⟩,
  ⟨3364224,3662775⟩,
  ⟨3364184,3662740⟩,
  ⟨3364145,3662705⟩,
  ⟨3364105,3662670⟩,
  ⟨3364066,3662635⟩,
  ⟨3364026,3662600⟩,
  ⟨3363987,3662565⟩,
  ⟨3363947,3662530⟩,
  ⟨3363908,3662495⟩,
  ⟨3363869,3662459⟩,
  ⟨3363829,3662424⟩,
  ⟨3363790,3662389⟩
]

theorem screenA294200Block14560_14592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14560 screenA294200Boundary14592 screenA294200Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14560 screenA294200Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14592_14624 : List CellEndpoint := [
  ⟨3363750,3662354⟩,
  ⟨3363711,3662319⟩,
  ⟨3363671,3662284⟩,
  ⟨3363632,3662249⟩,
  ⟨3363592,3662214⟩,
  ⟨3363553,3662179⟩,
  ⟨3363514,3662144⟩,
  ⟨3363474,3662108⟩,
  ⟨3363435,3662073⟩,
  ⟨3363395,3662038⟩,
  ⟨3363356,3662003⟩,
  ⟨3363316,3661968⟩,
  ⟨3363277,3661933⟩,
  ⟨3363238,3661898⟩,
  ⟨3363198,3661863⟩,
  ⟨3363159,3661828⟩,
  ⟨3363119,3661793⟩,
  ⟨3363080,3661758⟩,
  ⟨3363041,3661723⟩,
  ⟨3363001,3661688⟩,
  ⟨3362962,3661653⟩,
  ⟨3362922,3661617⟩,
  ⟨3362883,3661582⟩,
  ⟨3362844,3661547⟩,
  ⟨3362804,3661512⟩,
  ⟨3362765,3661477⟩,
  ⟨3362725,3661442⟩,
  ⟨3362686,3661407⟩,
  ⟨3362647,3661372⟩,
  ⟨3362607,3661337⟩,
  ⟨3362568,3661302⟩,
  ⟨3362529,3661267⟩
]

theorem screenA294200Block14592_14624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14592 screenA294200Boundary14624 screenA294200Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14592 screenA294200Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14624_14656 : List CellEndpoint := [
  ⟨3362489,3661232⟩,
  ⟨3362450,3661197⟩,
  ⟨3362410,3661162⟩,
  ⟨3362371,3661127⟩,
  ⟨3362332,3661092⟩,
  ⟨3362292,3661057⟩,
  ⟨3362253,3661022⟩,
  ⟨3362214,3660987⟩,
  ⟨3362174,3660952⟩,
  ⟨3362135,3660917⟩,
  ⟨3362096,3660882⟩,
  ⟨3362056,3660847⟩,
  ⟨3362017,3660812⟩,
  ⟨3361977,3660777⟩,
  ⟨3361938,3660742⟩,
  ⟨3361899,3660707⟩,
  ⟨3361859,3660672⟩,
  ⟨3361820,3660637⟩,
  ⟨3361781,3660602⟩,
  ⟨3361741,3660567⟩,
  ⟨3361702,3660532⟩,
  ⟨3361663,3660497⟩,
  ⟨3361623,3660462⟩,
  ⟨3361584,3660427⟩,
  ⟨3361545,3660392⟩,
  ⟨3361505,3660357⟩,
  ⟨3361466,3660322⟩,
  ⟨3361427,3660287⟩,
  ⟨3361387,3660252⟩,
  ⟨3361348,3660217⟩,
  ⟨3361309,3660182⟩,
  ⟨3361270,3660147⟩
]

theorem screenA294200Block14624_14656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14624 screenA294200Boundary14656 screenA294200Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14624 screenA294200Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14656_14688 : List CellEndpoint := [
  ⟨3361230,3660112⟩,
  ⟨3361191,3660077⟩,
  ⟨3361152,3660042⟩,
  ⟨3361112,3660007⟩,
  ⟨3361073,3659972⟩,
  ⟨3361034,3659937⟩,
  ⟨3360994,3659902⟩,
  ⟨3360955,3659867⟩,
  ⟨3360916,3659832⟩,
  ⟨3360876,3659797⟩,
  ⟨3360837,3659762⟩,
  ⟨3360798,3659727⟩,
  ⟨3360759,3659693⟩,
  ⟨3360719,3659658⟩,
  ⟨3360680,3659623⟩,
  ⟨3360641,3659588⟩,
  ⟨3360601,3659553⟩,
  ⟨3360562,3659518⟩,
  ⟨3360523,3659483⟩,
  ⟨3360484,3659448⟩,
  ⟨3360444,3659413⟩,
  ⟨3360405,3659378⟩,
  ⟨3360366,3659343⟩,
  ⟨3360327,3659308⟩,
  ⟨3360287,3659273⟩,
  ⟨3360248,3659238⟩,
  ⟨3360209,3659204⟩,
  ⟨3360170,3659169⟩,
  ⟨3360130,3659134⟩,
  ⟨3360091,3659099⟩,
  ⟨3360052,3659064⟩,
  ⟨3360013,3659029⟩
]

theorem screenA294200Block14656_14688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14656 screenA294200Boundary14688 screenA294200Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14656 screenA294200Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14688_14720 : List CellEndpoint := [
  ⟨3359973,3658994⟩,
  ⟨3359934,3658959⟩,
  ⟨3359895,3658924⟩,
  ⟨3359856,3658889⟩,
  ⟨3359816,3658855⟩,
  ⟨3359777,3658820⟩,
  ⟨3359738,3658785⟩,
  ⟨3359699,3658750⟩,
  ⟨3359659,3658715⟩,
  ⟨3359620,3658680⟩,
  ⟨3359581,3658645⟩,
  ⟨3359542,3658610⟩,
  ⟨3359503,3658575⟩,
  ⟨3359463,3658541⟩,
  ⟨3359424,3658506⟩,
  ⟨3359385,3658471⟩,
  ⟨3359346,3658436⟩,
  ⟨3359306,3658401⟩,
  ⟨3359267,3658366⟩,
  ⟨3359228,3658331⟩,
  ⟨3359189,3658297⟩,
  ⟨3359150,3658262⟩,
  ⟨3359110,3658227⟩,
  ⟨3359071,3658192⟩,
  ⟨3359032,3658157⟩,
  ⟨3358993,3658122⟩,
  ⟨3358954,3658087⟩,
  ⟨3358914,3658053⟩,
  ⟨3358875,3658018⟩,
  ⟨3358836,3657983⟩,
  ⟨3358797,3657948⟩,
  ⟨3358758,3657913⟩
]

theorem screenA294200Block14688_14720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14688 screenA294200Boundary14720 screenA294200Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14688 screenA294200Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14720_14752 : List CellEndpoint := [
  ⟨3358718,3657878⟩,
  ⟨3358679,3657844⟩,
  ⟨3358640,3657809⟩,
  ⟨3358601,3657774⟩,
  ⟨3358562,3657739⟩,
  ⟨3358523,3657704⟩,
  ⟨3358483,3657669⟩,
  ⟨3358444,3657635⟩,
  ⟨3358405,3657600⟩,
  ⟨3358366,3657565⟩,
  ⟨3358327,3657530⟩,
  ⟨3358288,3657495⟩,
  ⟨3358248,3657461⟩,
  ⟨3358209,3657426⟩,
  ⟨3358170,3657391⟩,
  ⟨3358131,3657356⟩,
  ⟨3358092,3657321⟩,
  ⟨3358053,3657287⟩,
  ⟨3358013,3657252⟩,
  ⟨3357974,3657217⟩,
  ⟨3357935,3657182⟩,
  ⟨3357896,3657147⟩,
  ⟨3357857,3657113⟩,
  ⟨3357818,3657078⟩,
  ⟨3357779,3657043⟩,
  ⟨3357739,3657008⟩,
  ⟨3357700,3656973⟩,
  ⟨3357661,3656939⟩,
  ⟨3357622,3656904⟩,
  ⟨3357583,3656869⟩,
  ⟨3357544,3656834⟩,
  ⟨3357505,3656800⟩
]

theorem screenA294200Block14720_14752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14720 screenA294200Boundary14752 screenA294200Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14720 screenA294200Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14752_14784 : List CellEndpoint := [
  ⟨3357466,3656765⟩,
  ⟨3357426,3656730⟩,
  ⟨3357387,3656695⟩,
  ⟨3357348,3656660⟩,
  ⟨3357309,3656626⟩,
  ⟨3357270,3656591⟩,
  ⟨3357231,3656556⟩,
  ⟨3357192,3656521⟩,
  ⟨3357153,3656487⟩,
  ⟨3357114,3656452⟩,
  ⟨3357075,3656417⟩,
  ⟨3357035,3656382⟩,
  ⟨3356996,3656348⟩,
  ⟨3356957,3656313⟩,
  ⟨3356918,3656278⟩,
  ⟨3356879,3656243⟩,
  ⟨3356840,3656209⟩,
  ⟨3356801,3656174⟩,
  ⟨3356762,3656139⟩,
  ⟨3356723,3656105⟩,
  ⟨3356684,3656070⟩,
  ⟨3356645,3656035⟩,
  ⟨3356606,3656000⟩,
  ⟨3356566,3655966⟩,
  ⟨3356527,3655931⟩,
  ⟨3356488,3655896⟩,
  ⟨3356449,3655862⟩,
  ⟨3356410,3655827⟩,
  ⟨3356371,3655792⟩,
  ⟨3356332,3655757⟩,
  ⟨3356293,3655723⟩,
  ⟨3356254,3655688⟩
]

theorem screenA294200Block14752_14784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14752 screenA294200Boundary14784 screenA294200Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14752 screenA294200Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14784_14816 : List CellEndpoint := [
  ⟨3356215,3655653⟩,
  ⟨3356176,3655619⟩,
  ⟨3356137,3655584⟩,
  ⟨3356098,3655549⟩,
  ⟨3356059,3655514⟩,
  ⟨3356020,3655480⟩,
  ⟨3355981,3655445⟩,
  ⟨3355942,3655410⟩,
  ⟨3355902,3655376⟩,
  ⟨3355863,3655341⟩,
  ⟨3355824,3655306⟩,
  ⟨3355785,3655272⟩,
  ⟨3355746,3655237⟩,
  ⟨3355707,3655202⟩,
  ⟨3355668,3655168⟩,
  ⟨3355629,3655133⟩,
  ⟨3355590,3655098⟩,
  ⟨3355551,3655064⟩,
  ⟨3355512,3655029⟩,
  ⟨3355473,3654994⟩,
  ⟨3355434,3654960⟩,
  ⟨3355395,3654925⟩,
  ⟨3355356,3654890⟩,
  ⟨3355317,3654856⟩,
  ⟨3355278,3654821⟩,
  ⟨3355239,3654786⟩,
  ⟨3355200,3654752⟩,
  ⟨3355161,3654717⟩,
  ⟨3355122,3654682⟩,
  ⟨3355083,3654648⟩,
  ⟨3355044,3654613⟩,
  ⟨3355005,3654579⟩
]

theorem screenA294200Block14784_14816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14784 screenA294200Boundary14816 screenA294200Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14784 screenA294200Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14816_14848 : List CellEndpoint := [
  ⟨3354966,3654544⟩,
  ⟨3354927,3654509⟩,
  ⟨3354888,3654475⟩,
  ⟨3354849,3654440⟩,
  ⟨3354810,3654405⟩,
  ⟨3354771,3654371⟩,
  ⟨3354732,3654336⟩,
  ⟨3354693,3654301⟩,
  ⟨3354654,3654267⟩,
  ⟨3354615,3654232⟩,
  ⟨3354576,3654198⟩,
  ⟨3354537,3654163⟩,
  ⟨3354498,3654128⟩,
  ⟨3354459,3654094⟩,
  ⟨3354421,3654059⟩,
  ⟨3354382,3654025⟩,
  ⟨3354343,3653990⟩,
  ⟨3354304,3653955⟩,
  ⟨3354265,3653921⟩,
  ⟨3354226,3653886⟩,
  ⟨3354187,3653852⟩,
  ⟨3354148,3653817⟩,
  ⟨3354109,3653782⟩,
  ⟨3354070,3653748⟩,
  ⟨3354031,3653713⟩,
  ⟨3353992,3653679⟩,
  ⟨3353953,3653644⟩,
  ⟨3353914,3653609⟩,
  ⟨3353875,3653575⟩,
  ⟨3353836,3653540⟩,
  ⟨3353797,3653506⟩,
  ⟨3353759,3653471⟩
]

theorem screenA294200Block14816_14848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14816 screenA294200Boundary14848 screenA294200Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 14816 screenA294200Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows14336_14400 : List CellEndpoint := screenA294200Rows14336_14368++screenA294200Rows14368_14400
theorem screenA294200Block14336_14400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary14400 screenA294200Rows14336_14400 :=
  screenA294200Block14336_14368.append screenA294200Block14368_14400

def screenA294200Rows14400_14464 : List CellEndpoint := screenA294200Rows14400_14432++screenA294200Rows14432_14464
theorem screenA294200Block14400_14464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14400 screenA294200Boundary14464 screenA294200Rows14400_14464 :=
  screenA294200Block14400_14432.append screenA294200Block14432_14464

def screenA294200Rows14336_14464 : List CellEndpoint := screenA294200Rows14336_14400++screenA294200Rows14400_14464
theorem screenA294200Block14336_14464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary14464 screenA294200Rows14336_14464 :=
  screenA294200Block14336_14400.append screenA294200Block14400_14464

def screenA294200Rows14464_14528 : List CellEndpoint := screenA294200Rows14464_14496++screenA294200Rows14496_14528
theorem screenA294200Block14464_14528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14464 screenA294200Boundary14528 screenA294200Rows14464_14528 :=
  screenA294200Block14464_14496.append screenA294200Block14496_14528

def screenA294200Rows14528_14592 : List CellEndpoint := screenA294200Rows14528_14560++screenA294200Rows14560_14592
theorem screenA294200Block14528_14592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14528 screenA294200Boundary14592 screenA294200Rows14528_14592 :=
  screenA294200Block14528_14560.append screenA294200Block14560_14592

def screenA294200Rows14464_14592 : List CellEndpoint := screenA294200Rows14464_14528++screenA294200Rows14528_14592
theorem screenA294200Block14464_14592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14464 screenA294200Boundary14592 screenA294200Rows14464_14592 :=
  screenA294200Block14464_14528.append screenA294200Block14528_14592

def screenA294200Rows14336_14592 : List CellEndpoint := screenA294200Rows14336_14464++screenA294200Rows14464_14592
theorem screenA294200Block14336_14592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary14592 screenA294200Rows14336_14592 :=
  screenA294200Block14336_14464.append screenA294200Block14464_14592

def screenA294200Rows14592_14656 : List CellEndpoint := screenA294200Rows14592_14624++screenA294200Rows14624_14656
theorem screenA294200Block14592_14656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14592 screenA294200Boundary14656 screenA294200Rows14592_14656 :=
  screenA294200Block14592_14624.append screenA294200Block14624_14656

def screenA294200Rows14656_14720 : List CellEndpoint := screenA294200Rows14656_14688++screenA294200Rows14688_14720
theorem screenA294200Block14656_14720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14656 screenA294200Boundary14720 screenA294200Rows14656_14720 :=
  screenA294200Block14656_14688.append screenA294200Block14688_14720

def screenA294200Rows14592_14720 : List CellEndpoint := screenA294200Rows14592_14656++screenA294200Rows14656_14720
theorem screenA294200Block14592_14720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14592 screenA294200Boundary14720 screenA294200Rows14592_14720 :=
  screenA294200Block14592_14656.append screenA294200Block14656_14720

def screenA294200Rows14720_14784 : List CellEndpoint := screenA294200Rows14720_14752++screenA294200Rows14752_14784
theorem screenA294200Block14720_14784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14720 screenA294200Boundary14784 screenA294200Rows14720_14784 :=
  screenA294200Block14720_14752.append screenA294200Block14752_14784

def screenA294200Rows14784_14848 : List CellEndpoint := screenA294200Rows14784_14816++screenA294200Rows14816_14848
theorem screenA294200Block14784_14848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14784 screenA294200Boundary14848 screenA294200Rows14784_14848 :=
  screenA294200Block14784_14816.append screenA294200Block14816_14848

def screenA294200Rows14720_14848 : List CellEndpoint := screenA294200Rows14720_14784++screenA294200Rows14784_14848
theorem screenA294200Block14720_14848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14720 screenA294200Boundary14848 screenA294200Rows14720_14848 :=
  screenA294200Block14720_14784.append screenA294200Block14784_14848

def screenA294200Rows14592_14848 : List CellEndpoint := screenA294200Rows14592_14720++screenA294200Rows14720_14848
theorem screenA294200Block14592_14848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14592 screenA294200Boundary14848 screenA294200Rows14592_14848 :=
  screenA294200Block14592_14720.append screenA294200Block14720_14848

def screenA294200Rows14336_14848 : List CellEndpoint := screenA294200Rows14336_14592++screenA294200Rows14592_14848
theorem screenA294200Block14336_14848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary14848 screenA294200Rows14336_14848 :=
  screenA294200Block14336_14592.append screenA294200Block14592_14848

end V8.RealModel.ScreenGrid
