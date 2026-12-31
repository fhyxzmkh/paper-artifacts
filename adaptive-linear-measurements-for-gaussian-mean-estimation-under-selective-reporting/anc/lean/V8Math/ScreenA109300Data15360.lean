import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows15360_15392 : List CellEndpoint := [
  ⟨3025746,3357581⟩,
  ⟨3025704,3357545⟩,
  ⟨3025662,3357509⟩,
  ⟨3025620,3357473⟩,
  ⟨3025578,3357437⟩,
  ⟨3025536,3357401⟩,
  ⟨3025494,3357365⟩,
  ⟨3025452,3357329⟩,
  ⟨3025410,3357293⟩,
  ⟨3025368,3357257⟩,
  ⟨3025326,3357221⟩,
  ⟨3025283,3357185⟩,
  ⟨3025241,3357149⟩,
  ⟨3025199,3357113⟩,
  ⟨3025157,3357077⟩,
  ⟨3025115,3357041⟩,
  ⟨3025073,3357005⟩,
  ⟨3025031,3356969⟩,
  ⟨3024989,3356933⟩,
  ⟨3024947,3356897⟩,
  ⟨3024905,3356861⟩,
  ⟨3024863,3356825⟩,
  ⟨3024821,3356789⟩,
  ⟨3024779,3356753⟩,
  ⟨3024737,3356717⟩,
  ⟨3024695,3356681⟩,
  ⟨3024653,3356645⟩,
  ⟨3024611,3356610⟩,
  ⟨3024569,3356574⟩,
  ⟨3024527,3356538⟩,
  ⟨3024485,3356502⟩,
  ⟨3024443,3356466⟩
]

theorem screenA109300Block15360_15392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary15392 screenA109300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15360 screenA109300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15392_15424 : List CellEndpoint := [
  ⟨3024401,3356430⟩,
  ⟨3024359,3356394⟩,
  ⟨3024317,3356358⟩,
  ⟨3024275,3356322⟩,
  ⟨3024233,3356286⟩,
  ⟨3024191,3356250⟩,
  ⟨3024149,3356214⟩,
  ⟨3024107,3356178⟩,
  ⟨3024065,3356142⟩,
  ⟨3024023,3356107⟩,
  ⟨3023981,3356071⟩,
  ⟨3023939,3356035⟩,
  ⟨3023897,3355999⟩,
  ⟨3023855,3355963⟩,
  ⟨3023813,3355927⟩,
  ⟨3023771,3355891⟩,
  ⟨3023729,3355855⟩,
  ⟨3023687,3355819⟩,
  ⟨3023645,3355783⟩,
  ⟨3023603,3355747⟩,
  ⟨3023561,3355712⟩,
  ⟨3023519,3355676⟩,
  ⟨3023477,3355640⟩,
  ⟨3023435,3355604⟩,
  ⟨3023393,3355568⟩,
  ⟨3023351,3355532⟩,
  ⟨3023309,3355496⟩,
  ⟨3023267,3355460⟩,
  ⟨3023225,3355425⟩,
  ⟨3023183,3355389⟩,
  ⟨3023141,3355353⟩,
  ⟨3023099,3355317⟩
]

theorem screenA109300Block15392_15424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15392 screenA109300Boundary15424 screenA109300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15392 screenA109300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15424_15456 : List CellEndpoint := [
  ⟨3023058,3355281⟩,
  ⟨3023016,3355245⟩,
  ⟨3022974,3355209⟩,
  ⟨3022932,3355173⟩,
  ⟨3022890,3355138⟩,
  ⟨3022848,3355102⟩,
  ⟨3022806,3355066⟩,
  ⟨3022764,3355030⟩,
  ⟨3022722,3354994⟩,
  ⟨3022680,3354958⟩,
  ⟨3022638,3354922⟩,
  ⟨3022596,3354887⟩,
  ⟨3022554,3354851⟩,
  ⟨3022512,3354815⟩,
  ⟨3022470,3354779⟩,
  ⟨3022429,3354743⟩,
  ⟨3022387,3354707⟩,
  ⟨3022345,3354672⟩,
  ⟨3022303,3354636⟩,
  ⟨3022261,3354600⟩,
  ⟨3022219,3354564⟩,
  ⟨3022177,3354528⟩,
  ⟨3022135,3354492⟩,
  ⟨3022093,3354457⟩,
  ⟨3022051,3354421⟩,
  ⟨3022009,3354385⟩,
  ⟨3021968,3354349⟩,
  ⟨3021926,3354313⟩,
  ⟨3021884,3354278⟩,
  ⟨3021842,3354242⟩,
  ⟨3021800,3354206⟩,
  ⟨3021758,3354170⟩
]

theorem screenA109300Block15424_15456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15424 screenA109300Boundary15456 screenA109300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15424 screenA109300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15456_15488 : List CellEndpoint := [
  ⟨3021716,3354134⟩,
  ⟨3021674,3354098⟩,
  ⟨3021632,3354063⟩,
  ⟨3021591,3354027⟩,
  ⟨3021549,3353991⟩,
  ⟨3021507,3353955⟩,
  ⟨3021465,3353920⟩,
  ⟨3021423,3353884⟩,
  ⟨3021381,3353848⟩,
  ⟨3021339,3353812⟩,
  ⟨3021297,3353776⟩,
  ⟨3021256,3353741⟩,
  ⟨3021214,3353705⟩,
  ⟨3021172,3353669⟩,
  ⟨3021130,3353633⟩,
  ⟨3021088,3353597⟩,
  ⟨3021046,3353562⟩,
  ⟨3021004,3353526⟩,
  ⟨3020963,3353490⟩,
  ⟨3020921,3353454⟩,
  ⟨3020879,3353419⟩,
  ⟨3020837,3353383⟩,
  ⟨3020795,3353347⟩,
  ⟨3020753,3353311⟩,
  ⟨3020711,3353276⟩,
  ⟨3020670,3353240⟩,
  ⟨3020628,3353204⟩,
  ⟨3020586,3353168⟩,
  ⟨3020544,3353133⟩,
  ⟨3020502,3353097⟩,
  ⟨3020460,3353061⟩,
  ⟨3020419,3353025⟩
]

theorem screenA109300Block15456_15488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15456 screenA109300Boundary15488 screenA109300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15456 screenA109300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15488_15520 : List CellEndpoint := [
  ⟨3020377,3352990⟩,
  ⟨3020335,3352954⟩,
  ⟨3020293,3352918⟩,
  ⟨3020251,3352882⟩,
  ⟨3020209,3352847⟩,
  ⟨3020168,3352811⟩,
  ⟨3020126,3352775⟩,
  ⟨3020084,3352739⟩,
  ⟨3020042,3352704⟩,
  ⟨3020000,3352668⟩,
  ⟨3019959,3352632⟩,
  ⟨3019917,3352597⟩,
  ⟨3019875,3352561⟩,
  ⟨3019833,3352525⟩,
  ⟨3019791,3352489⟩,
  ⟨3019750,3352454⟩,
  ⟨3019708,3352418⟩,
  ⟨3019666,3352382⟩,
  ⟨3019624,3352347⟩,
  ⟨3019582,3352311⟩,
  ⟨3019541,3352275⟩,
  ⟨3019499,3352239⟩,
  ⟨3019457,3352204⟩,
  ⟨3019415,3352168⟩,
  ⟨3019374,3352132⟩,
  ⟨3019332,3352097⟩,
  ⟨3019290,3352061⟩,
  ⟨3019248,3352025⟩,
  ⟨3019206,3351990⟩,
  ⟨3019165,3351954⟩,
  ⟨3019123,3351918⟩,
  ⟨3019081,3351883⟩
]

theorem screenA109300Block15488_15520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15488 screenA109300Boundary15520 screenA109300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15488 screenA109300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15520_15552 : List CellEndpoint := [
  ⟨3019039,3351847⟩,
  ⟨3018998,3351811⟩,
  ⟨3018956,3351776⟩,
  ⟨3018914,3351740⟩,
  ⟨3018872,3351704⟩,
  ⟨3018831,3351669⟩,
  ⟨3018789,3351633⟩,
  ⟨3018747,3351597⟩,
  ⟨3018705,3351562⟩,
  ⟨3018664,3351526⟩,
  ⟨3018622,3351490⟩,
  ⟨3018580,3351455⟩,
  ⟨3018538,3351419⟩,
  ⟨3018497,3351383⟩,
  ⟨3018455,3351348⟩,
  ⟨3018413,3351312⟩,
  ⟨3018371,3351276⟩,
  ⟨3018330,3351241⟩,
  ⟨3018288,3351205⟩,
  ⟨3018246,3351169⟩,
  ⟨3018204,3351134⟩,
  ⟨3018163,3351098⟩,
  ⟨3018121,3351062⟩,
  ⟨3018079,3351027⟩,
  ⟨3018038,3350991⟩,
  ⟨3017996,3350956⟩,
  ⟨3017954,3350920⟩,
  ⟨3017912,3350884⟩,
  ⟨3017871,3350849⟩,
  ⟨3017829,3350813⟩,
  ⟨3017787,3350777⟩,
  ⟨3017746,3350742⟩
]

theorem screenA109300Block15520_15552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15520 screenA109300Boundary15552 screenA109300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15520 screenA109300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15552_15584 : List CellEndpoint := [
  ⟨3017704,3350706⟩,
  ⟨3017662,3350671⟩,
  ⟨3017620,3350635⟩,
  ⟨3017579,3350599⟩,
  ⟨3017537,3350564⟩,
  ⟨3017495,3350528⟩,
  ⟨3017454,3350493⟩,
  ⟨3017412,3350457⟩,
  ⟨3017370,3350421⟩,
  ⟨3017329,3350386⟩,
  ⟨3017287,3350350⟩,
  ⟨3017245,3350315⟩,
  ⟨3017203,3350279⟩,
  ⟨3017162,3350243⟩,
  ⟨3017120,3350208⟩,
  ⟨3017078,3350172⟩,
  ⟨3017037,3350137⟩,
  ⟨3016995,3350101⟩,
  ⟨3016953,3350065⟩,
  ⟨3016912,3350030⟩,
  ⟨3016870,3349994⟩,
  ⟨3016828,3349959⟩,
  ⟨3016787,3349923⟩,
  ⟨3016745,3349888⟩,
  ⟨3016703,3349852⟩,
  ⟨3016662,3349816⟩,
  ⟨3016620,3349781⟩,
  ⟨3016578,3349745⟩,
  ⟨3016537,3349710⟩,
  ⟨3016495,3349674⟩,
  ⟨3016453,3349639⟩,
  ⟨3016412,3349603⟩
]

theorem screenA109300Block15552_15584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15552 screenA109300Boundary15584 screenA109300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15552 screenA109300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15584_15616 : List CellEndpoint := [
  ⟨3016370,3349568⟩,
  ⟨3016328,3349532⟩,
  ⟨3016287,3349496⟩,
  ⟨3016245,3349461⟩,
  ⟨3016204,3349425⟩,
  ⟨3016162,3349390⟩,
  ⟨3016120,3349354⟩,
  ⟨3016079,3349319⟩,
  ⟨3016037,3349283⟩,
  ⟨3015995,3349248⟩,
  ⟨3015954,3349212⟩,
  ⟨3015912,3349177⟩,
  ⟨3015870,3349141⟩,
  ⟨3015829,3349105⟩,
  ⟨3015787,3349070⟩,
  ⟨3015746,3349034⟩,
  ⟨3015704,3348999⟩,
  ⟨3015662,3348963⟩,
  ⟨3015621,3348928⟩,
  ⟨3015579,3348892⟩,
  ⟨3015538,3348857⟩,
  ⟨3015496,3348821⟩,
  ⟨3015454,3348786⟩,
  ⟨3015413,3348750⟩,
  ⟨3015371,3348715⟩,
  ⟨3015329,3348679⟩,
  ⟨3015288,3348644⟩,
  ⟨3015246,3348608⟩,
  ⟨3015205,3348573⟩,
  ⟨3015163,3348537⟩,
  ⟨3015121,3348502⟩,
  ⟨3015080,3348466⟩
]

theorem screenA109300Block15584_15616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15584 screenA109300Boundary15616 screenA109300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15584 screenA109300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15616_15648 : List CellEndpoint := [
  ⟨3015038,3348431⟩,
  ⟨3014997,3348395⟩,
  ⟨3014955,3348360⟩,
  ⟨3014914,3348324⟩,
  ⟨3014872,3348289⟩,
  ⟨3014830,3348253⟩,
  ⟨3014789,3348218⟩,
  ⟨3014747,3348182⟩,
  ⟨3014706,3348147⟩,
  ⟨3014664,3348112⟩,
  ⟨3014623,3348076⟩,
  ⟨3014581,3348041⟩,
  ⟨3014539,3348005⟩,
  ⟨3014498,3347970⟩,
  ⟨3014456,3347934⟩,
  ⟨3014415,3347899⟩,
  ⟨3014373,3347863⟩,
  ⟨3014332,3347828⟩,
  ⟨3014290,3347792⟩,
  ⟨3014248,3347757⟩,
  ⟨3014207,3347721⟩,
  ⟨3014165,3347686⟩,
  ⟨3014124,3347651⟩,
  ⟨3014082,3347615⟩,
  ⟨3014041,3347580⟩,
  ⟨3013999,3347544⟩,
  ⟨3013958,3347509⟩,
  ⟨3013916,3347473⟩,
  ⟨3013875,3347438⟩,
  ⟨3013833,3347402⟩,
  ⟨3013791,3347367⟩,
  ⟨3013750,3347332⟩
]

theorem screenA109300Block15616_15648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15616 screenA109300Boundary15648 screenA109300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15616 screenA109300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15648_15680 : List CellEndpoint := [
  ⟨3013708,3347296⟩,
  ⟨3013667,3347261⟩,
  ⟨3013625,3347225⟩,
  ⟨3013584,3347190⟩,
  ⟨3013542,3347154⟩,
  ⟨3013501,3347119⟩,
  ⟨3013459,3347084⟩,
  ⟨3013418,3347048⟩,
  ⟨3013376,3347013⟩,
  ⟨3013335,3346977⟩,
  ⟨3013293,3346942⟩,
  ⟨3013252,3346907⟩,
  ⟨3013210,3346871⟩,
  ⟨3013169,3346836⟩,
  ⟨3013127,3346800⟩,
  ⟨3013086,3346765⟩,
  ⟨3013044,3346730⟩,
  ⟨3013003,3346694⟩,
  ⟨3012961,3346659⟩,
  ⟨3012920,3346623⟩,
  ⟨3012878,3346588⟩,
  ⟨3012837,3346553⟩,
  ⟨3012795,3346517⟩,
  ⟨3012754,3346482⟩,
  ⟨3012712,3346446⟩,
  ⟨3012671,3346411⟩,
  ⟨3012629,3346376⟩,
  ⟨3012588,3346340⟩,
  ⟨3012546,3346305⟩,
  ⟨3012505,3346270⟩,
  ⟨3012463,3346234⟩,
  ⟨3012422,3346199⟩
]

theorem screenA109300Block15648_15680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15648 screenA109300Boundary15680 screenA109300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15648 screenA109300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15680_15712 : List CellEndpoint := [
  ⟨3012380,3346163⟩,
  ⟨3012339,3346128⟩,
  ⟨3012298,3346093⟩,
  ⟨3012256,3346057⟩,
  ⟨3012215,3346022⟩,
  ⟨3012173,3345987⟩,
  ⟨3012132,3345951⟩,
  ⟨3012090,3345916⟩,
  ⟨3012049,3345881⟩,
  ⟨3012007,3345845⟩,
  ⟨3011966,3345810⟩,
  ⟨3011924,3345775⟩,
  ⟨3011883,3345739⟩,
  ⟨3011842,3345704⟩,
  ⟨3011800,3345669⟩,
  ⟨3011759,3345633⟩,
  ⟨3011717,3345598⟩,
  ⟨3011676,3345563⟩,
  ⟨3011634,3345527⟩,
  ⟨3011593,3345492⟩,
  ⟨3011552,3345457⟩,
  ⟨3011510,3345421⟩,
  ⟨3011469,3345386⟩,
  ⟨3011427,3345351⟩,
  ⟨3011386,3345315⟩,
  ⟨3011344,3345280⟩,
  ⟨3011303,3345245⟩,
  ⟨3011262,3345209⟩,
  ⟨3011220,3345174⟩,
  ⟨3011179,3345139⟩,
  ⟨3011137,3345103⟩,
  ⟨3011096,3345068⟩
]

theorem screenA109300Block15680_15712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15680 screenA109300Boundary15712 screenA109300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15680 screenA109300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15712_15744 : List CellEndpoint := [
  ⟨3011054,3345033⟩,
  ⟨3011013,3344997⟩,
  ⟨3010972,3344962⟩,
  ⟨3010930,3344927⟩,
  ⟨3010889,3344892⟩,
  ⟨3010847,3344856⟩,
  ⟨3010806,3344821⟩,
  ⟨3010765,3344786⟩,
  ⟨3010723,3344750⟩,
  ⟨3010682,3344715⟩,
  ⟨3010640,3344680⟩,
  ⟨3010599,3344644⟩,
  ⟨3010558,3344609⟩,
  ⟨3010516,3344574⟩,
  ⟨3010475,3344539⟩,
  ⟨3010433,3344503⟩,
  ⟨3010392,3344468⟩,
  ⟨3010351,3344433⟩,
  ⟨3010309,3344398⟩,
  ⟨3010268,3344362⟩,
  ⟨3010227,3344327⟩,
  ⟨3010185,3344292⟩,
  ⟨3010144,3344256⟩,
  ⟨3010102,3344221⟩,
  ⟨3010061,3344186⟩,
  ⟨3010020,3344151⟩,
  ⟨3009978,3344115⟩,
  ⟨3009937,3344080⟩,
  ⟨3009896,3344045⟩,
  ⟨3009854,3344010⟩,
  ⟨3009813,3343974⟩,
  ⟨3009771,3343939⟩
]

theorem screenA109300Block15712_15744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15712 screenA109300Boundary15744 screenA109300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15712 screenA109300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15744_15776 : List CellEndpoint := [
  ⟨3009730,3343904⟩,
  ⟨3009689,3343869⟩,
  ⟨3009647,3343833⟩,
  ⟨3009606,3343798⟩,
  ⟨3009565,3343763⟩,
  ⟨3009523,3343728⟩,
  ⟨3009482,3343693⟩,
  ⟨3009441,3343657⟩,
  ⟨3009399,3343622⟩,
  ⟨3009358,3343587⟩,
  ⟨3009317,3343552⟩,
  ⟨3009275,3343516⟩,
  ⟨3009234,3343481⟩,
  ⟨3009193,3343446⟩,
  ⟨3009151,3343411⟩,
  ⟨3009110,3343376⟩,
  ⟨3009069,3343340⟩,
  ⟨3009027,3343305⟩,
  ⟨3008986,3343270⟩,
  ⟨3008945,3343235⟩,
  ⟨3008903,3343199⟩,
  ⟨3008862,3343164⟩,
  ⟨3008821,3343129⟩,
  ⟨3008779,3343094⟩,
  ⟨3008738,3343059⟩,
  ⟨3008697,3343023⟩,
  ⟨3008655,3342988⟩,
  ⟨3008614,3342953⟩,
  ⟨3008573,3342918⟩,
  ⟨3008532,3342883⟩,
  ⟨3008490,3342848⟩,
  ⟨3008449,3342812⟩
]

theorem screenA109300Block15744_15776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15744 screenA109300Boundary15776 screenA109300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15744 screenA109300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15776_15808 : List CellEndpoint := [
  ⟨3008408,3342777⟩,
  ⟨3008366,3342742⟩,
  ⟨3008325,3342707⟩,
  ⟨3008284,3342672⟩,
  ⟨3008242,3342636⟩,
  ⟨3008201,3342601⟩,
  ⟨3008160,3342566⟩,
  ⟨3008119,3342531⟩,
  ⟨3008077,3342496⟩,
  ⟨3008036,3342461⟩,
  ⟨3007995,3342425⟩,
  ⟨3007954,3342390⟩,
  ⟨3007912,3342355⟩,
  ⟨3007871,3342320⟩,
  ⟨3007830,3342285⟩,
  ⟨3007788,3342250⟩,
  ⟨3007747,3342215⟩,
  ⟨3007706,3342179⟩,
  ⟨3007665,3342144⟩,
  ⟨3007623,3342109⟩,
  ⟨3007582,3342074⟩,
  ⟨3007541,3342039⟩,
  ⟨3007500,3342004⟩,
  ⟨3007458,3341968⟩,
  ⟨3007417,3341933⟩,
  ⟨3007376,3341898⟩,
  ⟨3007335,3341863⟩,
  ⟨3007293,3341828⟩,
  ⟨3007252,3341793⟩,
  ⟨3007211,3341758⟩,
  ⟨3007170,3341723⟩,
  ⟨3007128,3341687⟩
]

theorem screenA109300Block15776_15808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15776 screenA109300Boundary15808 screenA109300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15776 screenA109300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15808_15840 : List CellEndpoint := [
  ⟨3007087,3341652⟩,
  ⟨3007046,3341617⟩,
  ⟨3007005,3341582⟩,
  ⟨3006963,3341547⟩,
  ⟨3006922,3341512⟩,
  ⟨3006881,3341477⟩,
  ⟨3006840,3341442⟩,
  ⟨3006799,3341407⟩,
  ⟨3006757,3341371⟩,
  ⟨3006716,3341336⟩,
  ⟨3006675,3341301⟩,
  ⟨3006634,3341266⟩,
  ⟨3006592,3341231⟩,
  ⟨3006551,3341196⟩,
  ⟨3006510,3341161⟩,
  ⟨3006469,3341126⟩,
  ⟨3006428,3341091⟩,
  ⟨3006386,3341056⟩,
  ⟨3006345,3341020⟩,
  ⟨3006304,3340985⟩,
  ⟨3006263,3340950⟩,
  ⟨3006222,3340915⟩,
  ⟨3006180,3340880⟩,
  ⟨3006139,3340845⟩,
  ⟨3006098,3340810⟩,
  ⟨3006057,3340775⟩,
  ⟨3006016,3340740⟩,
  ⟨3005975,3340705⟩,
  ⟨3005933,3340670⟩,
  ⟨3005892,3340635⟩,
  ⟨3005851,3340600⟩,
  ⟨3005810,3340564⟩
]

theorem screenA109300Block15808_15840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15808 screenA109300Boundary15840 screenA109300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15808 screenA109300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15840_15872 : List CellEndpoint := [
  ⟨3005769,3340529⟩,
  ⟨3005727,3340494⟩,
  ⟨3005686,3340459⟩,
  ⟨3005645,3340424⟩,
  ⟨3005604,3340389⟩,
  ⟨3005563,3340354⟩,
  ⟨3005522,3340319⟩,
  ⟨3005480,3340284⟩,
  ⟨3005439,3340249⟩,
  ⟨3005398,3340214⟩,
  ⟨3005357,3340179⟩,
  ⟨3005316,3340144⟩,
  ⟨3005275,3340109⟩,
  ⟨3005233,3340074⟩,
  ⟨3005192,3340039⟩,
  ⟨3005151,3340004⟩,
  ⟨3005110,3339969⟩,
  ⟨3005069,3339934⟩,
  ⟨3005028,3339899⟩,
  ⟨3004987,3339864⟩,
  ⟨3004945,3339829⟩,
  ⟨3004904,3339794⟩,
  ⟨3004863,3339759⟩,
  ⟨3004822,3339724⟩,
  ⟨3004781,3339689⟩,
  ⟨3004740,3339654⟩,
  ⟨3004699,3339619⟩,
  ⟨3004657,3339583⟩,
  ⟨3004616,3339548⟩,
  ⟨3004575,3339513⟩,
  ⟨3004534,3339478⟩,
  ⟨3004493,3339443⟩
]

theorem screenA109300Block15840_15872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15840 screenA109300Boundary15872 screenA109300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 15840 screenA109300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows15360_15424 : List CellEndpoint := screenA109300Rows15360_15392++screenA109300Rows15392_15424
theorem screenA109300Block15360_15424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary15424 screenA109300Rows15360_15424 :=
  screenA109300Block15360_15392.append screenA109300Block15392_15424

def screenA109300Rows15424_15488 : List CellEndpoint := screenA109300Rows15424_15456++screenA109300Rows15456_15488
theorem screenA109300Block15424_15488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15424 screenA109300Boundary15488 screenA109300Rows15424_15488 :=
  screenA109300Block15424_15456.append screenA109300Block15456_15488

def screenA109300Rows15360_15488 : List CellEndpoint := screenA109300Rows15360_15424++screenA109300Rows15424_15488
theorem screenA109300Block15360_15488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary15488 screenA109300Rows15360_15488 :=
  screenA109300Block15360_15424.append screenA109300Block15424_15488

def screenA109300Rows15488_15552 : List CellEndpoint := screenA109300Rows15488_15520++screenA109300Rows15520_15552
theorem screenA109300Block15488_15552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15488 screenA109300Boundary15552 screenA109300Rows15488_15552 :=
  screenA109300Block15488_15520.append screenA109300Block15520_15552

def screenA109300Rows15552_15616 : List CellEndpoint := screenA109300Rows15552_15584++screenA109300Rows15584_15616
theorem screenA109300Block15552_15616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15552 screenA109300Boundary15616 screenA109300Rows15552_15616 :=
  screenA109300Block15552_15584.append screenA109300Block15584_15616

def screenA109300Rows15488_15616 : List CellEndpoint := screenA109300Rows15488_15552++screenA109300Rows15552_15616
theorem screenA109300Block15488_15616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15488 screenA109300Boundary15616 screenA109300Rows15488_15616 :=
  screenA109300Block15488_15552.append screenA109300Block15552_15616

def screenA109300Rows15360_15616 : List CellEndpoint := screenA109300Rows15360_15488++screenA109300Rows15488_15616
theorem screenA109300Block15360_15616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary15616 screenA109300Rows15360_15616 :=
  screenA109300Block15360_15488.append screenA109300Block15488_15616

def screenA109300Rows15616_15680 : List CellEndpoint := screenA109300Rows15616_15648++screenA109300Rows15648_15680
theorem screenA109300Block15616_15680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15616 screenA109300Boundary15680 screenA109300Rows15616_15680 :=
  screenA109300Block15616_15648.append screenA109300Block15648_15680

def screenA109300Rows15680_15744 : List CellEndpoint := screenA109300Rows15680_15712++screenA109300Rows15712_15744
theorem screenA109300Block15680_15744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15680 screenA109300Boundary15744 screenA109300Rows15680_15744 :=
  screenA109300Block15680_15712.append screenA109300Block15712_15744

def screenA109300Rows15616_15744 : List CellEndpoint := screenA109300Rows15616_15680++screenA109300Rows15680_15744
theorem screenA109300Block15616_15744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15616 screenA109300Boundary15744 screenA109300Rows15616_15744 :=
  screenA109300Block15616_15680.append screenA109300Block15680_15744

def screenA109300Rows15744_15808 : List CellEndpoint := screenA109300Rows15744_15776++screenA109300Rows15776_15808
theorem screenA109300Block15744_15808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15744 screenA109300Boundary15808 screenA109300Rows15744_15808 :=
  screenA109300Block15744_15776.append screenA109300Block15776_15808

def screenA109300Rows15808_15872 : List CellEndpoint := screenA109300Rows15808_15840++screenA109300Rows15840_15872
theorem screenA109300Block15808_15872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15808 screenA109300Boundary15872 screenA109300Rows15808_15872 :=
  screenA109300Block15808_15840.append screenA109300Block15840_15872

def screenA109300Rows15744_15872 : List CellEndpoint := screenA109300Rows15744_15808++screenA109300Rows15808_15872
theorem screenA109300Block15744_15872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15744 screenA109300Boundary15872 screenA109300Rows15744_15872 :=
  screenA109300Block15744_15808.append screenA109300Block15808_15872

def screenA109300Rows15616_15872 : List CellEndpoint := screenA109300Rows15616_15744++screenA109300Rows15744_15872
theorem screenA109300Block15616_15872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15616 screenA109300Boundary15872 screenA109300Rows15616_15872 :=
  screenA109300Block15616_15744.append screenA109300Block15744_15872

def screenA109300Rows15360_15872 : List CellEndpoint := screenA109300Rows15360_15616++screenA109300Rows15616_15872
theorem screenA109300Block15360_15872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary15872 screenA109300Rows15360_15872 :=
  screenA109300Block15360_15616.append screenA109300Block15616_15872

end V8.RealModel.ScreenGrid
