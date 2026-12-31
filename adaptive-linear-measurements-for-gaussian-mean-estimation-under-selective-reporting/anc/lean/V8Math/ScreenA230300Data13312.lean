import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows13312_13344 : List CellEndpoint := [
  ⟨3344727,3643699⟩,
  ⟨3344684,3643660⟩,
  ⟨3344641,3643621⟩,
  ⟨3344597,3643583⟩,
  ⟨3344554,3643544⟩,
  ⟨3344511,3643506⟩,
  ⟨3344468,3643467⟩,
  ⟨3344425,3643428⟩,
  ⟨3344381,3643390⟩,
  ⟨3344338,3643351⟩,
  ⟨3344295,3643312⟩,
  ⟨3344252,3643274⟩,
  ⟨3344208,3643235⟩,
  ⟨3344165,3643197⟩,
  ⟨3344122,3643158⟩,
  ⟨3344079,3643119⟩,
  ⟨3344036,3643081⟩,
  ⟨3343992,3643042⟩,
  ⟨3343949,3643003⟩,
  ⟨3343906,3642965⟩,
  ⟨3343863,3642926⟩,
  ⟨3343820,3642888⟩,
  ⟨3343777,3642849⟩,
  ⟨3343733,3642810⟩,
  ⟨3343690,3642772⟩,
  ⟨3343647,3642733⟩,
  ⟨3343604,3642695⟩,
  ⟨3343561,3642656⟩,
  ⟨3343517,3642618⟩,
  ⟨3343474,3642579⟩,
  ⟨3343431,3642540⟩,
  ⟨3343388,3642502⟩
]

theorem screenA230300Block13312_13344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary13344 screenA230300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13312 screenA230300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13344_13376 : List CellEndpoint := [
  ⟨3343345,3642463⟩,
  ⟨3343302,3642425⟩,
  ⟨3343259,3642386⟩,
  ⟨3343215,3642348⟩,
  ⟨3343172,3642309⟩,
  ⟨3343129,3642270⟩,
  ⟨3343086,3642232⟩,
  ⟨3343043,3642193⟩,
  ⟨3343000,3642155⟩,
  ⟨3342957,3642116⟩,
  ⟨3342913,3642078⟩,
  ⟨3342870,3642039⟩,
  ⟨3342827,3642001⟩,
  ⟨3342784,3641962⟩,
  ⟨3342741,3641924⟩,
  ⟨3342698,3641885⟩,
  ⟨3342655,3641846⟩,
  ⟨3342612,3641808⟩,
  ⟨3342568,3641769⟩,
  ⟨3342525,3641731⟩,
  ⟨3342482,3641692⟩,
  ⟨3342439,3641654⟩,
  ⟨3342396,3641615⟩,
  ⟨3342353,3641577⟩,
  ⟨3342310,3641538⟩,
  ⟨3342267,3641500⟩,
  ⟨3342224,3641461⟩,
  ⟨3342181,3641423⟩,
  ⟨3342137,3641384⟩,
  ⟨3342094,3641346⟩,
  ⟨3342051,3641307⟩,
  ⟨3342008,3641269⟩
]

theorem screenA230300Block13344_13376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13344 screenA230300Boundary13376 screenA230300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13344 screenA230300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13376_13408 : List CellEndpoint := [
  ⟨3341965,3641230⟩,
  ⟨3341922,3641192⟩,
  ⟨3341879,3641153⟩,
  ⟨3341836,3641115⟩,
  ⟨3341793,3641076⟩,
  ⟨3341750,3641038⟩,
  ⟨3341707,3640999⟩,
  ⟨3341664,3640961⟩,
  ⟨3341621,3640922⟩,
  ⟨3341578,3640884⟩,
  ⟨3341535,3640846⟩,
  ⟨3341492,3640807⟩,
  ⟨3341448,3640769⟩,
  ⟨3341405,3640730⟩,
  ⟨3341362,3640692⟩,
  ⟨3341319,3640653⟩,
  ⟨3341276,3640615⟩,
  ⟨3341233,3640576⟩,
  ⟨3341190,3640538⟩,
  ⟨3341147,3640499⟩,
  ⟨3341104,3640461⟩,
  ⟨3341061,3640423⟩,
  ⟨3341018,3640384⟩,
  ⟨3340975,3640346⟩,
  ⟨3340932,3640307⟩,
  ⟨3340889,3640269⟩,
  ⟨3340846,3640230⟩,
  ⟨3340803,3640192⟩,
  ⟨3340760,3640154⟩,
  ⟨3340717,3640115⟩,
  ⟨3340674,3640077⟩,
  ⟨3340631,3640038⟩
]

theorem screenA230300Block13376_13408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13376 screenA230300Boundary13408 screenA230300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13376 screenA230300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13408_13440 : List CellEndpoint := [
  ⟨3340588,3640000⟩,
  ⟨3340545,3639962⟩,
  ⟨3340502,3639923⟩,
  ⟨3340459,3639885⟩,
  ⟨3340416,3639846⟩,
  ⟨3340373,3639808⟩,
  ⟨3340330,3639770⟩,
  ⟨3340287,3639731⟩,
  ⟨3340244,3639693⟩,
  ⟨3340201,3639654⟩,
  ⟨3340158,3639616⟩,
  ⟨3340115,3639578⟩,
  ⟨3340072,3639539⟩,
  ⟨3340029,3639501⟩,
  ⟨3339986,3639462⟩,
  ⟨3339943,3639424⟩,
  ⟨3339900,3639386⟩,
  ⟨3339857,3639347⟩,
  ⟨3339814,3639309⟩,
  ⟨3339771,3639271⟩,
  ⟨3339728,3639232⟩,
  ⟨3339686,3639194⟩,
  ⟨3339643,3639156⟩,
  ⟨3339600,3639117⟩,
  ⟨3339557,3639079⟩,
  ⟨3339514,3639041⟩,
  ⟨3339471,3639002⟩,
  ⟨3339428,3638964⟩,
  ⟨3339385,3638926⟩,
  ⟨3339342,3638887⟩,
  ⟨3339299,3638849⟩,
  ⟨3339256,3638811⟩
]

theorem screenA230300Block13408_13440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13408 screenA230300Boundary13440 screenA230300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13408 screenA230300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13440_13472 : List CellEndpoint := [
  ⟨3339213,3638772⟩,
  ⟨3339170,3638734⟩,
  ⟨3339127,3638696⟩,
  ⟨3339084,3638657⟩,
  ⟨3339042,3638619⟩,
  ⟨3338999,3638581⟩,
  ⟨3338956,3638542⟩,
  ⟨3338913,3638504⟩,
  ⟨3338870,3638466⟩,
  ⟨3338827,3638427⟩,
  ⟨3338784,3638389⟩,
  ⟨3338741,3638351⟩,
  ⟨3338698,3638312⟩,
  ⟨3338655,3638274⟩,
  ⟨3338613,3638236⟩,
  ⟨3338570,3638198⟩,
  ⟨3338527,3638159⟩,
  ⟨3338484,3638121⟩,
  ⟨3338441,3638083⟩,
  ⟨3338398,3638044⟩,
  ⟨3338355,3638006⟩,
  ⟨3338312,3637968⟩,
  ⟨3338270,3637930⟩,
  ⟨3338227,3637891⟩,
  ⟨3338184,3637853⟩,
  ⟨3338141,3637815⟩,
  ⟨3338098,3637776⟩,
  ⟨3338055,3637738⟩,
  ⟨3338012,3637700⟩,
  ⟨3337970,3637662⟩,
  ⟨3337927,3637623⟩,
  ⟨3337884,3637585⟩
]

theorem screenA230300Block13440_13472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13440 screenA230300Boundary13472 screenA230300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13440 screenA230300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13472_13504 : List CellEndpoint := [
  ⟨3337841,3637547⟩,
  ⟨3337798,3637509⟩,
  ⟨3337755,3637470⟩,
  ⟨3337712,3637432⟩,
  ⟨3337670,3637394⟩,
  ⟨3337627,3637356⟩,
  ⟨3337584,3637317⟩,
  ⟨3337541,3637279⟩,
  ⟨3337498,3637241⟩,
  ⟨3337456,3637203⟩,
  ⟨3337413,3637165⟩,
  ⟨3337370,3637126⟩,
  ⟨3337327,3637088⟩,
  ⟨3337284,3637050⟩,
  ⟨3337241,3637012⟩,
  ⟨3337199,3636973⟩,
  ⟨3337156,3636935⟩,
  ⟨3337113,3636897⟩,
  ⟨3337070,3636859⟩,
  ⟨3337027,3636821⟩,
  ⟨3336985,3636782⟩,
  ⟨3336942,3636744⟩,
  ⟨3336899,3636706⟩,
  ⟨3336856,3636668⟩,
  ⟨3336813,3636630⟩,
  ⟨3336771,3636591⟩,
  ⟨3336728,3636553⟩,
  ⟨3336685,3636515⟩,
  ⟨3336642,3636477⟩,
  ⟨3336600,3636439⟩,
  ⟨3336557,3636401⟩,
  ⟨3336514,3636362⟩
]

theorem screenA230300Block13472_13504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13472 screenA230300Boundary13504 screenA230300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13472 screenA230300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13504_13536 : List CellEndpoint := [
  ⟨3336471,3636324⟩,
  ⟨3336429,3636286⟩,
  ⟨3336386,3636248⟩,
  ⟨3336343,3636210⟩,
  ⟨3336300,3636172⟩,
  ⟨3336258,3636133⟩,
  ⟨3336215,3636095⟩,
  ⟨3336172,3636057⟩,
  ⟨3336129,3636019⟩,
  ⟨3336087,3635981⟩,
  ⟨3336044,3635943⟩,
  ⟨3336001,3635905⟩,
  ⟨3335958,3635866⟩,
  ⟨3335916,3635828⟩,
  ⟨3335873,3635790⟩,
  ⟨3335830,3635752⟩,
  ⟨3335787,3635714⟩,
  ⟨3335745,3635676⟩,
  ⟨3335702,3635638⟩,
  ⟨3335659,3635599⟩,
  ⟨3335617,3635561⟩,
  ⟨3335574,3635523⟩,
  ⟨3335531,3635485⟩,
  ⟨3335488,3635447⟩,
  ⟨3335446,3635409⟩,
  ⟨3335403,3635371⟩,
  ⟨3335360,3635333⟩,
  ⟨3335318,3635295⟩,
  ⟨3335275,3635256⟩,
  ⟨3335232,3635218⟩,
  ⟨3335190,3635180⟩,
  ⟨3335147,3635142⟩
]

theorem screenA230300Block13504_13536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13504 screenA230300Boundary13536 screenA230300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13504 screenA230300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13536_13568 : List CellEndpoint := [
  ⟨3335104,3635104⟩,
  ⟨3335061,3635066⟩,
  ⟨3335019,3635028⟩,
  ⟨3334976,3634990⟩,
  ⟨3334933,3634952⟩,
  ⟨3334891,3634914⟩,
  ⟨3334848,3634876⟩,
  ⟨3334805,3634838⟩,
  ⟨3334763,3634799⟩,
  ⟨3334720,3634761⟩,
  ⟨3334677,3634723⟩,
  ⟨3334635,3634685⟩,
  ⟨3334592,3634647⟩,
  ⟨3334549,3634609⟩,
  ⟨3334507,3634571⟩,
  ⟨3334464,3634533⟩,
  ⟨3334421,3634495⟩,
  ⟨3334379,3634457⟩,
  ⟨3334336,3634419⟩,
  ⟨3334293,3634381⟩,
  ⟨3334251,3634343⟩,
  ⟨3334208,3634305⟩,
  ⟨3334166,3634267⟩,
  ⟨3334123,3634229⟩,
  ⟨3334080,3634191⟩,
  ⟨3334038,3634153⟩,
  ⟨3333995,3634115⟩,
  ⟨3333952,3634077⟩,
  ⟨3333910,3634039⟩,
  ⟨3333867,3634000⟩,
  ⟨3333825,3633962⟩,
  ⟨3333782,3633924⟩
]

theorem screenA230300Block13536_13568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13536 screenA230300Boundary13568 screenA230300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13536 screenA230300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13568_13600 : List CellEndpoint := [
  ⟨3333739,3633886⟩,
  ⟨3333697,3633848⟩,
  ⟨3333654,3633810⟩,
  ⟨3333611,3633772⟩,
  ⟨3333569,3633734⟩,
  ⟨3333526,3633696⟩,
  ⟨3333484,3633658⟩,
  ⟨3333441,3633620⟩,
  ⟨3333398,3633582⟩,
  ⟨3333356,3633544⟩,
  ⟨3333313,3633506⟩,
  ⟨3333271,3633468⟩,
  ⟨3333228,3633430⟩,
  ⟨3333185,3633392⟩,
  ⟨3333143,3633355⟩,
  ⟨3333100,3633317⟩,
  ⟨3333058,3633279⟩,
  ⟨3333015,3633241⟩,
  ⟨3332973,3633203⟩,
  ⟨3332930,3633165⟩,
  ⟨3332887,3633127⟩,
  ⟨3332845,3633089⟩,
  ⟨3332802,3633051⟩,
  ⟨3332760,3633013⟩,
  ⟨3332717,3632975⟩,
  ⟨3332675,3632937⟩,
  ⟨3332632,3632899⟩,
  ⟨3332590,3632861⟩,
  ⟨3332547,3632823⟩,
  ⟨3332504,3632785⟩,
  ⟨3332462,3632747⟩,
  ⟨3332419,3632709⟩
]

theorem screenA230300Block13568_13600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13568 screenA230300Boundary13600 screenA230300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13568 screenA230300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13600_13632 : List CellEndpoint := [
  ⟨3332377,3632671⟩,
  ⟨3332334,3632633⟩,
  ⟨3332292,3632595⟩,
  ⟨3332249,3632558⟩,
  ⟨3332207,3632520⟩,
  ⟨3332164,3632482⟩,
  ⟨3332122,3632444⟩,
  ⟨3332079,3632406⟩,
  ⟨3332037,3632368⟩,
  ⟨3331994,3632330⟩,
  ⟨3331952,3632292⟩,
  ⟨3331909,3632254⟩,
  ⟨3331866,3632216⟩,
  ⟨3331824,3632178⟩,
  ⟨3331781,3632140⟩,
  ⟨3331739,3632103⟩,
  ⟨3331696,3632065⟩,
  ⟨3331654,3632027⟩,
  ⟨3331611,3631989⟩,
  ⟨3331569,3631951⟩,
  ⟨3331526,3631913⟩,
  ⟨3331484,3631875⟩,
  ⟨3331442,3631837⟩,
  ⟨3331399,3631799⟩,
  ⟨3331357,3631762⟩,
  ⟨3331314,3631724⟩,
  ⟨3331272,3631686⟩,
  ⟨3331229,3631648⟩,
  ⟨3331187,3631610⟩,
  ⟨3331144,3631572⟩,
  ⟨3331102,3631534⟩,
  ⟨3331059,3631497⟩
]

theorem screenA230300Block13600_13632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13600 screenA230300Boundary13632 screenA230300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13600 screenA230300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13632_13664 : List CellEndpoint := [
  ⟨3331017,3631459⟩,
  ⟨3330974,3631421⟩,
  ⟨3330932,3631383⟩,
  ⟨3330889,3631345⟩,
  ⟨3330847,3631307⟩,
  ⟨3330805,3631269⟩,
  ⟨3330762,3631232⟩,
  ⟨3330720,3631194⟩,
  ⟨3330677,3631156⟩,
  ⟨3330635,3631118⟩,
  ⟨3330592,3631080⟩,
  ⟨3330550,3631042⟩,
  ⟨3330507,3631005⟩,
  ⟨3330465,3630967⟩,
  ⟨3330423,3630929⟩,
  ⟨3330380,3630891⟩,
  ⟨3330338,3630853⟩,
  ⟨3330295,3630815⟩,
  ⟨3330253,3630778⟩,
  ⟨3330210,3630740⟩,
  ⟨3330168,3630702⟩,
  ⟨3330126,3630664⟩,
  ⟨3330083,3630626⟩,
  ⟨3330041,3630589⟩,
  ⟨3329998,3630551⟩,
  ⟨3329956,3630513⟩,
  ⟨3329914,3630475⟩,
  ⟨3329871,3630437⟩,
  ⟨3329829,3630400⟩,
  ⟨3329786,3630362⟩,
  ⟨3329744,3630324⟩,
  ⟨3329702,3630286⟩
]

theorem screenA230300Block13632_13664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13632 screenA230300Boundary13664 screenA230300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13632 screenA230300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13664_13696 : List CellEndpoint := [
  ⟨3329659,3630249⟩,
  ⟨3329617,3630211⟩,
  ⟨3329575,3630173⟩,
  ⟨3329532,3630135⟩,
  ⟨3329490,3630097⟩,
  ⟨3329447,3630060⟩,
  ⟨3329405,3630022⟩,
  ⟨3329363,3629984⟩,
  ⟨3329320,3629946⟩,
  ⟨3329278,3629909⟩,
  ⟨3329236,3629871⟩,
  ⟨3329193,3629833⟩,
  ⟨3329151,3629795⟩,
  ⟨3329109,3629758⟩,
  ⟨3329066,3629720⟩,
  ⟨3329024,3629682⟩,
  ⟨3328982,3629644⟩,
  ⟨3328939,3629607⟩,
  ⟨3328897,3629569⟩,
  ⟨3328855,3629531⟩,
  ⟨3328812,3629493⟩,
  ⟨3328770,3629456⟩,
  ⟨3328728,3629418⟩,
  ⟨3328685,3629380⟩,
  ⟨3328643,3629343⟩,
  ⟨3328601,3629305⟩,
  ⟨3328558,3629267⟩,
  ⟨3328516,3629229⟩,
  ⟨3328474,3629192⟩,
  ⟨3328431,3629154⟩,
  ⟨3328389,3629116⟩,
  ⟨3328347,3629079⟩
]

theorem screenA230300Block13664_13696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13664 screenA230300Boundary13696 screenA230300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13664 screenA230300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13696_13728 : List CellEndpoint := [
  ⟨3328304,3629041⟩,
  ⟨3328262,3629003⟩,
  ⟨3328220,3628965⟩,
  ⟨3328177,3628928⟩,
  ⟨3328135,3628890⟩,
  ⟨3328093,3628852⟩,
  ⟨3328050,3628815⟩,
  ⟨3328008,3628777⟩,
  ⟨3327966,3628739⟩,
  ⟨3327924,3628702⟩,
  ⟨3327881,3628664⟩,
  ⟨3327839,3628626⟩,
  ⟨3327797,3628589⟩,
  ⟨3327754,3628551⟩,
  ⟨3327712,3628513⟩,
  ⟨3327670,3628476⟩,
  ⟨3327628,3628438⟩,
  ⟨3327585,3628400⟩,
  ⟨3327543,3628363⟩,
  ⟨3327501,3628325⟩,
  ⟨3327458,3628287⟩,
  ⟨3327416,3628250⟩,
  ⟨3327374,3628212⟩,
  ⟨3327332,3628174⟩,
  ⟨3327289,3628137⟩,
  ⟨3327247,3628099⟩,
  ⟨3327205,3628061⟩,
  ⟨3327163,3628024⟩,
  ⟨3327120,3627986⟩,
  ⟨3327078,3627949⟩,
  ⟨3327036,3627911⟩,
  ⟨3326994,3627873⟩
]

theorem screenA230300Block13696_13728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13696 screenA230300Boundary13728 screenA230300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13696 screenA230300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13728_13760 : List CellEndpoint := [
  ⟨3326951,3627836⟩,
  ⟨3326909,3627798⟩,
  ⟨3326867,3627760⟩,
  ⟨3326825,3627723⟩,
  ⟨3326783,3627685⟩,
  ⟨3326740,3627648⟩,
  ⟨3326698,3627610⟩,
  ⟨3326656,3627572⟩,
  ⟨3326614,3627535⟩,
  ⟨3326571,3627497⟩,
  ⟨3326529,3627459⟩,
  ⟨3326487,3627422⟩,
  ⟨3326445,3627384⟩,
  ⟨3326403,3627347⟩,
  ⟨3326360,3627309⟩,
  ⟨3326318,3627272⟩,
  ⟨3326276,3627234⟩,
  ⟨3326234,3627196⟩,
  ⟨3326192,3627159⟩,
  ⟨3326149,3627121⟩,
  ⟨3326107,3627084⟩,
  ⟨3326065,3627046⟩,
  ⟨3326023,3627008⟩,
  ⟨3325981,3626971⟩,
  ⟨3325938,3626933⟩,
  ⟨3325896,3626896⟩,
  ⟨3325854,3626858⟩,
  ⟨3325812,3626821⟩,
  ⟨3325770,3626783⟩,
  ⟨3325728,3626746⟩,
  ⟨3325685,3626708⟩,
  ⟨3325643,3626670⟩
]

theorem screenA230300Block13728_13760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13728 screenA230300Boundary13760 screenA230300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13728 screenA230300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13760_13792 : List CellEndpoint := [
  ⟨3325601,3626633⟩,
  ⟨3325559,3626595⟩,
  ⟨3325517,3626558⟩,
  ⟨3325475,3626520⟩,
  ⟨3325432,3626483⟩,
  ⟨3325390,3626445⟩,
  ⟨3325348,3626408⟩,
  ⟨3325306,3626370⟩,
  ⟨3325264,3626333⟩,
  ⟨3325222,3626295⟩,
  ⟨3325180,3626257⟩,
  ⟨3325137,3626220⟩,
  ⟨3325095,3626182⟩,
  ⟨3325053,3626145⟩,
  ⟨3325011,3626107⟩,
  ⟨3324969,3626070⟩,
  ⟨3324927,3626032⟩,
  ⟨3324885,3625995⟩,
  ⟨3324843,3625957⟩,
  ⟨3324800,3625920⟩,
  ⟨3324758,3625882⟩,
  ⟨3324716,3625845⟩,
  ⟨3324674,3625807⟩,
  ⟨3324632,3625770⟩,
  ⟨3324590,3625732⟩,
  ⟨3324548,3625695⟩,
  ⟨3324506,3625657⟩,
  ⟨3324464,3625620⟩,
  ⟨3324421,3625582⟩,
  ⟨3324379,3625545⟩,
  ⟨3324337,3625507⟩,
  ⟨3324295,3625470⟩
]

theorem screenA230300Block13760_13792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13760 screenA230300Boundary13792 screenA230300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13760 screenA230300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13792_13824 : List CellEndpoint := [
  ⟨3324253,3625433⟩,
  ⟨3324211,3625395⟩,
  ⟨3324169,3625358⟩,
  ⟨3324127,3625320⟩,
  ⟨3324085,3625283⟩,
  ⟨3324043,3625245⟩,
  ⟨3324001,3625208⟩,
  ⟨3323959,3625170⟩,
  ⟨3323916,3625133⟩,
  ⟨3323874,3625095⟩,
  ⟨3323832,3625058⟩,
  ⟨3323790,3625020⟩,
  ⟨3323748,3624983⟩,
  ⟨3323706,3624946⟩,
  ⟨3323664,3624908⟩,
  ⟨3323622,3624871⟩,
  ⟨3323580,3624833⟩,
  ⟨3323538,3624796⟩,
  ⟨3323496,3624758⟩,
  ⟨3323454,3624721⟩,
  ⟨3323412,3624684⟩,
  ⟨3323370,3624646⟩,
  ⟨3323328,3624609⟩,
  ⟨3323286,3624571⟩,
  ⟨3323244,3624534⟩,
  ⟨3323202,3624496⟩,
  ⟨3323160,3624459⟩,
  ⟨3323118,3624422⟩,
  ⟨3323076,3624384⟩,
  ⟨3323034,3624347⟩,
  ⟨3322992,3624309⟩,
  ⟨3322950,3624272⟩
]

theorem screenA230300Block13792_13824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13792 screenA230300Boundary13824 screenA230300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13792 screenA230300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13312_13376 : List CellEndpoint := screenA230300Rows13312_13344++screenA230300Rows13344_13376
theorem screenA230300Block13312_13376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary13376 screenA230300Rows13312_13376 :=
  screenA230300Block13312_13344.append screenA230300Block13344_13376

def screenA230300Rows13376_13440 : List CellEndpoint := screenA230300Rows13376_13408++screenA230300Rows13408_13440
theorem screenA230300Block13376_13440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13376 screenA230300Boundary13440 screenA230300Rows13376_13440 :=
  screenA230300Block13376_13408.append screenA230300Block13408_13440

def screenA230300Rows13312_13440 : List CellEndpoint := screenA230300Rows13312_13376++screenA230300Rows13376_13440
theorem screenA230300Block13312_13440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary13440 screenA230300Rows13312_13440 :=
  screenA230300Block13312_13376.append screenA230300Block13376_13440

def screenA230300Rows13440_13504 : List CellEndpoint := screenA230300Rows13440_13472++screenA230300Rows13472_13504
theorem screenA230300Block13440_13504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13440 screenA230300Boundary13504 screenA230300Rows13440_13504 :=
  screenA230300Block13440_13472.append screenA230300Block13472_13504

def screenA230300Rows13504_13568 : List CellEndpoint := screenA230300Rows13504_13536++screenA230300Rows13536_13568
theorem screenA230300Block13504_13568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13504 screenA230300Boundary13568 screenA230300Rows13504_13568 :=
  screenA230300Block13504_13536.append screenA230300Block13536_13568

def screenA230300Rows13440_13568 : List CellEndpoint := screenA230300Rows13440_13504++screenA230300Rows13504_13568
theorem screenA230300Block13440_13568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13440 screenA230300Boundary13568 screenA230300Rows13440_13568 :=
  screenA230300Block13440_13504.append screenA230300Block13504_13568

def screenA230300Rows13312_13568 : List CellEndpoint := screenA230300Rows13312_13440++screenA230300Rows13440_13568
theorem screenA230300Block13312_13568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary13568 screenA230300Rows13312_13568 :=
  screenA230300Block13312_13440.append screenA230300Block13440_13568

def screenA230300Rows13568_13632 : List CellEndpoint := screenA230300Rows13568_13600++screenA230300Rows13600_13632
theorem screenA230300Block13568_13632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13568 screenA230300Boundary13632 screenA230300Rows13568_13632 :=
  screenA230300Block13568_13600.append screenA230300Block13600_13632

def screenA230300Rows13632_13696 : List CellEndpoint := screenA230300Rows13632_13664++screenA230300Rows13664_13696
theorem screenA230300Block13632_13696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13632 screenA230300Boundary13696 screenA230300Rows13632_13696 :=
  screenA230300Block13632_13664.append screenA230300Block13664_13696

def screenA230300Rows13568_13696 : List CellEndpoint := screenA230300Rows13568_13632++screenA230300Rows13632_13696
theorem screenA230300Block13568_13696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13568 screenA230300Boundary13696 screenA230300Rows13568_13696 :=
  screenA230300Block13568_13632.append screenA230300Block13632_13696

def screenA230300Rows13696_13760 : List CellEndpoint := screenA230300Rows13696_13728++screenA230300Rows13728_13760
theorem screenA230300Block13696_13760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13696 screenA230300Boundary13760 screenA230300Rows13696_13760 :=
  screenA230300Block13696_13728.append screenA230300Block13728_13760

def screenA230300Rows13760_13824 : List CellEndpoint := screenA230300Rows13760_13792++screenA230300Rows13792_13824
theorem screenA230300Block13760_13824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13760 screenA230300Boundary13824 screenA230300Rows13760_13824 :=
  screenA230300Block13760_13792.append screenA230300Block13792_13824

def screenA230300Rows13696_13824 : List CellEndpoint := screenA230300Rows13696_13760++screenA230300Rows13760_13824
theorem screenA230300Block13696_13824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13696 screenA230300Boundary13824 screenA230300Rows13696_13824 :=
  screenA230300Block13696_13760.append screenA230300Block13760_13824

def screenA230300Rows13568_13824 : List CellEndpoint := screenA230300Rows13568_13696++screenA230300Rows13696_13824
theorem screenA230300Block13568_13824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13568 screenA230300Boundary13824 screenA230300Rows13568_13824 :=
  screenA230300Block13568_13696.append screenA230300Block13696_13824

def screenA230300Rows13312_13824 : List CellEndpoint := screenA230300Rows13312_13568++screenA230300Rows13568_13824
theorem screenA230300Block13312_13824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary13824 screenA230300Rows13312_13824 :=
  screenA230300Block13312_13568.append screenA230300Block13568_13824

end V8.RealModel.ScreenGrid
