import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows13312_13344 : List CellEndpoint := [
  ⟨3198888,3510612⟩,
  ⟨3198843,3510572⟩,
  ⟨3198798,3510532⟩,
  ⟨3198753,3510492⟩,
  ⟨3198707,3510452⟩,
  ⟨3198662,3510413⟩,
  ⟨3198617,3510373⟩,
  ⟨3198572,3510333⟩,
  ⟨3198526,3510293⟩,
  ⟨3198481,3510253⟩,
  ⟨3198436,3510213⟩,
  ⟨3198391,3510173⟩,
  ⟨3198345,3510133⟩,
  ⟨3198300,3510093⟩,
  ⟨3198255,3510053⟩,
  ⟨3198210,3510013⟩,
  ⟨3198165,3509973⟩,
  ⟨3198119,3509934⟩,
  ⟨3198074,3509894⟩,
  ⟨3198029,3509854⟩,
  ⟨3197984,3509814⟩,
  ⟨3197938,3509774⟩,
  ⟨3197893,3509734⟩,
  ⟨3197848,3509694⟩,
  ⟨3197803,3509654⟩,
  ⟨3197758,3509614⟩,
  ⟨3197712,3509575⟩,
  ⟨3197667,3509535⟩,
  ⟨3197622,3509495⟩,
  ⟨3197577,3509455⟩,
  ⟨3197532,3509415⟩,
  ⟨3197486,3509375⟩
]

theorem screenA142000Block13312_13344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary13344 screenA142000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13312 screenA142000Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13344_13376 : List CellEndpoint := [
  ⟨3197441,3509335⟩,
  ⟨3197396,3509296⟩,
  ⟨3197351,3509256⟩,
  ⟨3197306,3509216⟩,
  ⟨3197260,3509176⟩,
  ⟨3197215,3509136⟩,
  ⟨3197170,3509096⟩,
  ⟨3197125,3509056⟩,
  ⟨3197080,3509017⟩,
  ⟨3197035,3508977⟩,
  ⟨3196989,3508937⟩,
  ⟨3196944,3508897⟩,
  ⟨3196899,3508857⟩,
  ⟨3196854,3508817⟩,
  ⟨3196809,3508778⟩,
  ⟨3196764,3508738⟩,
  ⟨3196718,3508698⟩,
  ⟨3196673,3508658⟩,
  ⟨3196628,3508618⟩,
  ⟨3196583,3508579⟩,
  ⟨3196538,3508539⟩,
  ⟨3196493,3508499⟩,
  ⟨3196448,3508459⟩,
  ⟨3196402,3508419⟩,
  ⟨3196357,3508379⟩,
  ⟨3196312,3508340⟩,
  ⟨3196267,3508300⟩,
  ⟨3196222,3508260⟩,
  ⟨3196177,3508220⟩,
  ⟨3196132,3508181⟩,
  ⟨3196087,3508141⟩,
  ⟨3196041,3508101⟩
]

theorem screenA142000Block13344_13376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13344 screenA142000Boundary13376 screenA142000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13344 screenA142000Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13376_13408 : List CellEndpoint := [
  ⟨3195996,3508061⟩,
  ⟨3195951,3508021⟩,
  ⟨3195906,3507982⟩,
  ⟨3195861,3507942⟩,
  ⟨3195816,3507902⟩,
  ⟨3195771,3507862⟩,
  ⟨3195726,3507823⟩,
  ⟨3195681,3507783⟩,
  ⟨3195635,3507743⟩,
  ⟨3195590,3507703⟩,
  ⟨3195545,3507664⟩,
  ⟨3195500,3507624⟩,
  ⟨3195455,3507584⟩,
  ⟨3195410,3507544⟩,
  ⟨3195365,3507505⟩,
  ⟨3195320,3507465⟩,
  ⟨3195275,3507425⟩,
  ⟨3195230,3507385⟩,
  ⟨3195185,3507346⟩,
  ⟨3195140,3507306⟩,
  ⟨3195095,3507266⟩,
  ⟨3195049,3507226⟩,
  ⟨3195004,3507187⟩,
  ⟨3194959,3507147⟩,
  ⟨3194914,3507107⟩,
  ⟨3194869,3507068⟩,
  ⟨3194824,3507028⟩,
  ⟨3194779,3506988⟩,
  ⟨3194734,3506948⟩,
  ⟨3194689,3506909⟩,
  ⟨3194644,3506869⟩,
  ⟨3194599,3506829⟩
]

theorem screenA142000Block13376_13408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13376 screenA142000Boundary13408 screenA142000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13376 screenA142000Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13408_13440 : List CellEndpoint := [
  ⟨3194554,3506790⟩,
  ⟨3194509,3506750⟩,
  ⟨3194464,3506710⟩,
  ⟨3194419,3506671⟩,
  ⟨3194374,3506631⟩,
  ⟨3194329,3506591⟩,
  ⟨3194284,3506552⟩,
  ⟨3194239,3506512⟩,
  ⟨3194194,3506472⟩,
  ⟨3194149,3506432⟩,
  ⟨3194104,3506393⟩,
  ⟨3194059,3506353⟩,
  ⟨3194014,3506313⟩,
  ⟨3193969,3506274⟩,
  ⟨3193924,3506234⟩,
  ⟨3193879,3506195⟩,
  ⟨3193834,3506155⟩,
  ⟨3193789,3506115⟩,
  ⟨3193744,3506076⟩,
  ⟨3193699,3506036⟩,
  ⟨3193654,3505996⟩,
  ⟨3193609,3505957⟩,
  ⟨3193564,3505917⟩,
  ⟨3193519,3505877⟩,
  ⟨3193474,3505838⟩,
  ⟨3193429,3505798⟩,
  ⟨3193384,3505758⟩,
  ⟨3193339,3505719⟩,
  ⟨3193294,3505679⟩,
  ⟨3193249,3505640⟩,
  ⟨3193204,3505600⟩,
  ⟨3193159,3505560⟩
]

theorem screenA142000Block13408_13440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13408 screenA142000Boundary13440 screenA142000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13408 screenA142000Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13440_13472 : List CellEndpoint := [
  ⟨3193114,3505521⟩,
  ⟨3193069,3505481⟩,
  ⟨3193024,3505442⟩,
  ⟨3192980,3505402⟩,
  ⟨3192935,3505362⟩,
  ⟨3192890,3505323⟩,
  ⟨3192845,3505283⟩,
  ⟨3192800,3505243⟩,
  ⟨3192755,3505204⟩,
  ⟨3192710,3505164⟩,
  ⟨3192665,3505125⟩,
  ⟨3192620,3505085⟩,
  ⟨3192575,3505046⟩,
  ⟨3192530,3505006⟩,
  ⟨3192485,3504966⟩,
  ⟨3192440,3504927⟩,
  ⟨3192395,3504887⟩,
  ⟨3192351,3504848⟩,
  ⟨3192306,3504808⟩,
  ⟨3192261,3504769⟩,
  ⟨3192216,3504729⟩,
  ⟨3192171,3504689⟩,
  ⟨3192126,3504650⟩,
  ⟨3192081,3504610⟩,
  ⟨3192036,3504571⟩,
  ⟨3191991,3504531⟩,
  ⟨3191946,3504492⟩,
  ⟨3191902,3504452⟩,
  ⟨3191857,3504413⟩,
  ⟨3191812,3504373⟩,
  ⟨3191767,3504333⟩,
  ⟨3191722,3504294⟩
]

theorem screenA142000Block13440_13472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13440 screenA142000Boundary13472 screenA142000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13440 screenA142000Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13472_13504 : List CellEndpoint := [
  ⟨3191677,3504254⟩,
  ⟨3191632,3504215⟩,
  ⟨3191587,3504175⟩,
  ⟨3191543,3504136⟩,
  ⟨3191498,3504096⟩,
  ⟨3191453,3504057⟩,
  ⟨3191408,3504017⟩,
  ⟨3191363,3503978⟩,
  ⟨3191318,3503938⟩,
  ⟨3191273,3503899⟩,
  ⟨3191229,3503859⟩,
  ⟨3191184,3503820⟩,
  ⟨3191139,3503780⟩,
  ⟨3191094,3503741⟩,
  ⟨3191049,3503701⟩,
  ⟨3191004,3503662⟩,
  ⟨3190960,3503622⟩,
  ⟨3190915,3503583⟩,
  ⟨3190870,3503543⟩,
  ⟨3190825,3503504⟩,
  ⟨3190780,3503464⟩,
  ⟨3190735,3503425⟩,
  ⟨3190691,3503385⟩,
  ⟨3190646,3503346⟩,
  ⟨3190601,3503306⟩,
  ⟨3190556,3503267⟩,
  ⟨3190511,3503227⟩,
  ⟨3190466,3503188⟩,
  ⟨3190422,3503149⟩,
  ⟨3190377,3503109⟩,
  ⟨3190332,3503070⟩,
  ⟨3190287,3503030⟩
]

theorem screenA142000Block13472_13504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13472 screenA142000Boundary13504 screenA142000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13472 screenA142000Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13504_13536 : List CellEndpoint := [
  ⟨3190242,3502991⟩,
  ⟨3190198,3502951⟩,
  ⟨3190153,3502912⟩,
  ⟨3190108,3502872⟩,
  ⟨3190063,3502833⟩,
  ⟨3190018,3502793⟩,
  ⟨3189974,3502754⟩,
  ⟨3189929,3502715⟩,
  ⟨3189884,3502675⟩,
  ⟨3189839,3502636⟩,
  ⟨3189795,3502596⟩,
  ⟨3189750,3502557⟩,
  ⟨3189705,3502517⟩,
  ⟨3189660,3502478⟩,
  ⟨3189615,3502439⟩,
  ⟨3189571,3502399⟩,
  ⟨3189526,3502360⟩,
  ⟨3189481,3502320⟩,
  ⟨3189436,3502281⟩,
  ⟨3189392,3502242⟩,
  ⟨3189347,3502202⟩,
  ⟨3189302,3502163⟩,
  ⟨3189257,3502123⟩,
  ⟨3189213,3502084⟩,
  ⟨3189168,3502045⟩,
  ⟨3189123,3502005⟩,
  ⟨3189078,3501966⟩,
  ⟨3189034,3501926⟩,
  ⟨3188989,3501887⟩,
  ⟨3188944,3501848⟩,
  ⟨3188900,3501808⟩,
  ⟨3188855,3501769⟩
]

theorem screenA142000Block13504_13536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13504 screenA142000Boundary13536 screenA142000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13504 screenA142000Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13536_13568 : List CellEndpoint := [
  ⟨3188810,3501730⟩,
  ⟨3188765,3501690⟩,
  ⟨3188721,3501651⟩,
  ⟨3188676,3501612⟩,
  ⟨3188631,3501572⟩,
  ⟨3188587,3501533⟩,
  ⟨3188542,3501493⟩,
  ⟨3188497,3501454⟩,
  ⟨3188452,3501415⟩,
  ⟨3188408,3501375⟩,
  ⟨3188363,3501336⟩,
  ⟨3188318,3501297⟩,
  ⟨3188274,3501257⟩,
  ⟨3188229,3501218⟩,
  ⟨3188184,3501179⟩,
  ⟨3188140,3501139⟩,
  ⟨3188095,3501100⟩,
  ⟨3188050,3501061⟩,
  ⟨3188006,3501021⟩,
  ⟨3187961,3500982⟩,
  ⟨3187916,3500943⟩,
  ⟨3187872,3500903⟩,
  ⟨3187827,3500864⟩,
  ⟨3187782,3500825⟩,
  ⟨3187738,3500785⟩,
  ⟨3187693,3500746⟩,
  ⟨3187648,3500707⟩,
  ⟨3187604,3500668⟩,
  ⟨3187559,3500628⟩,
  ⟨3187514,3500589⟩,
  ⟨3187470,3500550⟩,
  ⟨3187425,3500510⟩
]

theorem screenA142000Block13536_13568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13536 screenA142000Boundary13568 screenA142000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13536 screenA142000Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13568_13600 : List CellEndpoint := [
  ⟨3187380,3500471⟩,
  ⟨3187336,3500432⟩,
  ⟨3187291,3500392⟩,
  ⟨3187247,3500353⟩,
  ⟨3187202,3500314⟩,
  ⟨3187157,3500275⟩,
  ⟨3187113,3500235⟩,
  ⟨3187068,3500196⟩,
  ⟨3187023,3500157⟩,
  ⟨3186979,3500118⟩,
  ⟨3186934,3500078⟩,
  ⟨3186890,3500039⟩,
  ⟨3186845,3500000⟩,
  ⟨3186800,3499961⟩,
  ⟨3186756,3499921⟩,
  ⟨3186711,3499882⟩,
  ⟨3186667,3499843⟩,
  ⟨3186622,3499804⟩,
  ⟨3186577,3499764⟩,
  ⟨3186533,3499725⟩,
  ⟨3186488,3499686⟩,
  ⟨3186444,3499647⟩,
  ⟨3186399,3499607⟩,
  ⟨3186354,3499568⟩,
  ⟨3186310,3499529⟩,
  ⟨3186265,3499490⟩,
  ⟨3186221,3499450⟩,
  ⟨3186176,3499411⟩,
  ⟨3186132,3499372⟩,
  ⟨3186087,3499333⟩,
  ⟨3186042,3499294⟩,
  ⟨3185998,3499254⟩
]

theorem screenA142000Block13568_13600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13568 screenA142000Boundary13600 screenA142000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13568 screenA142000Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13600_13632 : List CellEndpoint := [
  ⟨3185953,3499215⟩,
  ⟨3185909,3499176⟩,
  ⟨3185864,3499137⟩,
  ⟨3185820,3499097⟩,
  ⟨3185775,3499058⟩,
  ⟨3185731,3499019⟩,
  ⟨3185686,3498980⟩,
  ⟨3185641,3498941⟩,
  ⟨3185597,3498902⟩,
  ⟨3185552,3498862⟩,
  ⟨3185508,3498823⟩,
  ⟨3185463,3498784⟩,
  ⟨3185419,3498745⟩,
  ⟨3185374,3498706⟩,
  ⟨3185330,3498666⟩,
  ⟨3185285,3498627⟩,
  ⟨3185241,3498588⟩,
  ⟨3185196,3498549⟩,
  ⟨3185152,3498510⟩,
  ⟨3185107,3498471⟩,
  ⟨3185063,3498431⟩,
  ⟨3185018,3498392⟩,
  ⟨3184974,3498353⟩,
  ⟨3184929,3498314⟩,
  ⟨3184885,3498275⟩,
  ⟨3184840,3498236⟩,
  ⟨3184796,3498197⟩,
  ⟨3184751,3498157⟩,
  ⟨3184707,3498118⟩,
  ⟨3184662,3498079⟩,
  ⟨3184618,3498040⟩,
  ⟨3184573,3498001⟩
]

theorem screenA142000Block13600_13632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13600 screenA142000Boundary13632 screenA142000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13600 screenA142000Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13632_13664 : List CellEndpoint := [
  ⟨3184529,3497962⟩,
  ⟨3184484,3497923⟩,
  ⟨3184440,3497883⟩,
  ⟨3184395,3497844⟩,
  ⟨3184351,3497805⟩,
  ⟨3184306,3497766⟩,
  ⟨3184262,3497727⟩,
  ⟨3184217,3497688⟩,
  ⟨3184173,3497649⟩,
  ⟨3184128,3497610⟩,
  ⟨3184084,3497571⟩,
  ⟨3184039,3497531⟩,
  ⟨3183995,3497492⟩,
  ⟨3183950,3497453⟩,
  ⟨3183906,3497414⟩,
  ⟨3183862,3497375⟩,
  ⟨3183817,3497336⟩,
  ⟨3183773,3497297⟩,
  ⟨3183728,3497258⟩,
  ⟨3183684,3497219⟩,
  ⟨3183639,3497180⟩,
  ⟨3183595,3497141⟩,
  ⟨3183550,3497101⟩,
  ⟨3183506,3497062⟩,
  ⟨3183462,3497023⟩,
  ⟨3183417,3496984⟩,
  ⟨3183373,3496945⟩,
  ⟨3183328,3496906⟩,
  ⟨3183284,3496867⟩,
  ⟨3183239,3496828⟩,
  ⟨3183195,3496789⟩,
  ⟨3183151,3496750⟩
]

theorem screenA142000Block13632_13664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13632 screenA142000Boundary13664 screenA142000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13632 screenA142000Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13664_13696 : List CellEndpoint := [
  ⟨3183106,3496711⟩,
  ⟨3183062,3496672⟩,
  ⟨3183017,3496633⟩,
  ⟨3182973,3496594⟩,
  ⟨3182929,3496555⟩,
  ⟨3182884,3496516⟩,
  ⟨3182840,3496477⟩,
  ⟨3182795,3496438⟩,
  ⟨3182751,3496399⟩,
  ⟨3182707,3496359⟩,
  ⟨3182662,3496320⟩,
  ⟨3182618,3496281⟩,
  ⟨3182573,3496242⟩,
  ⟨3182529,3496203⟩,
  ⟨3182485,3496164⟩,
  ⟨3182440,3496125⟩,
  ⟨3182396,3496086⟩,
  ⟨3182352,3496047⟩,
  ⟨3182307,3496008⟩,
  ⟨3182263,3495969⟩,
  ⟨3182218,3495930⟩,
  ⟨3182174,3495891⟩,
  ⟨3182130,3495852⟩,
  ⟨3182085,3495813⟩,
  ⟨3182041,3495774⟩,
  ⟨3181997,3495735⟩,
  ⟨3181952,3495696⟩,
  ⟨3181908,3495657⟩,
  ⟨3181864,3495618⟩,
  ⟨3181819,3495579⟩,
  ⟨3181775,3495540⟩,
  ⟨3181731,3495501⟩
]

theorem screenA142000Block13664_13696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13664 screenA142000Boundary13696 screenA142000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13664 screenA142000Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13696_13728 : List CellEndpoint := [
  ⟨3181686,3495463⟩,
  ⟨3181642,3495424⟩,
  ⟨3181598,3495385⟩,
  ⟨3181553,3495346⟩,
  ⟨3181509,3495307⟩,
  ⟨3181465,3495268⟩,
  ⟨3181420,3495229⟩,
  ⟨3181376,3495190⟩,
  ⟨3181332,3495151⟩,
  ⟨3181287,3495112⟩,
  ⟨3181243,3495073⟩,
  ⟨3181199,3495034⟩,
  ⟨3181155,3494995⟩,
  ⟨3181110,3494956⟩,
  ⟨3181066,3494917⟩,
  ⟨3181022,3494878⟩,
  ⟨3180977,3494839⟩,
  ⟨3180933,3494800⟩,
  ⟨3180889,3494761⟩,
  ⟨3180844,3494723⟩,
  ⟨3180800,3494684⟩,
  ⟨3180756,3494645⟩,
  ⟨3180712,3494606⟩,
  ⟨3180667,3494567⟩,
  ⟨3180623,3494528⟩,
  ⟨3180579,3494489⟩,
  ⟨3180535,3494450⟩,
  ⟨3180490,3494411⟩,
  ⟨3180446,3494372⟩,
  ⟨3180402,3494333⟩,
  ⟨3180357,3494294⟩,
  ⟨3180313,3494256⟩
]

theorem screenA142000Block13696_13728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13696 screenA142000Boundary13728 screenA142000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13696 screenA142000Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13728_13760 : List CellEndpoint := [
  ⟨3180269,3494217⟩,
  ⟨3180225,3494178⟩,
  ⟨3180180,3494139⟩,
  ⟨3180136,3494100⟩,
  ⟨3180092,3494061⟩,
  ⟨3180048,3494022⟩,
  ⟨3180003,3493983⟩,
  ⟨3179959,3493945⟩,
  ⟨3179915,3493906⟩,
  ⟨3179871,3493867⟩,
  ⟨3179827,3493828⟩,
  ⟨3179782,3493789⟩,
  ⟨3179738,3493750⟩,
  ⟨3179694,3493711⟩,
  ⟨3179650,3493672⟩,
  ⟨3179605,3493634⟩,
  ⟨3179561,3493595⟩,
  ⟨3179517,3493556⟩,
  ⟨3179473,3493517⟩,
  ⟨3179429,3493478⟩,
  ⟨3179384,3493439⟩,
  ⟨3179340,3493400⟩,
  ⟨3179296,3493362⟩,
  ⟨3179252,3493323⟩,
  ⟨3179208,3493284⟩,
  ⟨3179163,3493245⟩,
  ⟨3179119,3493206⟩,
  ⟨3179075,3493167⟩,
  ⟨3179031,3493129⟩,
  ⟨3178987,3493090⟩,
  ⟨3178942,3493051⟩,
  ⟨3178898,3493012⟩
]

theorem screenA142000Block13728_13760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13728 screenA142000Boundary13760 screenA142000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13728 screenA142000Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13760_13792 : List CellEndpoint := [
  ⟨3178854,3492973⟩,
  ⟨3178810,3492935⟩,
  ⟨3178766,3492896⟩,
  ⟨3178721,3492857⟩,
  ⟨3178677,3492818⟩,
  ⟨3178633,3492779⟩,
  ⟨3178589,3492741⟩,
  ⟨3178545,3492702⟩,
  ⟨3178501,3492663⟩,
  ⟨3178456,3492624⟩,
  ⟨3178412,3492585⟩,
  ⟨3178368,3492547⟩,
  ⟨3178324,3492508⟩,
  ⟨3178280,3492469⟩,
  ⟨3178236,3492430⟩,
  ⟨3178191,3492391⟩,
  ⟨3178147,3492353⟩,
  ⟨3178103,3492314⟩,
  ⟨3178059,3492275⟩,
  ⟨3178015,3492236⟩,
  ⟨3177971,3492198⟩,
  ⟨3177927,3492159⟩,
  ⟨3177883,3492120⟩,
  ⟨3177838,3492081⟩,
  ⟨3177794,3492043⟩,
  ⟨3177750,3492004⟩,
  ⟨3177706,3491965⟩,
  ⟨3177662,3491926⟩,
  ⟨3177618,3491888⟩,
  ⟨3177574,3491849⟩,
  ⟨3177530,3491810⟩,
  ⟨3177485,3491771⟩
]

theorem screenA142000Block13760_13792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13760 screenA142000Boundary13792 screenA142000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13760 screenA142000Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13792_13824 : List CellEndpoint := [
  ⟨3177441,3491733⟩,
  ⟨3177397,3491694⟩,
  ⟨3177353,3491655⟩,
  ⟨3177309,3491616⟩,
  ⟨3177265,3491578⟩,
  ⟨3177221,3491539⟩,
  ⟨3177177,3491500⟩,
  ⟨3177133,3491462⟩,
  ⟨3177089,3491423⟩,
  ⟨3177045,3491384⟩,
  ⟨3177000,3491345⟩,
  ⟨3176956,3491307⟩,
  ⟨3176912,3491268⟩,
  ⟨3176868,3491229⟩,
  ⟨3176824,3491191⟩,
  ⟨3176780,3491152⟩,
  ⟨3176736,3491113⟩,
  ⟨3176692,3491074⟩,
  ⟨3176648,3491036⟩,
  ⟨3176604,3490997⟩,
  ⟨3176560,3490958⟩,
  ⟨3176516,3490920⟩,
  ⟨3176472,3490881⟩,
  ⟨3176428,3490842⟩,
  ⟨3176384,3490804⟩,
  ⟨3176340,3490765⟩,
  ⟨3176295,3490726⟩,
  ⟨3176251,3490688⟩,
  ⟨3176207,3490649⟩,
  ⟨3176163,3490610⟩,
  ⟨3176119,3490572⟩,
  ⟨3176075,3490533⟩
]

theorem screenA142000Block13792_13824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13792 screenA142000Boundary13824 screenA142000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13792 screenA142000Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13312_13376 : List CellEndpoint := screenA142000Rows13312_13344++screenA142000Rows13344_13376
theorem screenA142000Block13312_13376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary13376 screenA142000Rows13312_13376 :=
  screenA142000Block13312_13344.append screenA142000Block13344_13376

def screenA142000Rows13376_13440 : List CellEndpoint := screenA142000Rows13376_13408++screenA142000Rows13408_13440
theorem screenA142000Block13376_13440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13376 screenA142000Boundary13440 screenA142000Rows13376_13440 :=
  screenA142000Block13376_13408.append screenA142000Block13408_13440

def screenA142000Rows13312_13440 : List CellEndpoint := screenA142000Rows13312_13376++screenA142000Rows13376_13440
theorem screenA142000Block13312_13440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary13440 screenA142000Rows13312_13440 :=
  screenA142000Block13312_13376.append screenA142000Block13376_13440

def screenA142000Rows13440_13504 : List CellEndpoint := screenA142000Rows13440_13472++screenA142000Rows13472_13504
theorem screenA142000Block13440_13504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13440 screenA142000Boundary13504 screenA142000Rows13440_13504 :=
  screenA142000Block13440_13472.append screenA142000Block13472_13504

def screenA142000Rows13504_13568 : List CellEndpoint := screenA142000Rows13504_13536++screenA142000Rows13536_13568
theorem screenA142000Block13504_13568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13504 screenA142000Boundary13568 screenA142000Rows13504_13568 :=
  screenA142000Block13504_13536.append screenA142000Block13536_13568

def screenA142000Rows13440_13568 : List CellEndpoint := screenA142000Rows13440_13504++screenA142000Rows13504_13568
theorem screenA142000Block13440_13568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13440 screenA142000Boundary13568 screenA142000Rows13440_13568 :=
  screenA142000Block13440_13504.append screenA142000Block13504_13568

def screenA142000Rows13312_13568 : List CellEndpoint := screenA142000Rows13312_13440++screenA142000Rows13440_13568
theorem screenA142000Block13312_13568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary13568 screenA142000Rows13312_13568 :=
  screenA142000Block13312_13440.append screenA142000Block13440_13568

def screenA142000Rows13568_13632 : List CellEndpoint := screenA142000Rows13568_13600++screenA142000Rows13600_13632
theorem screenA142000Block13568_13632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13568 screenA142000Boundary13632 screenA142000Rows13568_13632 :=
  screenA142000Block13568_13600.append screenA142000Block13600_13632

def screenA142000Rows13632_13696 : List CellEndpoint := screenA142000Rows13632_13664++screenA142000Rows13664_13696
theorem screenA142000Block13632_13696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13632 screenA142000Boundary13696 screenA142000Rows13632_13696 :=
  screenA142000Block13632_13664.append screenA142000Block13664_13696

def screenA142000Rows13568_13696 : List CellEndpoint := screenA142000Rows13568_13632++screenA142000Rows13632_13696
theorem screenA142000Block13568_13696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13568 screenA142000Boundary13696 screenA142000Rows13568_13696 :=
  screenA142000Block13568_13632.append screenA142000Block13632_13696

def screenA142000Rows13696_13760 : List CellEndpoint := screenA142000Rows13696_13728++screenA142000Rows13728_13760
theorem screenA142000Block13696_13760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13696 screenA142000Boundary13760 screenA142000Rows13696_13760 :=
  screenA142000Block13696_13728.append screenA142000Block13728_13760

def screenA142000Rows13760_13824 : List CellEndpoint := screenA142000Rows13760_13792++screenA142000Rows13792_13824
theorem screenA142000Block13760_13824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13760 screenA142000Boundary13824 screenA142000Rows13760_13824 :=
  screenA142000Block13760_13792.append screenA142000Block13792_13824

def screenA142000Rows13696_13824 : List CellEndpoint := screenA142000Rows13696_13760++screenA142000Rows13760_13824
theorem screenA142000Block13696_13824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13696 screenA142000Boundary13824 screenA142000Rows13696_13824 :=
  screenA142000Block13696_13760.append screenA142000Block13760_13824

def screenA142000Rows13568_13824 : List CellEndpoint := screenA142000Rows13568_13696++screenA142000Rows13696_13824
theorem screenA142000Block13568_13824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13568 screenA142000Boundary13824 screenA142000Rows13568_13824 :=
  screenA142000Block13568_13696.append screenA142000Block13696_13824

def screenA142000Rows13312_13824 : List CellEndpoint := screenA142000Rows13312_13568++screenA142000Rows13568_13824
theorem screenA142000Block13312_13824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary13824 screenA142000Rows13312_13824 :=
  screenA142000Block13312_13568.append screenA142000Block13568_13824

end V8.RealModel.ScreenGrid
