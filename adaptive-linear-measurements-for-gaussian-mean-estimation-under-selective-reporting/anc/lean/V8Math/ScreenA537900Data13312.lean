import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows13312_13344 : List CellEndpoint := [
  ⟨3587903,3870257⟩,
  ⟨3587862,3870220⟩,
  ⟨3587822,3870184⟩,
  ⟨3587781,3870147⟩,
  ⟨3587740,3870110⟩,
  ⟨3587700,3870074⟩,
  ⟨3587659,3870037⟩,
  ⟨3587618,3870001⟩,
  ⟨3587578,3869964⟩,
  ⟨3587537,3869927⟩,
  ⟨3587496,3869891⟩,
  ⟨3587456,3869854⟩,
  ⟨3587415,3869818⟩,
  ⟨3587374,3869781⟩,
  ⟨3587334,3869744⟩,
  ⟨3587293,3869708⟩,
  ⟨3587252,3869671⟩,
  ⟨3587212,3869635⟩,
  ⟨3587171,3869598⟩,
  ⟨3587131,3869561⟩,
  ⟨3587090,3869525⟩,
  ⟨3587049,3869488⟩,
  ⟨3587009,3869452⟩,
  ⟨3586968,3869415⟩,
  ⟨3586927,3869379⟩,
  ⟨3586887,3869342⟩,
  ⟨3586846,3869305⟩,
  ⟨3586806,3869269⟩,
  ⟨3586765,3869232⟩,
  ⟨3586724,3869196⟩,
  ⟨3586684,3869159⟩,
  ⟨3586643,3869123⟩
]

theorem screenA537900Block13312_13344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary13344 screenA537900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13312 screenA537900Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13344_13376 : List CellEndpoint := [
  ⟨3586603,3869086⟩,
  ⟨3586562,3869050⟩,
  ⟨3586521,3869013⟩,
  ⟨3586481,3868977⟩,
  ⟨3586440,3868940⟩,
  ⟨3586400,3868903⟩,
  ⟨3586359,3868867⟩,
  ⟨3586318,3868830⟩,
  ⟨3586278,3868794⟩,
  ⟨3586237,3868757⟩,
  ⟨3586197,3868721⟩,
  ⟨3586156,3868684⟩,
  ⟨3586115,3868648⟩,
  ⟨3586075,3868611⟩,
  ⟨3586034,3868575⟩,
  ⟨3585994,3868538⟩,
  ⟨3585953,3868502⟩,
  ⟨3585913,3868465⟩,
  ⟨3585872,3868429⟩,
  ⟨3585832,3868392⟩,
  ⟨3585791,3868356⟩,
  ⟨3585750,3868319⟩,
  ⟨3585710,3868283⟩,
  ⟨3585669,3868246⟩,
  ⟨3585629,3868210⟩,
  ⟨3585588,3868173⟩,
  ⟨3585548,3868137⟩,
  ⟨3585507,3868100⟩,
  ⟨3585467,3868064⟩,
  ⟨3585426,3868027⟩,
  ⟨3585386,3867991⟩,
  ⟨3585345,3867954⟩
]

theorem screenA537900Block13344_13376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13344 screenA537900Boundary13376 screenA537900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13344 screenA537900Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13376_13408 : List CellEndpoint := [
  ⟨3585304,3867918⟩,
  ⟨3585264,3867881⟩,
  ⟨3585223,3867845⟩,
  ⟨3585183,3867808⟩,
  ⟨3585142,3867772⟩,
  ⟨3585102,3867736⟩,
  ⟨3585061,3867699⟩,
  ⟨3585021,3867663⟩,
  ⟨3584980,3867626⟩,
  ⟨3584940,3867590⟩,
  ⟨3584899,3867553⟩,
  ⟨3584859,3867517⟩,
  ⟨3584818,3867480⟩,
  ⟨3584778,3867444⟩,
  ⟨3584737,3867408⟩,
  ⟨3584697,3867371⟩,
  ⟨3584656,3867335⟩,
  ⟨3584616,3867298⟩,
  ⟨3584575,3867262⟩,
  ⟨3584535,3867225⟩,
  ⟨3584494,3867189⟩,
  ⟨3584454,3867153⟩,
  ⟨3584413,3867116⟩,
  ⟨3584373,3867080⟩,
  ⟨3584332,3867043⟩,
  ⟨3584292,3867007⟩,
  ⟨3584252,3866970⟩,
  ⟨3584211,3866934⟩,
  ⟨3584171,3866898⟩,
  ⟨3584130,3866861⟩,
  ⟨3584090,3866825⟩,
  ⟨3584049,3866788⟩
]

theorem screenA537900Block13376_13408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13376 screenA537900Boundary13408 screenA537900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13376 screenA537900Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13408_13440 : List CellEndpoint := [
  ⟨3584009,3866752⟩,
  ⟨3583968,3866716⟩,
  ⟨3583928,3866679⟩,
  ⟨3583887,3866643⟩,
  ⟨3583847,3866607⟩,
  ⟨3583807,3866570⟩,
  ⟨3583766,3866534⟩,
  ⟨3583726,3866497⟩,
  ⟨3583685,3866461⟩,
  ⟨3583645,3866425⟩,
  ⟨3583604,3866388⟩,
  ⟨3583564,3866352⟩,
  ⟨3583523,3866316⟩,
  ⟨3583483,3866279⟩,
  ⟨3583443,3866243⟩,
  ⟨3583402,3866206⟩,
  ⟨3583362,3866170⟩,
  ⟨3583321,3866134⟩,
  ⟨3583281,3866097⟩,
  ⟨3583241,3866061⟩,
  ⟨3583200,3866025⟩,
  ⟨3583160,3865988⟩,
  ⟨3583119,3865952⟩,
  ⟨3583079,3865916⟩,
  ⟨3583038,3865879⟩,
  ⟨3582998,3865843⟩,
  ⟨3582958,3865807⟩,
  ⟨3582917,3865770⟩,
  ⟨3582877,3865734⟩,
  ⟨3582836,3865698⟩,
  ⟨3582796,3865661⟩,
  ⟨3582756,3865625⟩
]

theorem screenA537900Block13408_13440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13408 screenA537900Boundary13440 screenA537900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13408 screenA537900Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13440_13472 : List CellEndpoint := [
  ⟨3582715,3865589⟩,
  ⟨3582675,3865552⟩,
  ⟨3582635,3865516⟩,
  ⟨3582594,3865480⟩,
  ⟨3582554,3865443⟩,
  ⟨3582513,3865407⟩,
  ⟨3582473,3865371⟩,
  ⟨3582433,3865335⟩,
  ⟨3582392,3865298⟩,
  ⟨3582352,3865262⟩,
  ⟨3582312,3865226⟩,
  ⟨3582271,3865189⟩,
  ⟨3582231,3865153⟩,
  ⟨3582191,3865117⟩,
  ⟨3582150,3865081⟩,
  ⟨3582110,3865044⟩,
  ⟨3582070,3865008⟩,
  ⟨3582029,3864972⟩,
  ⟨3581989,3864935⟩,
  ⟨3581949,3864899⟩,
  ⟨3581908,3864863⟩,
  ⟨3581868,3864827⟩,
  ⟨3581828,3864790⟩,
  ⟨3581787,3864754⟩,
  ⟨3581747,3864718⟩,
  ⟨3581707,3864682⟩,
  ⟨3581666,3864645⟩,
  ⟨3581626,3864609⟩,
  ⟨3581586,3864573⟩,
  ⟨3581545,3864537⟩,
  ⟨3581505,3864500⟩,
  ⟨3581465,3864464⟩
]

theorem screenA537900Block13440_13472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13440 screenA537900Boundary13472 screenA537900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13440 screenA537900Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13472_13504 : List CellEndpoint := [
  ⟨3581424,3864428⟩,
  ⟨3581384,3864392⟩,
  ⟨3581344,3864355⟩,
  ⟨3581303,3864319⟩,
  ⟨3581263,3864283⟩,
  ⟨3581223,3864247⟩,
  ⟨3581183,3864210⟩,
  ⟨3581142,3864174⟩,
  ⟨3581102,3864138⟩,
  ⟨3581062,3864102⟩,
  ⟨3581021,3864066⟩,
  ⟨3580981,3864029⟩,
  ⟨3580941,3863993⟩,
  ⟨3580901,3863957⟩,
  ⟨3580860,3863921⟩,
  ⟨3580820,3863885⟩,
  ⟨3580780,3863848⟩,
  ⟨3580740,3863812⟩,
  ⟨3580699,3863776⟩,
  ⟨3580659,3863740⟩,
  ⟨3580619,3863704⟩,
  ⟨3580579,3863667⟩,
  ⟨3580538,3863631⟩,
  ⟨3580498,3863595⟩,
  ⟨3580458,3863559⟩,
  ⟨3580418,3863523⟩,
  ⟨3580377,3863486⟩,
  ⟨3580337,3863450⟩,
  ⟨3580297,3863414⟩,
  ⟨3580257,3863378⟩,
  ⟨3580216,3863342⟩,
  ⟨3580176,3863306⟩
]

theorem screenA537900Block13472_13504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13472 screenA537900Boundary13504 screenA537900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13472 screenA537900Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13504_13536 : List CellEndpoint := [
  ⟨3580136,3863269⟩,
  ⟨3580096,3863233⟩,
  ⟨3580055,3863197⟩,
  ⟨3580015,3863161⟩,
  ⟨3579975,3863125⟩,
  ⟨3579935,3863089⟩,
  ⟨3579895,3863052⟩,
  ⟨3579854,3863016⟩,
  ⟨3579814,3862980⟩,
  ⟨3579774,3862944⟩,
  ⟨3579734,3862908⟩,
  ⟨3579694,3862872⟩,
  ⟨3579653,3862836⟩,
  ⟨3579613,3862799⟩,
  ⟨3579573,3862763⟩,
  ⟨3579533,3862727⟩,
  ⟨3579493,3862691⟩,
  ⟨3579452,3862655⟩,
  ⟨3579412,3862619⟩,
  ⟨3579372,3862583⟩,
  ⟨3579332,3862547⟩,
  ⟨3579292,3862510⟩,
  ⟨3579252,3862474⟩,
  ⟨3579211,3862438⟩,
  ⟨3579171,3862402⟩,
  ⟨3579131,3862366⟩,
  ⟨3579091,3862330⟩,
  ⟨3579051,3862294⟩,
  ⟨3579011,3862258⟩,
  ⟨3578970,3862222⟩,
  ⟨3578930,3862186⟩,
  ⟨3578890,3862149⟩
]

theorem screenA537900Block13504_13536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13504 screenA537900Boundary13536 screenA537900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13504 screenA537900Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13536_13568 : List CellEndpoint := [
  ⟨3578850,3862113⟩,
  ⟨3578810,3862077⟩,
  ⟨3578770,3862041⟩,
  ⟨3578730,3862005⟩,
  ⟨3578689,3861969⟩,
  ⟨3578649,3861933⟩,
  ⟨3578609,3861897⟩,
  ⟨3578569,3861861⟩,
  ⟨3578529,3861825⟩,
  ⟨3578489,3861789⟩,
  ⟨3578449,3861753⟩,
  ⟨3578408,3861717⟩,
  ⟨3578368,3861681⟩,
  ⟨3578328,3861644⟩,
  ⟨3578288,3861608⟩,
  ⟨3578248,3861572⟩,
  ⟨3578208,3861536⟩,
  ⟨3578168,3861500⟩,
  ⟨3578128,3861464⟩,
  ⟨3578087,3861428⟩,
  ⟨3578047,3861392⟩,
  ⟨3578007,3861356⟩,
  ⟨3577967,3861320⟩,
  ⟨3577927,3861284⟩,
  ⟨3577887,3861248⟩,
  ⟨3577847,3861212⟩,
  ⟨3577807,3861176⟩,
  ⟨3577767,3861140⟩,
  ⟨3577727,3861104⟩,
  ⟨3577686,3861068⟩,
  ⟨3577646,3861032⟩,
  ⟨3577606,3860996⟩
]

theorem screenA537900Block13536_13568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13536 screenA537900Boundary13568 screenA537900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13536 screenA537900Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13568_13600 : List CellEndpoint := [
  ⟨3577566,3860960⟩,
  ⟨3577526,3860924⟩,
  ⟨3577486,3860888⟩,
  ⟨3577446,3860852⟩,
  ⟨3577406,3860816⟩,
  ⟨3577366,3860780⟩,
  ⟨3577326,3860744⟩,
  ⟨3577286,3860708⟩,
  ⟨3577246,3860672⟩,
  ⟨3577206,3860636⟩,
  ⟨3577165,3860600⟩,
  ⟨3577125,3860564⟩,
  ⟨3577085,3860528⟩,
  ⟨3577045,3860492⟩,
  ⟨3577005,3860456⟩,
  ⟨3576965,3860420⟩,
  ⟨3576925,3860384⟩,
  ⟨3576885,3860348⟩,
  ⟨3576845,3860312⟩,
  ⟨3576805,3860276⟩,
  ⟨3576765,3860240⟩,
  ⟨3576725,3860204⟩,
  ⟨3576685,3860168⟩,
  ⟨3576645,3860132⟩,
  ⟨3576605,3860096⟩,
  ⟨3576565,3860060⟩,
  ⟨3576525,3860024⟩,
  ⟨3576485,3859988⟩,
  ⟨3576445,3859952⟩,
  ⟨3576405,3859916⟩,
  ⟨3576365,3859880⟩,
  ⟨3576325,3859845⟩
]

theorem screenA537900Block13568_13600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13568 screenA537900Boundary13600 screenA537900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13568 screenA537900Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13600_13632 : List CellEndpoint := [
  ⟨3576285,3859809⟩,
  ⟨3576245,3859773⟩,
  ⟨3576205,3859737⟩,
  ⟨3576165,3859701⟩,
  ⟨3576125,3859665⟩,
  ⟨3576085,3859629⟩,
  ⟨3576045,3859593⟩,
  ⟨3576005,3859557⟩,
  ⟨3575965,3859521⟩,
  ⟨3575925,3859485⟩,
  ⟨3575885,3859449⟩,
  ⟨3575845,3859413⟩,
  ⟨3575805,3859378⟩,
  ⟨3575765,3859342⟩,
  ⟨3575725,3859306⟩,
  ⟨3575685,3859270⟩,
  ⟨3575645,3859234⟩,
  ⟨3575605,3859198⟩,
  ⟨3575565,3859162⟩,
  ⟨3575525,3859126⟩,
  ⟨3575485,3859090⟩,
  ⟨3575445,3859054⟩,
  ⟨3575405,3859019⟩,
  ⟨3575365,3858983⟩,
  ⟨3575325,3858947⟩,
  ⟨3575285,3858911⟩,
  ⟨3575245,3858875⟩,
  ⟨3575205,3858839⟩,
  ⟨3575165,3858803⟩,
  ⟨3575126,3858767⟩,
  ⟨3575086,3858732⟩,
  ⟨3575046,3858696⟩
]

theorem screenA537900Block13600_13632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13600 screenA537900Boundary13632 screenA537900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13600 screenA537900Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13632_13664 : List CellEndpoint := [
  ⟨3575006,3858660⟩,
  ⟨3574966,3858624⟩,
  ⟨3574926,3858588⟩,
  ⟨3574886,3858552⟩,
  ⟨3574846,3858516⟩,
  ⟨3574806,3858481⟩,
  ⟨3574766,3858445⟩,
  ⟨3574726,3858409⟩,
  ⟨3574686,3858373⟩,
  ⟨3574646,3858337⟩,
  ⟨3574606,3858301⟩,
  ⟨3574567,3858265⟩,
  ⟨3574527,3858230⟩,
  ⟨3574487,3858194⟩,
  ⟨3574447,3858158⟩,
  ⟨3574407,3858122⟩,
  ⟨3574367,3858086⟩,
  ⟨3574327,3858051⟩,
  ⟨3574287,3858015⟩,
  ⟨3574247,3857979⟩,
  ⟨3574208,3857943⟩,
  ⟨3574168,3857907⟩,
  ⟨3574128,3857871⟩,
  ⟨3574088,3857836⟩,
  ⟨3574048,3857800⟩,
  ⟨3574008,3857764⟩,
  ⟨3573968,3857728⟩,
  ⟨3573928,3857692⟩,
  ⟨3573889,3857657⟩,
  ⟨3573849,3857621⟩,
  ⟨3573809,3857585⟩,
  ⟨3573769,3857549⟩
]

theorem screenA537900Block13632_13664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13632 screenA537900Boundary13664 screenA537900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13632 screenA537900Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13664_13696 : List CellEndpoint := [
  ⟨3573729,3857513⟩,
  ⟨3573689,3857478⟩,
  ⟨3573649,3857442⟩,
  ⟨3573610,3857406⟩,
  ⟨3573570,3857370⟩,
  ⟨3573530,3857335⟩,
  ⟨3573490,3857299⟩,
  ⟨3573450,3857263⟩,
  ⟨3573410,3857227⟩,
  ⟨3573370,3857191⟩,
  ⟨3573331,3857156⟩,
  ⟨3573291,3857120⟩,
  ⟨3573251,3857084⟩,
  ⟨3573211,3857048⟩,
  ⟨3573171,3857013⟩,
  ⟨3573131,3856977⟩,
  ⟨3573092,3856941⟩,
  ⟨3573052,3856905⟩,
  ⟨3573012,3856870⟩,
  ⟨3572972,3856834⟩,
  ⟨3572932,3856798⟩,
  ⟨3572893,3856762⟩,
  ⟨3572853,3856727⟩,
  ⟨3572813,3856691⟩,
  ⟨3572773,3856655⟩,
  ⟨3572733,3856619⟩,
  ⟨3572694,3856584⟩,
  ⟨3572654,3856548⟩,
  ⟨3572614,3856512⟩,
  ⟨3572574,3856477⟩,
  ⟨3572534,3856441⟩,
  ⟨3572495,3856405⟩
]

theorem screenA537900Block13664_13696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13664 screenA537900Boundary13696 screenA537900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13664 screenA537900Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13696_13728 : List CellEndpoint := [
  ⟨3572455,3856369⟩,
  ⟨3572415,3856334⟩,
  ⟨3572375,3856298⟩,
  ⟨3572336,3856262⟩,
  ⟨3572296,3856227⟩,
  ⟨3572256,3856191⟩,
  ⟨3572216,3856155⟩,
  ⟨3572176,3856119⟩,
  ⟨3572137,3856084⟩,
  ⟨3572097,3856048⟩,
  ⟨3572057,3856012⟩,
  ⟨3572017,3855977⟩,
  ⟨3571978,3855941⟩,
  ⟨3571938,3855905⟩,
  ⟨3571898,3855870⟩,
  ⟨3571858,3855834⟩,
  ⟨3571819,3855798⟩,
  ⟨3571779,3855763⟩,
  ⟨3571739,3855727⟩,
  ⟨3571699,3855691⟩,
  ⟨3571660,3855656⟩,
  ⟨3571620,3855620⟩,
  ⟨3571580,3855584⟩,
  ⟨3571540,3855549⟩,
  ⟨3571501,3855513⟩,
  ⟨3571461,3855477⟩,
  ⟨3571421,3855442⟩,
  ⟨3571381,3855406⟩,
  ⟨3571342,3855370⟩,
  ⟨3571302,3855335⟩,
  ⟨3571262,3855299⟩,
  ⟨3571223,3855263⟩
]

theorem screenA537900Block13696_13728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13696 screenA537900Boundary13728 screenA537900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13696 screenA537900Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13728_13760 : List CellEndpoint := [
  ⟨3571183,3855228⟩,
  ⟨3571143,3855192⟩,
  ⟨3571103,3855156⟩,
  ⟨3571064,3855121⟩,
  ⟨3571024,3855085⟩,
  ⟨3570984,3855050⟩,
  ⟨3570945,3855014⟩,
  ⟨3570905,3854978⟩,
  ⟨3570865,3854943⟩,
  ⟨3570825,3854907⟩,
  ⟨3570786,3854871⟩,
  ⟨3570746,3854836⟩,
  ⟨3570706,3854800⟩,
  ⟨3570667,3854765⟩,
  ⟨3570627,3854729⟩,
  ⟨3570587,3854693⟩,
  ⟨3570548,3854658⟩,
  ⟨3570508,3854622⟩,
  ⟨3570468,3854587⟩,
  ⟨3570429,3854551⟩,
  ⟨3570389,3854515⟩,
  ⟨3570349,3854480⟩,
  ⟨3570310,3854444⟩,
  ⟨3570270,3854409⟩,
  ⟨3570230,3854373⟩,
  ⟨3570191,3854337⟩,
  ⟨3570151,3854302⟩,
  ⟨3570111,3854266⟩,
  ⟨3570072,3854231⟩,
  ⟨3570032,3854195⟩,
  ⟨3569992,3854160⟩,
  ⟨3569953,3854124⟩
]

theorem screenA537900Block13728_13760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13728 screenA537900Boundary13760 screenA537900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13728 screenA537900Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13760_13792 : List CellEndpoint := [
  ⟨3569913,3854088⟩,
  ⟨3569873,3854053⟩,
  ⟨3569834,3854017⟩,
  ⟨3569794,3853982⟩,
  ⟨3569754,3853946⟩,
  ⟨3569715,3853911⟩,
  ⟨3569675,3853875⟩,
  ⟨3569636,3853840⟩,
  ⟨3569596,3853804⟩,
  ⟨3569556,3853768⟩,
  ⟨3569517,3853733⟩,
  ⟨3569477,3853697⟩,
  ⟨3569437,3853662⟩,
  ⟨3569398,3853626⟩,
  ⟨3569358,3853591⟩,
  ⟨3569319,3853555⟩,
  ⟨3569279,3853520⟩,
  ⟨3569239,3853484⟩,
  ⟨3569200,3853449⟩,
  ⟨3569160,3853413⟩,
  ⟨3569121,3853378⟩,
  ⟨3569081,3853342⟩,
  ⟨3569041,3853307⟩,
  ⟨3569002,3853271⟩,
  ⟨3568962,3853236⟩,
  ⟨3568923,3853200⟩,
  ⟨3568883,3853165⟩,
  ⟨3568844,3853129⟩,
  ⟨3568804,3853093⟩,
  ⟨3568764,3853058⟩,
  ⟨3568725,3853022⟩,
  ⟨3568685,3852987⟩
]

theorem screenA537900Block13760_13792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13760 screenA537900Boundary13792 screenA537900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13760 screenA537900Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13792_13824 : List CellEndpoint := [
  ⟨3568646,3852952⟩,
  ⟨3568606,3852916⟩,
  ⟨3568567,3852881⟩,
  ⟨3568527,3852845⟩,
  ⟨3568487,3852810⟩,
  ⟨3568448,3852774⟩,
  ⟨3568408,3852739⟩,
  ⟨3568369,3852703⟩,
  ⟨3568329,3852668⟩,
  ⟨3568290,3852632⟩,
  ⟨3568250,3852597⟩,
  ⟨3568211,3852561⟩,
  ⟨3568171,3852526⟩,
  ⟨3568131,3852490⟩,
  ⟨3568092,3852455⟩,
  ⟨3568052,3852419⟩,
  ⟨3568013,3852384⟩,
  ⟨3567973,3852348⟩,
  ⟨3567934,3852313⟩,
  ⟨3567894,3852278⟩,
  ⟨3567855,3852242⟩,
  ⟨3567815,3852207⟩,
  ⟨3567776,3852171⟩,
  ⟨3567736,3852136⟩,
  ⟨3567697,3852100⟩,
  ⟨3567657,3852065⟩,
  ⟨3567618,3852029⟩,
  ⟨3567578,3851994⟩,
  ⟨3567539,3851959⟩,
  ⟨3567499,3851923⟩,
  ⟨3567460,3851888⟩,
  ⟨3567420,3851852⟩
]

theorem screenA537900Block13792_13824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13792 screenA537900Boundary13824 screenA537900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13792 screenA537900Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13312_13376 : List CellEndpoint := screenA537900Rows13312_13344++screenA537900Rows13344_13376
theorem screenA537900Block13312_13376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary13376 screenA537900Rows13312_13376 :=
  screenA537900Block13312_13344.append screenA537900Block13344_13376

def screenA537900Rows13376_13440 : List CellEndpoint := screenA537900Rows13376_13408++screenA537900Rows13408_13440
theorem screenA537900Block13376_13440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13376 screenA537900Boundary13440 screenA537900Rows13376_13440 :=
  screenA537900Block13376_13408.append screenA537900Block13408_13440

def screenA537900Rows13312_13440 : List CellEndpoint := screenA537900Rows13312_13376++screenA537900Rows13376_13440
theorem screenA537900Block13312_13440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary13440 screenA537900Rows13312_13440 :=
  screenA537900Block13312_13376.append screenA537900Block13376_13440

def screenA537900Rows13440_13504 : List CellEndpoint := screenA537900Rows13440_13472++screenA537900Rows13472_13504
theorem screenA537900Block13440_13504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13440 screenA537900Boundary13504 screenA537900Rows13440_13504 :=
  screenA537900Block13440_13472.append screenA537900Block13472_13504

def screenA537900Rows13504_13568 : List CellEndpoint := screenA537900Rows13504_13536++screenA537900Rows13536_13568
theorem screenA537900Block13504_13568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13504 screenA537900Boundary13568 screenA537900Rows13504_13568 :=
  screenA537900Block13504_13536.append screenA537900Block13536_13568

def screenA537900Rows13440_13568 : List CellEndpoint := screenA537900Rows13440_13504++screenA537900Rows13504_13568
theorem screenA537900Block13440_13568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13440 screenA537900Boundary13568 screenA537900Rows13440_13568 :=
  screenA537900Block13440_13504.append screenA537900Block13504_13568

def screenA537900Rows13312_13568 : List CellEndpoint := screenA537900Rows13312_13440++screenA537900Rows13440_13568
theorem screenA537900Block13312_13568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary13568 screenA537900Rows13312_13568 :=
  screenA537900Block13312_13440.append screenA537900Block13440_13568

def screenA537900Rows13568_13632 : List CellEndpoint := screenA537900Rows13568_13600++screenA537900Rows13600_13632
theorem screenA537900Block13568_13632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13568 screenA537900Boundary13632 screenA537900Rows13568_13632 :=
  screenA537900Block13568_13600.append screenA537900Block13600_13632

def screenA537900Rows13632_13696 : List CellEndpoint := screenA537900Rows13632_13664++screenA537900Rows13664_13696
theorem screenA537900Block13632_13696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13632 screenA537900Boundary13696 screenA537900Rows13632_13696 :=
  screenA537900Block13632_13664.append screenA537900Block13664_13696

def screenA537900Rows13568_13696 : List CellEndpoint := screenA537900Rows13568_13632++screenA537900Rows13632_13696
theorem screenA537900Block13568_13696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13568 screenA537900Boundary13696 screenA537900Rows13568_13696 :=
  screenA537900Block13568_13632.append screenA537900Block13632_13696

def screenA537900Rows13696_13760 : List CellEndpoint := screenA537900Rows13696_13728++screenA537900Rows13728_13760
theorem screenA537900Block13696_13760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13696 screenA537900Boundary13760 screenA537900Rows13696_13760 :=
  screenA537900Block13696_13728.append screenA537900Block13728_13760

def screenA537900Rows13760_13824 : List CellEndpoint := screenA537900Rows13760_13792++screenA537900Rows13792_13824
theorem screenA537900Block13760_13824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13760 screenA537900Boundary13824 screenA537900Rows13760_13824 :=
  screenA537900Block13760_13792.append screenA537900Block13792_13824

def screenA537900Rows13696_13824 : List CellEndpoint := screenA537900Rows13696_13760++screenA537900Rows13760_13824
theorem screenA537900Block13696_13824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13696 screenA537900Boundary13824 screenA537900Rows13696_13824 :=
  screenA537900Block13696_13760.append screenA537900Block13760_13824

def screenA537900Rows13568_13824 : List CellEndpoint := screenA537900Rows13568_13696++screenA537900Rows13696_13824
theorem screenA537900Block13568_13824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13568 screenA537900Boundary13824 screenA537900Rows13568_13824 :=
  screenA537900Block13568_13696.append screenA537900Block13696_13824

def screenA537900Rows13312_13824 : List CellEndpoint := screenA537900Rows13312_13568++screenA537900Rows13568_13824
theorem screenA537900Block13312_13824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary13824 screenA537900Rows13312_13824 :=
  screenA537900Block13312_13568.append screenA537900Block13568_13824

end V8.RealModel.ScreenGrid
