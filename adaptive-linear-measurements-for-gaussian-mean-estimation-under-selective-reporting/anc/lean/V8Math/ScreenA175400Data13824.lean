import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows13824_13856 : List CellEndpoint := [
  ⟨3241364,3550170⟩,
  ⟨3241321,3550132⟩,
  ⟨3241278,3550094⟩,
  ⟨3241235,3550056⟩,
  ⟨3241192,3550018⟩,
  ⟨3241149,3549979⟩,
  ⟨3241105,3549941⟩,
  ⟨3241062,3549903⟩,
  ⟨3241019,3549865⟩,
  ⟨3240976,3549827⟩,
  ⟨3240933,3549789⟩,
  ⟨3240890,3549751⟩,
  ⟨3240847,3549713⟩,
  ⟨3240804,3549675⟩,
  ⟨3240760,3549637⟩,
  ⟨3240717,3549599⟩,
  ⟨3240674,3549561⟩,
  ⟨3240631,3549523⟩,
  ⟨3240588,3549485⟩,
  ⟨3240545,3549447⟩,
  ⟨3240502,3549409⟩,
  ⟨3240459,3549371⟩,
  ⟨3240416,3549333⟩,
  ⟨3240373,3549295⟩,
  ⟨3240329,3549256⟩,
  ⟨3240286,3549218⟩,
  ⟨3240243,3549180⟩,
  ⟨3240200,3549142⟩,
  ⟨3240157,3549104⟩,
  ⟨3240114,3549066⟩,
  ⟨3240071,3549028⟩,
  ⟨3240028,3548990⟩
]

theorem screenA175400Block13824_13856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13824 screenA175400Boundary13856 screenA175400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13824 screenA175400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13856_13888 : List CellEndpoint := [
  ⟨3239985,3548952⟩,
  ⟨3239942,3548914⟩,
  ⟨3239899,3548876⟩,
  ⟨3239856,3548838⟩,
  ⟨3239813,3548800⟩,
  ⟨3239770,3548762⟩,
  ⟨3239726,3548724⟩,
  ⟨3239683,3548686⟩,
  ⟨3239640,3548648⟩,
  ⟨3239597,3548610⟩,
  ⟨3239554,3548572⟩,
  ⟨3239511,3548534⟩,
  ⟨3239468,3548496⟩,
  ⟨3239425,3548458⟩,
  ⟨3239382,3548420⟩,
  ⟨3239339,3548382⟩,
  ⟨3239296,3548344⟩,
  ⟨3239253,3548307⟩,
  ⟨3239210,3548269⟩,
  ⟨3239167,3548231⟩,
  ⟨3239124,3548193⟩,
  ⟨3239081,3548155⟩,
  ⟨3239038,3548117⟩,
  ⟨3238995,3548079⟩,
  ⟨3238952,3548041⟩,
  ⟨3238909,3548003⟩,
  ⟨3238866,3547965⟩,
  ⟨3238823,3547927⟩,
  ⟨3238780,3547889⟩,
  ⟨3238737,3547851⟩,
  ⟨3238694,3547813⟩,
  ⟨3238651,3547775⟩
]

theorem screenA175400Block13856_13888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13856 screenA175400Boundary13888 screenA175400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13856 screenA175400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13888_13920 : List CellEndpoint := [
  ⟨3238608,3547737⟩,
  ⟨3238565,3547699⟩,
  ⟨3238522,3547661⟩,
  ⟨3238479,3547623⟩,
  ⟨3238436,3547586⟩,
  ⟨3238393,3547548⟩,
  ⟨3238350,3547510⟩,
  ⟨3238307,3547472⟩,
  ⟨3238264,3547434⟩,
  ⟨3238221,3547396⟩,
  ⟨3238178,3547358⟩,
  ⟨3238135,3547320⟩,
  ⟨3238092,3547282⟩,
  ⟨3238049,3547244⟩,
  ⟨3238006,3547206⟩,
  ⟨3237963,3547169⟩,
  ⟨3237920,3547131⟩,
  ⟨3237877,3547093⟩,
  ⟨3237834,3547055⟩,
  ⟨3237791,3547017⟩,
  ⟨3237748,3546979⟩,
  ⟨3237706,3546941⟩,
  ⟨3237663,3546903⟩,
  ⟨3237620,3546865⟩,
  ⟨3237577,3546828⟩,
  ⟨3237534,3546790⟩,
  ⟨3237491,3546752⟩,
  ⟨3237448,3546714⟩,
  ⟨3237405,3546676⟩,
  ⟨3237362,3546638⟩,
  ⟨3237319,3546600⟩,
  ⟨3237276,3546562⟩
]

theorem screenA175400Block13888_13920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13888 screenA175400Boundary13920 screenA175400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13888 screenA175400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13920_13952 : List CellEndpoint := [
  ⟨3237233,3546525⟩,
  ⟨3237190,3546487⟩,
  ⟨3237147,3546449⟩,
  ⟨3237105,3546411⟩,
  ⟨3237062,3546373⟩,
  ⟨3237019,3546335⟩,
  ⟨3236976,3546298⟩,
  ⟨3236933,3546260⟩,
  ⟨3236890,3546222⟩,
  ⟨3236847,3546184⟩,
  ⟨3236804,3546146⟩,
  ⟨3236761,3546108⟩,
  ⟨3236718,3546071⟩,
  ⟨3236676,3546033⟩,
  ⟨3236633,3545995⟩,
  ⟨3236590,3545957⟩,
  ⟨3236547,3545919⟩,
  ⟨3236504,3545881⟩,
  ⟨3236461,3545844⟩,
  ⟨3236418,3545806⟩,
  ⟨3236375,3545768⟩,
  ⟨3236333,3545730⟩,
  ⟨3236290,3545692⟩,
  ⟨3236247,3545655⟩,
  ⟨3236204,3545617⟩,
  ⟨3236161,3545579⟩,
  ⟨3236118,3545541⟩,
  ⟨3236075,3545503⟩,
  ⟨3236033,3545466⟩,
  ⟨3235990,3545428⟩,
  ⟨3235947,3545390⟩,
  ⟨3235904,3545352⟩
]

theorem screenA175400Block13920_13952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13920 screenA175400Boundary13952 screenA175400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13920 screenA175400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13952_13984 : List CellEndpoint := [
  ⟨3235861,3545314⟩,
  ⟨3235818,3545277⟩,
  ⟨3235776,3545239⟩,
  ⟨3235733,3545201⟩,
  ⟨3235690,3545163⟩,
  ⟨3235647,3545126⟩,
  ⟨3235604,3545088⟩,
  ⟨3235561,3545050⟩,
  ⟨3235519,3545012⟩,
  ⟨3235476,3544974⟩,
  ⟨3235433,3544937⟩,
  ⟨3235390,3544899⟩,
  ⟨3235347,3544861⟩,
  ⟨3235304,3544823⟩,
  ⟨3235262,3544786⟩,
  ⟨3235219,3544748⟩,
  ⟨3235176,3544710⟩,
  ⟨3235133,3544672⟩,
  ⟨3235090,3544635⟩,
  ⟨3235048,3544597⟩,
  ⟨3235005,3544559⟩,
  ⟨3234962,3544522⟩,
  ⟨3234919,3544484⟩,
  ⟨3234876,3544446⟩,
  ⟨3234834,3544408⟩,
  ⟨3234791,3544371⟩,
  ⟨3234748,3544333⟩,
  ⟨3234705,3544295⟩,
  ⟨3234662,3544257⟩,
  ⟨3234620,3544220⟩,
  ⟨3234577,3544182⟩,
  ⟨3234534,3544144⟩
]

theorem screenA175400Block13952_13984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13952 screenA175400Boundary13984 screenA175400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13952 screenA175400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13984_14016 : List CellEndpoint := [
  ⟨3234491,3544107⟩,
  ⟨3234449,3544069⟩,
  ⟨3234406,3544031⟩,
  ⟨3234363,3543994⟩,
  ⟨3234320,3543956⟩,
  ⟨3234277,3543918⟩,
  ⟨3234235,3543880⟩,
  ⟨3234192,3543843⟩,
  ⟨3234149,3543805⟩,
  ⟨3234106,3543767⟩,
  ⟨3234064,3543730⟩,
  ⟨3234021,3543692⟩,
  ⟨3233978,3543654⟩,
  ⟨3233935,3543617⟩,
  ⟨3233893,3543579⟩,
  ⟨3233850,3543541⟩,
  ⟨3233807,3543504⟩,
  ⟨3233764,3543466⟩,
  ⟨3233722,3543428⟩,
  ⟨3233679,3543391⟩,
  ⟨3233636,3543353⟩,
  ⟨3233594,3543315⟩,
  ⟨3233551,3543278⟩,
  ⟨3233508,3543240⟩,
  ⟨3233465,3543202⟩,
  ⟨3233423,3543165⟩,
  ⟨3233380,3543127⟩,
  ⟨3233337,3543089⟩,
  ⟨3233294,3543052⟩,
  ⟨3233252,3543014⟩,
  ⟨3233209,3542976⟩,
  ⟨3233166,3542939⟩
]

theorem screenA175400Block13984_14016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13984 screenA175400Boundary14016 screenA175400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13984 screenA175400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14016_14048 : List CellEndpoint := [
  ⟨3233124,3542901⟩,
  ⟨3233081,3542864⟩,
  ⟨3233038,3542826⟩,
  ⟨3232996,3542788⟩,
  ⟨3232953,3542751⟩,
  ⟨3232910,3542713⟩,
  ⟨3232867,3542675⟩,
  ⟨3232825,3542638⟩,
  ⟨3232782,3542600⟩,
  ⟨3232739,3542563⟩,
  ⟨3232697,3542525⟩,
  ⟨3232654,3542487⟩,
  ⟨3232611,3542450⟩,
  ⟨3232569,3542412⟩,
  ⟨3232526,3542375⟩,
  ⟨3232483,3542337⟩,
  ⟨3232441,3542299⟩,
  ⟨3232398,3542262⟩,
  ⟨3232355,3542224⟩,
  ⟨3232313,3542187⟩,
  ⟨3232270,3542149⟩,
  ⟨3232227,3542111⟩,
  ⟨3232185,3542074⟩,
  ⟨3232142,3542036⟩,
  ⟨3232099,3541999⟩,
  ⟨3232057,3541961⟩,
  ⟨3232014,3541924⟩,
  ⟨3231972,3541886⟩,
  ⟨3231929,3541848⟩,
  ⟨3231886,3541811⟩,
  ⟨3231844,3541773⟩,
  ⟨3231801,3541736⟩
]

theorem screenA175400Block14016_14048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14016 screenA175400Boundary14048 screenA175400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14016 screenA175400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14048_14080 : List CellEndpoint := [
  ⟨3231758,3541698⟩,
  ⟨3231716,3541661⟩,
  ⟨3231673,3541623⟩,
  ⟨3231630,3541586⟩,
  ⟨3231588,3541548⟩,
  ⟨3231545,3541510⟩,
  ⟨3231503,3541473⟩,
  ⟨3231460,3541435⟩,
  ⟨3231417,3541398⟩,
  ⟨3231375,3541360⟩,
  ⟨3231332,3541323⟩,
  ⟨3231290,3541285⟩,
  ⟨3231247,3541248⟩,
  ⟨3231204,3541210⟩,
  ⟨3231162,3541173⟩,
  ⟨3231119,3541135⟩,
  ⟨3231077,3541098⟩,
  ⟨3231034,3541060⟩,
  ⟨3230991,3541023⟩,
  ⟨3230949,3540985⟩,
  ⟨3230906,3540948⟩,
  ⟨3230864,3540910⟩,
  ⟨3230821,3540872⟩,
  ⟨3230779,3540835⟩,
  ⟨3230736,3540797⟩,
  ⟨3230693,3540760⟩,
  ⟨3230651,3540722⟩,
  ⟨3230608,3540685⟩,
  ⟨3230566,3540647⟩,
  ⟨3230523,3540610⟩,
  ⟨3230481,3540573⟩,
  ⟨3230438,3540535⟩
]

theorem screenA175400Block14048_14080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14048 screenA175400Boundary14080 screenA175400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14048 screenA175400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14080_14112 : List CellEndpoint := [
  ⟨3230395,3540498⟩,
  ⟨3230353,3540460⟩,
  ⟨3230310,3540423⟩,
  ⟨3230268,3540385⟩,
  ⟨3230225,3540348⟩,
  ⟨3230183,3540310⟩,
  ⟨3230140,3540273⟩,
  ⟨3230098,3540235⟩,
  ⟨3230055,3540198⟩,
  ⟨3230013,3540160⟩,
  ⟨3229970,3540123⟩,
  ⟨3229927,3540085⟩,
  ⟨3229885,3540048⟩,
  ⟨3229842,3540010⟩,
  ⟨3229800,3539973⟩,
  ⟨3229757,3539936⟩,
  ⟨3229715,3539898⟩,
  ⟨3229672,3539861⟩,
  ⟨3229630,3539823⟩,
  ⟨3229587,3539786⟩,
  ⟨3229545,3539748⟩,
  ⟨3229502,3539711⟩,
  ⟨3229460,3539673⟩,
  ⟨3229417,3539636⟩,
  ⟨3229375,3539599⟩,
  ⟨3229332,3539561⟩,
  ⟨3229290,3539524⟩,
  ⟨3229247,3539486⟩,
  ⟨3229205,3539449⟩,
  ⟨3229162,3539412⟩,
  ⟨3229120,3539374⟩,
  ⟨3229077,3539337⟩
]

theorem screenA175400Block14080_14112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14080 screenA175400Boundary14112 screenA175400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14080 screenA175400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14112_14144 : List CellEndpoint := [
  ⟨3229035,3539299⟩,
  ⟨3228992,3539262⟩,
  ⟨3228950,3539224⟩,
  ⟨3228907,3539187⟩,
  ⟨3228865,3539150⟩,
  ⟨3228822,3539112⟩,
  ⟨3228780,3539075⟩,
  ⟨3228737,3539037⟩,
  ⟨3228695,3539000⟩,
  ⟨3228653,3538963⟩,
  ⟨3228610,3538925⟩,
  ⟨3228568,3538888⟩,
  ⟨3228525,3538851⟩,
  ⟨3228483,3538813⟩,
  ⟨3228440,3538776⟩,
  ⟨3228398,3538738⟩,
  ⟨3228355,3538701⟩,
  ⟨3228313,3538664⟩,
  ⟨3228270,3538626⟩,
  ⟨3228228,3538589⟩,
  ⟨3228186,3538552⟩,
  ⟨3228143,3538514⟩,
  ⟨3228101,3538477⟩,
  ⟨3228058,3538439⟩,
  ⟨3228016,3538402⟩,
  ⟨3227973,3538365⟩,
  ⟨3227931,3538327⟩,
  ⟨3227889,3538290⟩,
  ⟨3227846,3538253⟩,
  ⟨3227804,3538215⟩,
  ⟨3227761,3538178⟩,
  ⟨3227719,3538141⟩
]

theorem screenA175400Block14112_14144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14112 screenA175400Boundary14144 screenA175400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14112 screenA175400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14144_14176 : List CellEndpoint := [
  ⟨3227676,3538103⟩,
  ⟨3227634,3538066⟩,
  ⟨3227592,3538029⟩,
  ⟨3227549,3537991⟩,
  ⟨3227507,3537954⟩,
  ⟨3227464,3537917⟩,
  ⟨3227422,3537879⟩,
  ⟨3227380,3537842⟩,
  ⟨3227337,3537805⟩,
  ⟨3227295,3537767⟩,
  ⟨3227252,3537730⟩,
  ⟨3227210,3537693⟩,
  ⟨3227168,3537655⟩,
  ⟨3227125,3537618⟩,
  ⟨3227083,3537581⟩,
  ⟨3227040,3537544⟩,
  ⟨3226998,3537506⟩,
  ⟨3226956,3537469⟩,
  ⟨3226913,3537432⟩,
  ⟨3226871,3537394⟩,
  ⟨3226829,3537357⟩,
  ⟨3226786,3537320⟩,
  ⟨3226744,3537283⟩,
  ⟨3226702,3537245⟩,
  ⟨3226659,3537208⟩,
  ⟨3226617,3537171⟩,
  ⟨3226574,3537133⟩,
  ⟨3226532,3537096⟩,
  ⟨3226490,3537059⟩,
  ⟨3226447,3537022⟩,
  ⟨3226405,3536984⟩,
  ⟨3226363,3536947⟩
]

theorem screenA175400Block14144_14176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14144 screenA175400Boundary14176 screenA175400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14144 screenA175400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14176_14208 : List CellEndpoint := [
  ⟨3226320,3536910⟩,
  ⟨3226278,3536873⟩,
  ⟨3226236,3536835⟩,
  ⟨3226193,3536798⟩,
  ⟨3226151,3536761⟩,
  ⟨3226109,3536724⟩,
  ⟨3226066,3536686⟩,
  ⟨3226024,3536649⟩,
  ⟨3225982,3536612⟩,
  ⟨3225939,3536575⟩,
  ⟨3225897,3536537⟩,
  ⟨3225855,3536500⟩,
  ⟨3225812,3536463⟩,
  ⟨3225770,3536426⟩,
  ⟨3225728,3536388⟩,
  ⟨3225685,3536351⟩,
  ⟨3225643,3536314⟩,
  ⟨3225601,3536277⟩,
  ⟨3225559,3536239⟩,
  ⟨3225516,3536202⟩,
  ⟨3225474,3536165⟩,
  ⟨3225432,3536128⟩,
  ⟨3225389,3536091⟩,
  ⟨3225347,3536053⟩,
  ⟨3225305,3536016⟩,
  ⟨3225262,3535979⟩,
  ⟨3225220,3535942⟩,
  ⟨3225178,3535905⟩,
  ⟨3225136,3535867⟩,
  ⟨3225093,3535830⟩,
  ⟨3225051,3535793⟩,
  ⟨3225009,3535756⟩
]

theorem screenA175400Block14176_14208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14176 screenA175400Boundary14208 screenA175400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14176 screenA175400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14208_14240 : List CellEndpoint := [
  ⟨3224966,3535719⟩,
  ⟨3224924,3535681⟩,
  ⟨3224882,3535644⟩,
  ⟨3224840,3535607⟩,
  ⟨3224797,3535570⟩,
  ⟨3224755,3535533⟩,
  ⟨3224713,3535495⟩,
  ⟨3224671,3535458⟩,
  ⟨3224628,3535421⟩,
  ⟨3224586,3535384⟩,
  ⟨3224544,3535347⟩,
  ⟨3224502,3535310⟩,
  ⟨3224459,3535272⟩,
  ⟨3224417,3535235⟩,
  ⟨3224375,3535198⟩,
  ⟨3224333,3535161⟩,
  ⟨3224290,3535124⟩,
  ⟨3224248,3535087⟩,
  ⟨3224206,3535050⟩,
  ⟨3224164,3535012⟩,
  ⟨3224121,3534975⟩,
  ⟨3224079,3534938⟩,
  ⟨3224037,3534901⟩,
  ⟨3223995,3534864⟩,
  ⟨3223953,3534827⟩,
  ⟨3223910,3534790⟩,
  ⟨3223868,3534752⟩,
  ⟨3223826,3534715⟩,
  ⟨3223784,3534678⟩,
  ⟨3223742,3534641⟩,
  ⟨3223699,3534604⟩,
  ⟨3223657,3534567⟩
]

theorem screenA175400Block14208_14240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14208 screenA175400Boundary14240 screenA175400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14208 screenA175400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14240_14272 : List CellEndpoint := [
  ⟨3223615,3534530⟩,
  ⟨3223573,3534493⟩,
  ⟨3223531,3534455⟩,
  ⟨3223488,3534418⟩,
  ⟨3223446,3534381⟩,
  ⟨3223404,3534344⟩,
  ⟨3223362,3534307⟩,
  ⟨3223320,3534270⟩,
  ⟨3223277,3534233⟩,
  ⟨3223235,3534196⟩,
  ⟨3223193,3534159⟩,
  ⟨3223151,3534122⟩,
  ⟨3223109,3534084⟩,
  ⟨3223066,3534047⟩,
  ⟨3223024,3534010⟩,
  ⟨3222982,3533973⟩,
  ⟨3222940,3533936⟩,
  ⟨3222898,3533899⟩,
  ⟨3222856,3533862⟩,
  ⟨3222813,3533825⟩,
  ⟨3222771,3533788⟩,
  ⟨3222729,3533751⟩,
  ⟨3222687,3533714⟩,
  ⟨3222645,3533677⟩,
  ⟨3222603,3533640⟩,
  ⟨3222560,3533602⟩,
  ⟨3222518,3533565⟩,
  ⟨3222476,3533528⟩,
  ⟨3222434,3533491⟩,
  ⟨3222392,3533454⟩,
  ⟨3222350,3533417⟩,
  ⟨3222308,3533380⟩
]

theorem screenA175400Block14240_14272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14240 screenA175400Boundary14272 screenA175400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14240 screenA175400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14272_14304 : List CellEndpoint := [
  ⟨3222265,3533343⟩,
  ⟨3222223,3533306⟩,
  ⟨3222181,3533269⟩,
  ⟨3222139,3533232⟩,
  ⟨3222097,3533195⟩,
  ⟨3222055,3533158⟩,
  ⟨3222013,3533121⟩,
  ⟨3221971,3533084⟩,
  ⟨3221929,3533047⟩,
  ⟨3221886,3533010⟩,
  ⟨3221844,3532973⟩,
  ⟨3221802,3532936⟩,
  ⟨3221760,3532899⟩,
  ⟨3221718,3532862⟩,
  ⟨3221676,3532825⟩,
  ⟨3221634,3532788⟩,
  ⟨3221592,3532751⟩,
  ⟨3221550,3532714⟩,
  ⟨3221507,3532677⟩,
  ⟨3221465,3532640⟩,
  ⟨3221423,3532603⟩,
  ⟨3221381,3532566⟩,
  ⟨3221339,3532529⟩,
  ⟨3221297,3532492⟩,
  ⟨3221255,3532455⟩,
  ⟨3221213,3532418⟩,
  ⟨3221171,3532381⟩,
  ⟨3221129,3532344⟩,
  ⟨3221087,3532307⟩,
  ⟨3221045,3532270⟩,
  ⟨3221003,3532233⟩,
  ⟨3220960,3532196⟩
]

theorem screenA175400Block14272_14304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14272 screenA175400Boundary14304 screenA175400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14272 screenA175400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14304_14336 : List CellEndpoint := [
  ⟨3220918,3532159⟩,
  ⟨3220876,3532122⟩,
  ⟨3220834,3532085⟩,
  ⟨3220792,3532048⟩,
  ⟨3220750,3532011⟩,
  ⟨3220708,3531974⟩,
  ⟨3220666,3531937⟩,
  ⟨3220624,3531900⟩,
  ⟨3220582,3531863⟩,
  ⟨3220540,3531826⟩,
  ⟨3220498,3531789⟩,
  ⟨3220456,3531752⟩,
  ⟨3220414,3531715⟩,
  ⟨3220372,3531678⟩,
  ⟨3220330,3531641⟩,
  ⟨3220288,3531604⟩,
  ⟨3220246,3531568⟩,
  ⟨3220204,3531531⟩,
  ⟨3220162,3531494⟩,
  ⟨3220120,3531457⟩,
  ⟨3220078,3531420⟩,
  ⟨3220036,3531383⟩,
  ⟨3219994,3531346⟩,
  ⟨3219952,3531309⟩,
  ⟨3219910,3531272⟩,
  ⟨3219868,3531235⟩,
  ⟨3219826,3531198⟩,
  ⟨3219784,3531161⟩,
  ⟨3219742,3531124⟩,
  ⟨3219700,3531088⟩,
  ⟨3219658,3531051⟩,
  ⟨3219616,3531014⟩
]

theorem screenA175400Block14304_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14304 screenA175400Boundary14336 screenA175400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14304 screenA175400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13824_13888 : List CellEndpoint := screenA175400Rows13824_13856++screenA175400Rows13856_13888
theorem screenA175400Block13824_13888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13824 screenA175400Boundary13888 screenA175400Rows13824_13888 :=
  screenA175400Block13824_13856.append screenA175400Block13856_13888

def screenA175400Rows13888_13952 : List CellEndpoint := screenA175400Rows13888_13920++screenA175400Rows13920_13952
theorem screenA175400Block13888_13952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13888 screenA175400Boundary13952 screenA175400Rows13888_13952 :=
  screenA175400Block13888_13920.append screenA175400Block13920_13952

def screenA175400Rows13824_13952 : List CellEndpoint := screenA175400Rows13824_13888++screenA175400Rows13888_13952
theorem screenA175400Block13824_13952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13824 screenA175400Boundary13952 screenA175400Rows13824_13952 :=
  screenA175400Block13824_13888.append screenA175400Block13888_13952

def screenA175400Rows13952_14016 : List CellEndpoint := screenA175400Rows13952_13984++screenA175400Rows13984_14016
theorem screenA175400Block13952_14016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13952 screenA175400Boundary14016 screenA175400Rows13952_14016 :=
  screenA175400Block13952_13984.append screenA175400Block13984_14016

def screenA175400Rows14016_14080 : List CellEndpoint := screenA175400Rows14016_14048++screenA175400Rows14048_14080
theorem screenA175400Block14016_14080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14016 screenA175400Boundary14080 screenA175400Rows14016_14080 :=
  screenA175400Block14016_14048.append screenA175400Block14048_14080

def screenA175400Rows13952_14080 : List CellEndpoint := screenA175400Rows13952_14016++screenA175400Rows14016_14080
theorem screenA175400Block13952_14080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13952 screenA175400Boundary14080 screenA175400Rows13952_14080 :=
  screenA175400Block13952_14016.append screenA175400Block14016_14080

def screenA175400Rows13824_14080 : List CellEndpoint := screenA175400Rows13824_13952++screenA175400Rows13952_14080
theorem screenA175400Block13824_14080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13824 screenA175400Boundary14080 screenA175400Rows13824_14080 :=
  screenA175400Block13824_13952.append screenA175400Block13952_14080

def screenA175400Rows14080_14144 : List CellEndpoint := screenA175400Rows14080_14112++screenA175400Rows14112_14144
theorem screenA175400Block14080_14144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14080 screenA175400Boundary14144 screenA175400Rows14080_14144 :=
  screenA175400Block14080_14112.append screenA175400Block14112_14144

def screenA175400Rows14144_14208 : List CellEndpoint := screenA175400Rows14144_14176++screenA175400Rows14176_14208
theorem screenA175400Block14144_14208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14144 screenA175400Boundary14208 screenA175400Rows14144_14208 :=
  screenA175400Block14144_14176.append screenA175400Block14176_14208

def screenA175400Rows14080_14208 : List CellEndpoint := screenA175400Rows14080_14144++screenA175400Rows14144_14208
theorem screenA175400Block14080_14208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14080 screenA175400Boundary14208 screenA175400Rows14080_14208 :=
  screenA175400Block14080_14144.append screenA175400Block14144_14208

def screenA175400Rows14208_14272 : List CellEndpoint := screenA175400Rows14208_14240++screenA175400Rows14240_14272
theorem screenA175400Block14208_14272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14208 screenA175400Boundary14272 screenA175400Rows14208_14272 :=
  screenA175400Block14208_14240.append screenA175400Block14240_14272

def screenA175400Rows14272_14336 : List CellEndpoint := screenA175400Rows14272_14304++screenA175400Rows14304_14336
theorem screenA175400Block14272_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14272 screenA175400Boundary14336 screenA175400Rows14272_14336 :=
  screenA175400Block14272_14304.append screenA175400Block14304_14336

def screenA175400Rows14208_14336 : List CellEndpoint := screenA175400Rows14208_14272++screenA175400Rows14272_14336
theorem screenA175400Block14208_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14208 screenA175400Boundary14336 screenA175400Rows14208_14336 :=
  screenA175400Block14208_14272.append screenA175400Block14272_14336

def screenA175400Rows14080_14336 : List CellEndpoint := screenA175400Rows14080_14208++screenA175400Rows14208_14336
theorem screenA175400Block14080_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14080 screenA175400Boundary14336 screenA175400Rows14080_14336 :=
  screenA175400Block14080_14208.append screenA175400Block14208_14336

def screenA175400Rows13824_14336 : List CellEndpoint := screenA175400Rows13824_14080++screenA175400Rows14080_14336
theorem screenA175400Block13824_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13824 screenA175400Boundary14336 screenA175400Rows13824_14336 :=
  screenA175400Block13824_14080.append screenA175400Block14080_14336

end V8.RealModel.ScreenGrid
