import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows09728_09760 : List CellEndpoint := [
  ⟨3280899,3582275⟩,
  ⟨3280839,3582221⟩,
  ⟨3280780,3582167⟩,
  ⟨3280720,3582114⟩,
  ⟨3280661,3582060⟩,
  ⟨3280601,3582006⟩,
  ⟨3280542,3581953⟩,
  ⟨3280483,3581899⟩,
  ⟨3280423,3581845⟩,
  ⟨3280364,3581792⟩,
  ⟨3280304,3581738⟩,
  ⟨3280245,3581684⟩,
  ⟨3280186,3581631⟩,
  ⟨3280126,3581577⟩,
  ⟨3280067,3581523⟩,
  ⟨3280007,3581470⟩,
  ⟨3279948,3581416⟩,
  ⟨3279889,3581363⟩,
  ⟨3279829,3581309⟩,
  ⟨3279770,3581255⟩,
  ⟨3279711,3581202⟩,
  ⟨3279651,3581148⟩,
  ⟨3279592,3581095⟩,
  ⟨3279533,3581041⟩,
  ⟨3279473,3580987⟩,
  ⟨3279414,3580934⟩,
  ⟨3279355,3580880⟩,
  ⟨3279295,3580827⟩,
  ⟨3279236,3580773⟩,
  ⟨3279177,3580720⟩,
  ⟨3279117,3580666⟩,
  ⟨3279058,3580612⟩
]

theorem screenA101300Block09728_09760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09728 screenA101300Boundary09760 screenA101300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9728 screenA101300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09760_09792 : List CellEndpoint := [
  ⟨3278999,3580559⟩,
  ⟨3278940,3580505⟩,
  ⟨3278880,3580452⟩,
  ⟨3278821,3580398⟩,
  ⟨3278762,3580345⟩,
  ⟨3278703,3580291⟩,
  ⟨3278643,3580238⟩,
  ⟨3278584,3580184⟩,
  ⟨3278525,3580131⟩,
  ⟨3278466,3580077⟩,
  ⟨3278406,3580024⟩,
  ⟨3278347,3579970⟩,
  ⟨3278288,3579917⟩,
  ⟨3278229,3579863⟩,
  ⟨3278169,3579810⟩,
  ⟨3278110,3579756⟩,
  ⟨3278051,3579703⟩,
  ⟨3277992,3579649⟩,
  ⟨3277932,3579596⟩,
  ⟨3277873,3579542⟩,
  ⟨3277814,3579489⟩,
  ⟨3277755,3579436⟩,
  ⟨3277696,3579382⟩,
  ⟨3277637,3579329⟩,
  ⟨3277577,3579275⟩,
  ⟨3277518,3579222⟩,
  ⟨3277459,3579168⟩,
  ⟨3277400,3579115⟩,
  ⟨3277341,3579062⟩,
  ⟨3277282,3579008⟩,
  ⟨3277222,3578955⟩,
  ⟨3277163,3578901⟩
]

theorem screenA101300Block09760_09792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09760 screenA101300Boundary09792 screenA101300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9760 screenA101300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09792_09824 : List CellEndpoint := [
  ⟨3277104,3578848⟩,
  ⟨3277045,3578795⟩,
  ⟨3276986,3578741⟩,
  ⟨3276927,3578688⟩,
  ⟨3276868,3578635⟩,
  ⟨3276809,3578581⟩,
  ⟨3276749,3578528⟩,
  ⟨3276690,3578474⟩,
  ⟨3276631,3578421⟩,
  ⟨3276572,3578368⟩,
  ⟨3276513,3578314⟩,
  ⟨3276454,3578261⟩,
  ⟨3276395,3578208⟩,
  ⟨3276336,3578154⟩,
  ⟨3276277,3578101⟩,
  ⟨3276218,3578048⟩,
  ⟨3276159,3577994⟩,
  ⟨3276100,3577941⟩,
  ⟨3276040,3577888⟩,
  ⟨3275981,3577835⟩,
  ⟨3275922,3577781⟩,
  ⟨3275863,3577728⟩,
  ⟨3275804,3577675⟩,
  ⟨3275745,3577621⟩,
  ⟨3275686,3577568⟩,
  ⟨3275627,3577515⟩,
  ⟨3275568,3577462⟩,
  ⟨3275509,3577408⟩,
  ⟨3275450,3577355⟩,
  ⟨3275391,3577302⟩,
  ⟨3275332,3577249⟩,
  ⟨3275273,3577195⟩
]

theorem screenA101300Block09792_09824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09792 screenA101300Boundary09824 screenA101300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9792 screenA101300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09824_09856 : List CellEndpoint := [
  ⟨3275214,3577142⟩,
  ⟨3275155,3577089⟩,
  ⟨3275096,3577036⟩,
  ⟨3275037,3576982⟩,
  ⟨3274978,3576929⟩,
  ⟨3274919,3576876⟩,
  ⟨3274860,3576823⟩,
  ⟨3274801,3576770⟩,
  ⟨3274742,3576716⟩,
  ⟨3274683,3576663⟩,
  ⟨3274624,3576610⟩,
  ⟨3274565,3576557⟩,
  ⟨3274506,3576504⟩,
  ⟨3274448,3576450⟩,
  ⟨3274389,3576397⟩,
  ⟨3274330,3576344⟩,
  ⟨3274271,3576291⟩,
  ⟨3274212,3576238⟩,
  ⟨3274153,3576185⟩,
  ⟨3274094,3576131⟩,
  ⟨3274035,3576078⟩,
  ⟨3273976,3576025⟩,
  ⟨3273917,3575972⟩,
  ⟨3273858,3575919⟩,
  ⟨3273800,3575866⟩,
  ⟨3273741,3575813⟩,
  ⟨3273682,3575760⟩,
  ⟨3273623,3575706⟩,
  ⟨3273564,3575653⟩,
  ⟨3273505,3575600⟩,
  ⟨3273446,3575547⟩,
  ⟨3273388,3575494⟩
]

theorem screenA101300Block09824_09856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09824 screenA101300Boundary09856 screenA101300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9824 screenA101300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09856_09888 : List CellEndpoint := [
  ⟨3273329,3575441⟩,
  ⟨3273270,3575388⟩,
  ⟨3273211,3575335⟩,
  ⟨3273152,3575282⟩,
  ⟨3273093,3575229⟩,
  ⟨3273035,3575176⟩,
  ⟨3272976,3575123⟩,
  ⟨3272917,3575070⟩,
  ⟨3272858,3575016⟩,
  ⟨3272799,3574963⟩,
  ⟨3272741,3574910⟩,
  ⟨3272682,3574857⟩,
  ⟨3272623,3574804⟩,
  ⟨3272564,3574751⟩,
  ⟨3272505,3574698⟩,
  ⟨3272447,3574645⟩,
  ⟨3272388,3574592⟩,
  ⟨3272329,3574539⟩,
  ⟨3272270,3574486⟩,
  ⟨3272212,3574433⟩,
  ⟨3272153,3574380⟩,
  ⟨3272094,3574327⟩,
  ⟨3272035,3574274⟩,
  ⟨3271977,3574221⟩,
  ⟨3271918,3574168⟩,
  ⟨3271859,3574115⟩,
  ⟨3271800,3574062⟩,
  ⟨3271742,3574009⟩,
  ⟨3271683,3573956⟩,
  ⟨3271624,3573903⟩,
  ⟨3271566,3573851⟩,
  ⟨3271507,3573798⟩
]

theorem screenA101300Block09856_09888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09856 screenA101300Boundary09888 screenA101300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9856 screenA101300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09888_09920 : List CellEndpoint := [
  ⟨3271448,3573745⟩,
  ⟨3271389,3573692⟩,
  ⟨3271331,3573639⟩,
  ⟨3271272,3573586⟩,
  ⟨3271213,3573533⟩,
  ⟨3271155,3573480⟩,
  ⟨3271096,3573427⟩,
  ⟨3271037,3573374⟩,
  ⟨3270979,3573321⟩,
  ⟨3270920,3573268⟩,
  ⟨3270861,3573216⟩,
  ⟨3270803,3573163⟩,
  ⟨3270744,3573110⟩,
  ⟨3270686,3573057⟩,
  ⟨3270627,3573004⟩,
  ⟨3270568,3572951⟩,
  ⟨3270510,3572898⟩,
  ⟨3270451,3572845⟩,
  ⟨3270392,3572793⟩,
  ⟨3270334,3572740⟩,
  ⟨3270275,3572687⟩,
  ⟨3270217,3572634⟩,
  ⟨3270158,3572581⟩,
  ⟨3270099,3572528⟩,
  ⟨3270041,3572476⟩,
  ⟨3269982,3572423⟩,
  ⟨3269924,3572370⟩,
  ⟨3269865,3572317⟩,
  ⟨3269806,3572264⟩,
  ⟨3269748,3572212⟩,
  ⟨3269689,3572159⟩,
  ⟨3269631,3572106⟩
]

theorem screenA101300Block09888_09920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09888 screenA101300Boundary09920 screenA101300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9888 screenA101300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09920_09952 : List CellEndpoint := [
  ⟨3269572,3572053⟩,
  ⟨3269514,3572000⟩,
  ⟨3269455,3571948⟩,
  ⟨3269396,3571895⟩,
  ⟨3269338,3571842⟩,
  ⟨3269279,3571789⟩,
  ⟨3269221,3571736⟩,
  ⟨3269162,3571684⟩,
  ⟨3269104,3571631⟩,
  ⟨3269045,3571578⟩,
  ⟨3268987,3571525⟩,
  ⟨3268928,3571473⟩,
  ⟨3268870,3571420⟩,
  ⟨3268811,3571367⟩,
  ⟨3268753,3571315⟩,
  ⟨3268694,3571262⟩,
  ⟨3268636,3571209⟩,
  ⟨3268577,3571156⟩,
  ⟨3268519,3571104⟩,
  ⟨3268460,3571051⟩,
  ⟨3268402,3570998⟩,
  ⟨3268344,3570946⟩,
  ⟨3268285,3570893⟩,
  ⟨3268227,3570840⟩,
  ⟨3268168,3570788⟩,
  ⟨3268110,3570735⟩,
  ⟨3268051,3570682⟩,
  ⟨3267993,3570630⟩,
  ⟨3267934,3570577⟩,
  ⟨3267876,3570524⟩,
  ⟨3267818,3570472⟩,
  ⟨3267759,3570419⟩
]

theorem screenA101300Block09920_09952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09920 screenA101300Boundary09952 screenA101300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9920 screenA101300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09952_09984 : List CellEndpoint := [
  ⟨3267701,3570366⟩,
  ⟨3267642,3570314⟩,
  ⟨3267584,3570261⟩,
  ⟨3267526,3570208⟩,
  ⟨3267467,3570156⟩,
  ⟨3267409,3570103⟩,
  ⟨3267350,3570051⟩,
  ⟨3267292,3569998⟩,
  ⟨3267234,3569945⟩,
  ⟨3267175,3569893⟩,
  ⟨3267117,3569840⟩,
  ⟨3267059,3569788⟩,
  ⟨3267000,3569735⟩,
  ⟨3266942,3569682⟩,
  ⟨3266884,3569630⟩,
  ⟨3266825,3569577⟩,
  ⟨3266767,3569525⟩,
  ⟨3266709,3569472⟩,
  ⟨3266650,3569420⟩,
  ⟨3266592,3569367⟩,
  ⟨3266534,3569314⟩,
  ⟨3266475,3569262⟩,
  ⟨3266417,3569209⟩,
  ⟨3266359,3569157⟩,
  ⟨3266300,3569104⟩,
  ⟨3266242,3569052⟩,
  ⟨3266184,3568999⟩,
  ⟨3266126,3568947⟩,
  ⟨3266067,3568894⟩,
  ⟨3266009,3568842⟩,
  ⟨3265951,3568789⟩,
  ⟨3265892,3568737⟩
]

theorem screenA101300Block09952_09984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09952 screenA101300Boundary09984 screenA101300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9952 screenA101300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09984_10016 : List CellEndpoint := [
  ⟨3265834,3568684⟩,
  ⟨3265776,3568632⟩,
  ⟨3265718,3568579⟩,
  ⟨3265659,3568527⟩,
  ⟨3265601,3568474⟩,
  ⟨3265543,3568422⟩,
  ⟨3265485,3568369⟩,
  ⟨3265426,3568317⟩,
  ⟨3265368,3568264⟩,
  ⟨3265310,3568212⟩,
  ⟨3265252,3568160⟩,
  ⟨3265194,3568107⟩,
  ⟨3265135,3568055⟩,
  ⟨3265077,3568002⟩,
  ⟨3265019,3567950⟩,
  ⟨3264961,3567897⟩,
  ⟨3264903,3567845⟩,
  ⟨3264844,3567793⟩,
  ⟨3264786,3567740⟩,
  ⟨3264728,3567688⟩,
  ⟨3264670,3567635⟩,
  ⟨3264612,3567583⟩,
  ⟨3264553,3567531⟩,
  ⟨3264495,3567478⟩,
  ⟨3264437,3567426⟩,
  ⟨3264379,3567373⟩,
  ⟨3264321,3567321⟩,
  ⟨3264263,3567269⟩,
  ⟨3264204,3567216⟩,
  ⟨3264146,3567164⟩,
  ⟨3264088,3567112⟩,
  ⟨3264030,3567059⟩
]

theorem screenA101300Block09984_10016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09984 screenA101300Boundary10016 screenA101300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9984 screenA101300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10016_10048 : List CellEndpoint := [
  ⟨3263972,3567007⟩,
  ⟨3263914,3566954⟩,
  ⟨3263856,3566902⟩,
  ⟨3263798,3566850⟩,
  ⟨3263739,3566797⟩,
  ⟨3263681,3566745⟩,
  ⟨3263623,3566693⟩,
  ⟨3263565,3566641⟩,
  ⟨3263507,3566588⟩,
  ⟨3263449,3566536⟩,
  ⟨3263391,3566484⟩,
  ⟨3263333,3566431⟩,
  ⟨3263275,3566379⟩,
  ⟨3263217,3566327⟩,
  ⟨3263159,3566274⟩,
  ⟨3263101,3566222⟩,
  ⟨3263043,3566170⟩,
  ⟨3262985,3566118⟩,
  ⟨3262926,3566065⟩,
  ⟨3262868,3566013⟩,
  ⟨3262810,3565961⟩,
  ⟨3262752,3565909⟩,
  ⟨3262694,3565856⟩,
  ⟨3262636,3565804⟩,
  ⟨3262578,3565752⟩,
  ⟨3262520,3565700⟩,
  ⟨3262462,3565647⟩,
  ⟨3262404,3565595⟩,
  ⟨3262346,3565543⟩,
  ⟨3262288,3565491⟩,
  ⟨3262230,3565439⟩,
  ⟨3262172,3565386⟩
]

theorem screenA101300Block10016_10048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10016 screenA101300Boundary10048 screenA101300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10016 screenA101300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10048_10080 : List CellEndpoint := [
  ⟨3262114,3565334⟩,
  ⟨3262056,3565282⟩,
  ⟨3261998,3565230⟩,
  ⟨3261940,3565178⟩,
  ⟨3261883,3565125⟩,
  ⟨3261825,3565073⟩,
  ⟨3261767,3565021⟩,
  ⟨3261709,3564969⟩,
  ⟨3261651,3564917⟩,
  ⟨3261593,3564864⟩,
  ⟨3261535,3564812⟩,
  ⟨3261477,3564760⟩,
  ⟨3261419,3564708⟩,
  ⟨3261361,3564656⟩,
  ⟨3261303,3564604⟩,
  ⟨3261245,3564552⟩,
  ⟨3261187,3564499⟩,
  ⟨3261130,3564447⟩,
  ⟨3261072,3564395⟩,
  ⟨3261014,3564343⟩,
  ⟨3260956,3564291⟩,
  ⟨3260898,3564239⟩,
  ⟨3260840,3564187⟩,
  ⟨3260782,3564135⟩,
  ⟨3260724,3564083⟩,
  ⟨3260666,3564030⟩,
  ⟨3260609,3563978⟩,
  ⟨3260551,3563926⟩,
  ⟨3260493,3563874⟩,
  ⟨3260435,3563822⟩,
  ⟨3260377,3563770⟩,
  ⟨3260319,3563718⟩
]

theorem screenA101300Block10048_10080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10048 screenA101300Boundary10080 screenA101300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10048 screenA101300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10080_10112 : List CellEndpoint := [
  ⟨3260261,3563666⟩,
  ⟨3260204,3563614⟩,
  ⟨3260146,3563562⟩,
  ⟨3260088,3563510⟩,
  ⟨3260030,3563458⟩,
  ⟨3259972,3563406⟩,
  ⟨3259915,3563354⟩,
  ⟨3259857,3563302⟩,
  ⟨3259799,3563250⟩,
  ⟨3259741,3563198⟩,
  ⟨3259683,3563146⟩,
  ⟨3259626,3563094⟩,
  ⟨3259568,3563042⟩,
  ⟨3259510,3562990⟩,
  ⟨3259452,3562938⟩,
  ⟨3259394,3562886⟩,
  ⟨3259337,3562834⟩,
  ⟨3259279,3562782⟩,
  ⟨3259221,3562730⟩,
  ⟨3259163,3562678⟩,
  ⟨3259106,3562626⟩,
  ⟨3259048,3562574⟩,
  ⟨3258990,3562522⟩,
  ⟨3258932,3562470⟩,
  ⟨3258875,3562418⟩,
  ⟨3258817,3562366⟩,
  ⟨3258759,3562314⟩,
  ⟨3258701,3562262⟩,
  ⟨3258644,3562210⟩,
  ⟨3258586,3562158⟩,
  ⟨3258528,3562106⟩,
  ⟨3258470,3562054⟩
]

theorem screenA101300Block10080_10112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10080 screenA101300Boundary10112 screenA101300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10080 screenA101300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10112_10144 : List CellEndpoint := [
  ⟨3258413,3562002⟩,
  ⟨3258355,3561951⟩,
  ⟨3258297,3561899⟩,
  ⟨3258240,3561847⟩,
  ⟨3258182,3561795⟩,
  ⟨3258124,3561743⟩,
  ⟨3258067,3561691⟩,
  ⟨3258009,3561639⟩,
  ⟨3257951,3561587⟩,
  ⟨3257894,3561535⟩,
  ⟨3257836,3561484⟩,
  ⟨3257778,3561432⟩,
  ⟨3257721,3561380⟩,
  ⟨3257663,3561328⟩,
  ⟨3257605,3561276⟩,
  ⟨3257548,3561224⟩,
  ⟨3257490,3561172⟩,
  ⟨3257432,3561121⟩,
  ⟨3257375,3561069⟩,
  ⟨3257317,3561017⟩,
  ⟨3257260,3560965⟩,
  ⟨3257202,3560913⟩,
  ⟨3257144,3560861⟩,
  ⟨3257087,3560810⟩,
  ⟨3257029,3560758⟩,
  ⟨3256972,3560706⟩,
  ⟨3256914,3560654⟩,
  ⟨3256856,3560602⟩,
  ⟨3256799,3560551⟩,
  ⟨3256741,3560499⟩,
  ⟨3256684,3560447⟩,
  ⟨3256626,3560395⟩
]

theorem screenA101300Block10112_10144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10112 screenA101300Boundary10144 screenA101300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10112 screenA101300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10144_10176 : List CellEndpoint := [
  ⟨3256569,3560344⟩,
  ⟨3256511,3560292⟩,
  ⟨3256454,3560240⟩,
  ⟨3256396,3560188⟩,
  ⟨3256338,3560136⟩,
  ⟨3256281,3560085⟩,
  ⟨3256223,3560033⟩,
  ⟨3256166,3559981⟩,
  ⟨3256108,3559929⟩,
  ⟨3256051,3559878⟩,
  ⟨3255993,3559826⟩,
  ⟨3255936,3559774⟩,
  ⟨3255878,3559723⟩,
  ⟨3255821,3559671⟩,
  ⟨3255763,3559619⟩,
  ⟨3255706,3559567⟩,
  ⟨3255648,3559516⟩,
  ⟨3255591,3559464⟩,
  ⟨3255533,3559412⟩,
  ⟨3255476,3559361⟩,
  ⟨3255418,3559309⟩,
  ⟨3255361,3559257⟩,
  ⟨3255303,3559206⟩,
  ⟨3255246,3559154⟩,
  ⟨3255188,3559102⟩,
  ⟨3255131,3559051⟩,
  ⟨3255074,3558999⟩,
  ⟨3255016,3558947⟩,
  ⟨3254959,3558896⟩,
  ⟨3254901,3558844⟩,
  ⟨3254844,3558792⟩,
  ⟨3254786,3558741⟩
]

theorem screenA101300Block10144_10176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10144 screenA101300Boundary10176 screenA101300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10144 screenA101300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10176_10208 : List CellEndpoint := [
  ⟨3254729,3558689⟩,
  ⟨3254672,3558637⟩,
  ⟨3254614,3558586⟩,
  ⟨3254557,3558534⟩,
  ⟨3254499,3558483⟩,
  ⟨3254442,3558431⟩,
  ⟨3254385,3558379⟩,
  ⟨3254327,3558328⟩,
  ⟨3254270,3558276⟩,
  ⟨3254212,3558225⟩,
  ⟨3254155,3558173⟩,
  ⟨3254098,3558121⟩,
  ⟨3254040,3558070⟩,
  ⟨3253983,3558018⟩,
  ⟨3253926,3557967⟩,
  ⟨3253868,3557915⟩,
  ⟨3253811,3557864⟩,
  ⟨3253754,3557812⟩,
  ⟨3253696,3557761⟩,
  ⟨3253639,3557709⟩,
  ⟨3253582,3557657⟩,
  ⟨3253524,3557606⟩,
  ⟨3253467,3557554⟩,
  ⟨3253410,3557503⟩,
  ⟨3253352,3557451⟩,
  ⟨3253295,3557400⟩,
  ⟨3253238,3557348⟩,
  ⟨3253180,3557297⟩,
  ⟨3253123,3557245⟩,
  ⟨3253066,3557194⟩,
  ⟨3253008,3557142⟩,
  ⟨3252951,3557091⟩
]

theorem screenA101300Block10176_10208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10176 screenA101300Boundary10208 screenA101300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10176 screenA101300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10208_10240 : List CellEndpoint := [
  ⟨3252894,3557039⟩,
  ⟨3252837,3556988⟩,
  ⟨3252779,3556936⟩,
  ⟨3252722,3556885⟩,
  ⟨3252665,3556833⟩,
  ⟨3252607,3556782⟩,
  ⟨3252550,3556730⟩,
  ⟨3252493,3556679⟩,
  ⟨3252436,3556627⟩,
  ⟨3252378,3556576⟩,
  ⟨3252321,3556525⟩,
  ⟨3252264,3556473⟩,
  ⟨3252207,3556422⟩,
  ⟨3252149,3556370⟩,
  ⟨3252092,3556319⟩,
  ⟨3252035,3556267⟩,
  ⟨3251978,3556216⟩,
  ⟨3251921,3556165⟩,
  ⟨3251863,3556113⟩,
  ⟨3251806,3556062⟩,
  ⟨3251749,3556010⟩,
  ⟨3251692,3555959⟩,
  ⟨3251635,3555908⟩,
  ⟨3251577,3555856⟩,
  ⟨3251520,3555805⟩,
  ⟨3251463,3555753⟩,
  ⟨3251406,3555702⟩,
  ⟨3251349,3555651⟩,
  ⟨3251292,3555599⟩,
  ⟨3251234,3555548⟩,
  ⟨3251177,3555497⟩,
  ⟨3251120,3555445⟩
]

theorem screenA101300Block10208_10240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10208 screenA101300Boundary10240 screenA101300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10208 screenA101300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09728_09792 : List CellEndpoint := screenA101300Rows09728_09760++screenA101300Rows09760_09792
theorem screenA101300Block09728_09792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09728 screenA101300Boundary09792 screenA101300Rows09728_09792 :=
  screenA101300Block09728_09760.append screenA101300Block09760_09792

def screenA101300Rows09792_09856 : List CellEndpoint := screenA101300Rows09792_09824++screenA101300Rows09824_09856
theorem screenA101300Block09792_09856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09792 screenA101300Boundary09856 screenA101300Rows09792_09856 :=
  screenA101300Block09792_09824.append screenA101300Block09824_09856

def screenA101300Rows09728_09856 : List CellEndpoint := screenA101300Rows09728_09792++screenA101300Rows09792_09856
theorem screenA101300Block09728_09856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09728 screenA101300Boundary09856 screenA101300Rows09728_09856 :=
  screenA101300Block09728_09792.append screenA101300Block09792_09856

def screenA101300Rows09856_09920 : List CellEndpoint := screenA101300Rows09856_09888++screenA101300Rows09888_09920
theorem screenA101300Block09856_09920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09856 screenA101300Boundary09920 screenA101300Rows09856_09920 :=
  screenA101300Block09856_09888.append screenA101300Block09888_09920

def screenA101300Rows09920_09984 : List CellEndpoint := screenA101300Rows09920_09952++screenA101300Rows09952_09984
theorem screenA101300Block09920_09984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09920 screenA101300Boundary09984 screenA101300Rows09920_09984 :=
  screenA101300Block09920_09952.append screenA101300Block09952_09984

def screenA101300Rows09856_09984 : List CellEndpoint := screenA101300Rows09856_09920++screenA101300Rows09920_09984
theorem screenA101300Block09856_09984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09856 screenA101300Boundary09984 screenA101300Rows09856_09984 :=
  screenA101300Block09856_09920.append screenA101300Block09920_09984

def screenA101300Rows09728_09984 : List CellEndpoint := screenA101300Rows09728_09856++screenA101300Rows09856_09984
theorem screenA101300Block09728_09984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09728 screenA101300Boundary09984 screenA101300Rows09728_09984 :=
  screenA101300Block09728_09856.append screenA101300Block09856_09984

def screenA101300Rows09984_10048 : List CellEndpoint := screenA101300Rows09984_10016++screenA101300Rows10016_10048
theorem screenA101300Block09984_10048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09984 screenA101300Boundary10048 screenA101300Rows09984_10048 :=
  screenA101300Block09984_10016.append screenA101300Block10016_10048

def screenA101300Rows10048_10112 : List CellEndpoint := screenA101300Rows10048_10080++screenA101300Rows10080_10112
theorem screenA101300Block10048_10112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10048 screenA101300Boundary10112 screenA101300Rows10048_10112 :=
  screenA101300Block10048_10080.append screenA101300Block10080_10112

def screenA101300Rows09984_10112 : List CellEndpoint := screenA101300Rows09984_10048++screenA101300Rows10048_10112
theorem screenA101300Block09984_10112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09984 screenA101300Boundary10112 screenA101300Rows09984_10112 :=
  screenA101300Block09984_10048.append screenA101300Block10048_10112

def screenA101300Rows10112_10176 : List CellEndpoint := screenA101300Rows10112_10144++screenA101300Rows10144_10176
theorem screenA101300Block10112_10176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10112 screenA101300Boundary10176 screenA101300Rows10112_10176 :=
  screenA101300Block10112_10144.append screenA101300Block10144_10176

def screenA101300Rows10176_10240 : List CellEndpoint := screenA101300Rows10176_10208++screenA101300Rows10208_10240
theorem screenA101300Block10176_10240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10176 screenA101300Boundary10240 screenA101300Rows10176_10240 :=
  screenA101300Block10176_10208.append screenA101300Block10208_10240

def screenA101300Rows10112_10240 : List CellEndpoint := screenA101300Rows10112_10176++screenA101300Rows10176_10240
theorem screenA101300Block10112_10240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10112 screenA101300Boundary10240 screenA101300Rows10112_10240 :=
  screenA101300Block10112_10176.append screenA101300Block10176_10240

def screenA101300Rows09984_10240 : List CellEndpoint := screenA101300Rows09984_10112++screenA101300Rows10112_10240
theorem screenA101300Block09984_10240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09984 screenA101300Boundary10240 screenA101300Rows09984_10240 :=
  screenA101300Block09984_10112.append screenA101300Block10112_10240

def screenA101300Rows09728_10240 : List CellEndpoint := screenA101300Rows09728_09984++screenA101300Rows09984_10240
theorem screenA101300Block09728_10240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09728 screenA101300Boundary10240 screenA101300Rows09728_10240 :=
  screenA101300Block09728_09984.append screenA101300Block09984_10240

end V8.RealModel.ScreenGrid
