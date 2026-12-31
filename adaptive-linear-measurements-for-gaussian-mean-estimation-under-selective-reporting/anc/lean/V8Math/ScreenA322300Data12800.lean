import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows12800_12832 : List CellEndpoint := [
  ⟨3465096,3754853⟩,
  ⟨3465053,3754813⟩,
  ⟨3465009,3754774⟩,
  ⟨3464966,3754735⟩,
  ⟨3464922,3754696⟩,
  ⟨3464879,3754657⟩,
  ⟨3464835,3754618⟩,
  ⟨3464792,3754579⟩,
  ⟨3464748,3754540⟩,
  ⟨3464705,3754500⟩,
  ⟨3464662,3754461⟩,
  ⟨3464618,3754422⟩,
  ⟨3464575,3754383⟩,
  ⟨3464531,3754344⟩,
  ⟨3464488,3754305⟩,
  ⟨3464444,3754266⟩,
  ⟨3464401,3754227⟩,
  ⟨3464358,3754188⟩,
  ⟨3464314,3754149⟩,
  ⟨3464271,3754109⟩,
  ⟨3464227,3754070⟩,
  ⟨3464184,3754031⟩,
  ⟨3464141,3753992⟩,
  ⟨3464097,3753953⟩,
  ⟨3464054,3753914⟩,
  ⟨3464010,3753875⟩,
  ⟨3463967,3753836⟩,
  ⟨3463924,3753797⟩,
  ⟨3463880,3753758⟩,
  ⟨3463837,3753719⟩,
  ⟨3463794,3753680⟩,
  ⟨3463750,3753641⟩
]

theorem screenA322300Block12800_12832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12800 screenA322300Boundary12832 screenA322300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12800 screenA322300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12832_12864 : List CellEndpoint := [
  ⟨3463707,3753602⟩,
  ⟨3463663,3753563⟩,
  ⟨3463620,3753523⟩,
  ⟨3463577,3753484⟩,
  ⟨3463533,3753445⟩,
  ⟨3463490,3753406⟩,
  ⟨3463447,3753367⟩,
  ⟨3463403,3753328⟩,
  ⟨3463360,3753289⟩,
  ⟨3463317,3753250⟩,
  ⟨3463273,3753211⟩,
  ⟨3463230,3753172⟩,
  ⟨3463187,3753133⟩,
  ⟨3463143,3753094⟩,
  ⟨3463100,3753055⟩,
  ⟨3463057,3753016⟩,
  ⟨3463013,3752977⟩,
  ⟨3462970,3752938⟩,
  ⟨3462927,3752899⟩,
  ⟨3462883,3752860⟩,
  ⟨3462840,3752821⟩,
  ⟨3462797,3752782⟩,
  ⟨3462753,3752743⟩,
  ⟨3462710,3752704⟩,
  ⟨3462667,3752665⟩,
  ⟨3462624,3752626⟩,
  ⟨3462580,3752587⟩,
  ⟨3462537,3752548⟩,
  ⟨3462494,3752509⟩,
  ⟨3462450,3752470⟩,
  ⟨3462407,3752431⟩,
  ⟨3462364,3752392⟩
]

theorem screenA322300Block12832_12864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12832 screenA322300Boundary12864 screenA322300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12832 screenA322300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12864_12896 : List CellEndpoint := [
  ⟨3462321,3752353⟩,
  ⟨3462277,3752314⟩,
  ⟨3462234,3752275⟩,
  ⟨3462191,3752236⟩,
  ⟨3462147,3752197⟩,
  ⟨3462104,3752159⟩,
  ⟨3462061,3752120⟩,
  ⟨3462018,3752081⟩,
  ⟨3461974,3752042⟩,
  ⟨3461931,3752003⟩,
  ⟨3461888,3751964⟩,
  ⟨3461845,3751925⟩,
  ⟨3461801,3751886⟩,
  ⟨3461758,3751847⟩,
  ⟨3461715,3751808⟩,
  ⟨3461672,3751769⟩,
  ⟨3461628,3751730⟩,
  ⟨3461585,3751691⟩,
  ⟨3461542,3751652⟩,
  ⟨3461499,3751613⟩,
  ⟨3461455,3751575⟩,
  ⟨3461412,3751536⟩,
  ⟨3461369,3751497⟩,
  ⟨3461326,3751458⟩,
  ⟨3461283,3751419⟩,
  ⟨3461239,3751380⟩,
  ⟨3461196,3751341⟩,
  ⟨3461153,3751302⟩,
  ⟨3461110,3751263⟩,
  ⟨3461066,3751224⟩,
  ⟨3461023,3751186⟩,
  ⟨3460980,3751147⟩
]

theorem screenA322300Block12864_12896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12864 screenA322300Boundary12896 screenA322300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12864 screenA322300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12896_12928 : List CellEndpoint := [
  ⟨3460937,3751108⟩,
  ⟨3460894,3751069⟩,
  ⟨3460850,3751030⟩,
  ⟨3460807,3750991⟩,
  ⟨3460764,3750952⟩,
  ⟨3460721,3750913⟩,
  ⟨3460678,3750875⟩,
  ⟨3460634,3750836⟩,
  ⟨3460591,3750797⟩,
  ⟨3460548,3750758⟩,
  ⟨3460505,3750719⟩,
  ⟨3460462,3750680⟩,
  ⟨3460418,3750641⟩,
  ⟨3460375,3750603⟩,
  ⟨3460332,3750564⟩,
  ⟨3460289,3750525⟩,
  ⟨3460246,3750486⟩,
  ⟨3460203,3750447⟩,
  ⟨3460159,3750408⟩,
  ⟨3460116,3750370⟩,
  ⟨3460073,3750331⟩,
  ⟨3460030,3750292⟩,
  ⟨3459987,3750253⟩,
  ⟨3459944,3750214⟩,
  ⟨3459901,3750175⟩,
  ⟨3459857,3750137⟩,
  ⟨3459814,3750098⟩,
  ⟨3459771,3750059⟩,
  ⟨3459728,3750020⟩,
  ⟨3459685,3749981⟩,
  ⟨3459642,3749943⟩,
  ⟨3459599,3749904⟩
]

theorem screenA322300Block12896_12928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12896 screenA322300Boundary12928 screenA322300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12896 screenA322300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12928_12960 : List CellEndpoint := [
  ⟨3459555,3749865⟩,
  ⟨3459512,3749826⟩,
  ⟨3459469,3749787⟩,
  ⟨3459426,3749749⟩,
  ⟨3459383,3749710⟩,
  ⟨3459340,3749671⟩,
  ⟨3459297,3749632⟩,
  ⟨3459254,3749594⟩,
  ⟨3459211,3749555⟩,
  ⟨3459167,3749516⟩,
  ⟨3459124,3749477⟩,
  ⟨3459081,3749438⟩,
  ⟨3459038,3749400⟩,
  ⟨3458995,3749361⟩,
  ⟨3458952,3749322⟩,
  ⟨3458909,3749283⟩,
  ⟨3458866,3749245⟩,
  ⟨3458823,3749206⟩,
  ⟨3458780,3749167⟩,
  ⟨3458737,3749128⟩,
  ⟨3458694,3749090⟩,
  ⟨3458650,3749051⟩,
  ⟨3458607,3749012⟩,
  ⟨3458564,3748973⟩,
  ⟨3458521,3748935⟩,
  ⟨3458478,3748896⟩,
  ⟨3458435,3748857⟩,
  ⟨3458392,3748819⟩,
  ⟨3458349,3748780⟩,
  ⟨3458306,3748741⟩,
  ⟨3458263,3748702⟩,
  ⟨3458220,3748664⟩
]

theorem screenA322300Block12928_12960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12928 screenA322300Boundary12960 screenA322300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12928 screenA322300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12960_12992 : List CellEndpoint := [
  ⟨3458177,3748625⟩,
  ⟨3458134,3748586⟩,
  ⟨3458091,3748548⟩,
  ⟨3458048,3748509⟩,
  ⟨3458005,3748470⟩,
  ⟨3457962,3748431⟩,
  ⟨3457919,3748393⟩,
  ⟨3457876,3748354⟩,
  ⟨3457833,3748315⟩,
  ⟨3457790,3748277⟩,
  ⟨3457747,3748238⟩,
  ⟨3457704,3748199⟩,
  ⟨3457661,3748161⟩,
  ⟨3457618,3748122⟩,
  ⟨3457575,3748083⟩,
  ⟨3457532,3748045⟩,
  ⟨3457489,3748006⟩,
  ⟨3457446,3747967⟩,
  ⟨3457403,3747929⟩,
  ⟨3457360,3747890⟩,
  ⟨3457317,3747851⟩,
  ⟨3457274,3747813⟩,
  ⟨3457231,3747774⟩,
  ⟨3457188,3747735⟩,
  ⟨3457145,3747697⟩,
  ⟨3457102,3747658⟩,
  ⟨3457059,3747619⟩,
  ⟨3457016,3747581⟩,
  ⟨3456973,3747542⟩,
  ⟨3456930,3747503⟩,
  ⟨3456887,3747465⟩,
  ⟨3456844,3747426⟩
]

theorem screenA322300Block12960_12992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12960 screenA322300Boundary12992 screenA322300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12960 screenA322300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12992_13024 : List CellEndpoint := [
  ⟨3456801,3747388⟩,
  ⟨3456758,3747349⟩,
  ⟨3456715,3747310⟩,
  ⟨3456672,3747272⟩,
  ⟨3456629,3747233⟩,
  ⟨3456586,3747194⟩,
  ⟨3456544,3747156⟩,
  ⟨3456501,3747117⟩,
  ⟨3456458,3747079⟩,
  ⟨3456415,3747040⟩,
  ⟨3456372,3747001⟩,
  ⟨3456329,3746963⟩,
  ⟨3456286,3746924⟩,
  ⟨3456243,3746886⟩,
  ⟨3456200,3746847⟩,
  ⟨3456157,3746808⟩,
  ⟨3456114,3746770⟩,
  ⟨3456071,3746731⟩,
  ⟨3456028,3746693⟩,
  ⟨3455986,3746654⟩,
  ⟨3455943,3746616⟩,
  ⟨3455900,3746577⟩,
  ⟨3455857,3746538⟩,
  ⟨3455814,3746500⟩,
  ⟨3455771,3746461⟩,
  ⟨3455728,3746423⟩,
  ⟨3455685,3746384⟩,
  ⟨3455642,3746346⟩,
  ⟨3455600,3746307⟩,
  ⟨3455557,3746268⟩,
  ⟨3455514,3746230⟩,
  ⟨3455471,3746191⟩
]

theorem screenA322300Block12992_13024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12992 screenA322300Boundary13024 screenA322300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12992 screenA322300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13024_13056 : List CellEndpoint := [
  ⟨3455428,3746153⟩,
  ⟨3455385,3746114⟩,
  ⟨3455342,3746076⟩,
  ⟨3455299,3746037⟩,
  ⟨3455257,3745999⟩,
  ⟨3455214,3745960⟩,
  ⟨3455171,3745922⟩,
  ⟨3455128,3745883⟩,
  ⟨3455085,3745845⟩,
  ⟨3455042,3745806⟩,
  ⟨3454999,3745768⟩,
  ⟨3454957,3745729⟩,
  ⟨3454914,3745691⟩,
  ⟨3454871,3745652⟩,
  ⟨3454828,3745613⟩,
  ⟨3454785,3745575⟩,
  ⟨3454742,3745536⟩,
  ⟨3454699,3745498⟩,
  ⟨3454657,3745459⟩,
  ⟨3454614,3745421⟩,
  ⟨3454571,3745383⟩,
  ⟨3454528,3745344⟩,
  ⟨3454485,3745306⟩,
  ⟨3454443,3745267⟩,
  ⟨3454400,3745229⟩,
  ⟨3454357,3745190⟩,
  ⟨3454314,3745152⟩,
  ⟨3454271,3745113⟩,
  ⟨3454228,3745075⟩,
  ⟨3454186,3745036⟩,
  ⟨3454143,3744998⟩,
  ⟨3454100,3744959⟩
]

theorem screenA322300Block13024_13056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13024 screenA322300Boundary13056 screenA322300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13024 screenA322300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13056_13088 : List CellEndpoint := [
  ⟨3454057,3744921⟩,
  ⟨3454014,3744882⟩,
  ⟨3453972,3744844⟩,
  ⟨3453929,3744805⟩,
  ⟨3453886,3744767⟩,
  ⟨3453843,3744729⟩,
  ⟨3453801,3744690⟩,
  ⟨3453758,3744652⟩,
  ⟨3453715,3744613⟩,
  ⟨3453672,3744575⟩,
  ⟨3453629,3744536⟩,
  ⟨3453587,3744498⟩,
  ⟨3453544,3744459⟩,
  ⟨3453501,3744421⟩,
  ⟨3453458,3744383⟩,
  ⟨3453416,3744344⟩,
  ⟨3453373,3744306⟩,
  ⟨3453330,3744267⟩,
  ⟨3453287,3744229⟩,
  ⟨3453245,3744191⟩,
  ⟨3453202,3744152⟩,
  ⟨3453159,3744114⟩,
  ⟨3453116,3744075⟩,
  ⟨3453074,3744037⟩,
  ⟨3453031,3743999⟩,
  ⟨3452988,3743960⟩,
  ⟨3452945,3743922⟩,
  ⟨3452903,3743883⟩,
  ⟨3452860,3743845⟩,
  ⟨3452817,3743807⟩,
  ⟨3452775,3743768⟩,
  ⟨3452732,3743730⟩
]

theorem screenA322300Block13056_13088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13056 screenA322300Boundary13088 screenA322300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13056 screenA322300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13088_13120 : List CellEndpoint := [
  ⟨3452689,3743691⟩,
  ⟨3452646,3743653⟩,
  ⟨3452604,3743615⟩,
  ⟨3452561,3743576⟩,
  ⟨3452518,3743538⟩,
  ⟨3452476,3743500⟩,
  ⟨3452433,3743461⟩,
  ⟨3452390,3743423⟩,
  ⟨3452348,3743384⟩,
  ⟨3452305,3743346⟩,
  ⟨3452262,3743308⟩,
  ⟨3452220,3743269⟩,
  ⟨3452177,3743231⟩,
  ⟨3452134,3743193⟩,
  ⟨3452091,3743154⟩,
  ⟨3452049,3743116⟩,
  ⟨3452006,3743078⟩,
  ⟨3451963,3743039⟩,
  ⟨3451921,3743001⟩,
  ⟨3451878,3742963⟩,
  ⟨3451835,3742924⟩,
  ⟨3451793,3742886⟩,
  ⟨3451750,3742848⟩,
  ⟨3451708,3742809⟩,
  ⟨3451665,3742771⟩,
  ⟨3451622,3742733⟩,
  ⟨3451580,3742694⟩,
  ⟨3451537,3742656⟩,
  ⟨3451494,3742618⟩,
  ⟨3451452,3742580⟩,
  ⟨3451409,3742541⟩,
  ⟨3451366,3742503⟩
]

theorem screenA322300Block13088_13120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13088 screenA322300Boundary13120 screenA322300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13088 screenA322300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13120_13152 : List CellEndpoint := [
  ⟨3451324,3742465⟩,
  ⟨3451281,3742426⟩,
  ⟨3451238,3742388⟩,
  ⟨3451196,3742350⟩,
  ⟨3451153,3742312⟩,
  ⟨3451111,3742273⟩,
  ⟨3451068,3742235⟩,
  ⟨3451025,3742197⟩,
  ⟨3450983,3742158⟩,
  ⟨3450940,3742120⟩,
  ⟨3450898,3742082⟩,
  ⟨3450855,3742044⟩,
  ⟨3450812,3742005⟩,
  ⟨3450770,3741967⟩,
  ⟨3450727,3741929⟩,
  ⟨3450685,3741891⟩,
  ⟨3450642,3741852⟩,
  ⟨3450599,3741814⟩,
  ⟨3450557,3741776⟩,
  ⟨3450514,3741738⟩,
  ⟨3450472,3741699⟩,
  ⟨3450429,3741661⟩,
  ⟨3450387,3741623⟩,
  ⟨3450344,3741585⟩,
  ⟨3450301,3741546⟩,
  ⟨3450259,3741508⟩,
  ⟨3450216,3741470⟩,
  ⟨3450174,3741432⟩,
  ⟨3450131,3741393⟩,
  ⟨3450089,3741355⟩,
  ⟨3450046,3741317⟩,
  ⟨3450003,3741279⟩
]

theorem screenA322300Block13120_13152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13120 screenA322300Boundary13152 screenA322300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13120 screenA322300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13152_13184 : List CellEndpoint := [
  ⟨3449961,3741241⟩,
  ⟨3449918,3741202⟩,
  ⟨3449876,3741164⟩,
  ⟨3449833,3741126⟩,
  ⟨3449791,3741088⟩,
  ⟨3449748,3741050⟩,
  ⟨3449706,3741011⟩,
  ⟨3449663,3740973⟩,
  ⟨3449620,3740935⟩,
  ⟨3449578,3740897⟩,
  ⟨3449535,3740859⟩,
  ⟨3449493,3740820⟩,
  ⟨3449450,3740782⟩,
  ⟨3449408,3740744⟩,
  ⟨3449365,3740706⟩,
  ⟨3449323,3740668⟩,
  ⟨3449280,3740630⟩,
  ⟨3449238,3740591⟩,
  ⟨3449195,3740553⟩,
  ⟨3449153,3740515⟩,
  ⟨3449110,3740477⟩,
  ⟨3449068,3740439⟩,
  ⟨3449025,3740401⟩,
  ⟨3448983,3740362⟩,
  ⟨3448940,3740324⟩,
  ⟨3448898,3740286⟩,
  ⟨3448855,3740248⟩,
  ⟨3448813,3740210⟩,
  ⟨3448770,3740172⟩,
  ⟨3448728,3740133⟩,
  ⟨3448685,3740095⟩,
  ⟨3448643,3740057⟩
]

theorem screenA322300Block13152_13184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13152 screenA322300Boundary13184 screenA322300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13152 screenA322300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13184_13216 : List CellEndpoint := [
  ⟨3448600,3740019⟩,
  ⟨3448558,3739981⟩,
  ⟨3448516,3739943⟩,
  ⟨3448473,3739905⟩,
  ⟨3448431,3739867⟩,
  ⟨3448388,3739828⟩,
  ⟨3448346,3739790⟩,
  ⟨3448303,3739752⟩,
  ⟨3448261,3739714⟩,
  ⟨3448218,3739676⟩,
  ⟨3448176,3739638⟩,
  ⟨3448133,3739600⟩,
  ⟨3448091,3739562⟩,
  ⟨3448049,3739524⟩,
  ⟨3448006,3739486⟩,
  ⟨3447964,3739447⟩,
  ⟨3447921,3739409⟩,
  ⟨3447879,3739371⟩,
  ⟨3447836,3739333⟩,
  ⟨3447794,3739295⟩,
  ⟨3447752,3739257⟩,
  ⟨3447709,3739219⟩,
  ⟨3447667,3739181⟩,
  ⟨3447624,3739143⟩,
  ⟨3447582,3739105⟩,
  ⟨3447540,3739067⟩,
  ⟨3447497,3739029⟩,
  ⟨3447455,3738990⟩,
  ⟨3447412,3738952⟩,
  ⟨3447370,3738914⟩,
  ⟨3447327,3738876⟩,
  ⟨3447285,3738838⟩
]

theorem screenA322300Block13184_13216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13184 screenA322300Boundary13216 screenA322300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13184 screenA322300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13216_13248 : List CellEndpoint := [
  ⟨3447243,3738800⟩,
  ⟨3447200,3738762⟩,
  ⟨3447158,3738724⟩,
  ⟨3447116,3738686⟩,
  ⟨3447073,3738648⟩,
  ⟨3447031,3738610⟩,
  ⟨3446988,3738572⟩,
  ⟨3446946,3738534⟩,
  ⟨3446904,3738496⟩,
  ⟨3446861,3738458⟩,
  ⟨3446819,3738420⟩,
  ⟨3446777,3738382⟩,
  ⟨3446734,3738344⟩,
  ⟨3446692,3738306⟩,
  ⟨3446649,3738268⟩,
  ⟨3446607,3738230⟩,
  ⟨3446565,3738192⟩,
  ⟨3446522,3738154⟩,
  ⟨3446480,3738116⟩,
  ⟨3446438,3738078⟩,
  ⟨3446395,3738040⟩,
  ⟨3446353,3738002⟩,
  ⟨3446311,3737964⟩,
  ⟨3446268,3737926⟩,
  ⟨3446226,3737888⟩,
  ⟨3446184,3737850⟩,
  ⟨3446141,3737812⟩,
  ⟨3446099,3737774⟩,
  ⟨3446057,3737736⟩,
  ⟨3446014,3737698⟩,
  ⟨3445972,3737660⟩,
  ⟨3445930,3737622⟩
]

theorem screenA322300Block13216_13248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13216 screenA322300Boundary13248 screenA322300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13216 screenA322300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13248_13280 : List CellEndpoint := [
  ⟨3445887,3737584⟩,
  ⟨3445845,3737546⟩,
  ⟨3445803,3737508⟩,
  ⟨3445761,3737470⟩,
  ⟨3445718,3737432⟩,
  ⟨3445676,3737394⟩,
  ⟨3445634,3737356⟩,
  ⟨3445591,3737318⟩,
  ⟨3445549,3737280⟩,
  ⟨3445507,3737242⟩,
  ⟨3445464,3737204⟩,
  ⟨3445422,3737166⟩,
  ⟨3445380,3737128⟩,
  ⟨3445338,3737091⟩,
  ⟨3445295,3737053⟩,
  ⟨3445253,3737015⟩,
  ⟨3445211,3736977⟩,
  ⟨3445168,3736939⟩,
  ⟨3445126,3736901⟩,
  ⟨3445084,3736863⟩,
  ⟨3445042,3736825⟩,
  ⟨3444999,3736787⟩,
  ⟨3444957,3736749⟩,
  ⟨3444915,3736711⟩,
  ⟨3444873,3736673⟩,
  ⟨3444830,3736635⟩,
  ⟨3444788,3736598⟩,
  ⟨3444746,3736560⟩,
  ⟨3444704,3736522⟩,
  ⟨3444661,3736484⟩,
  ⟨3444619,3736446⟩,
  ⟨3444577,3736408⟩
]

theorem screenA322300Block13248_13280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13248 screenA322300Boundary13280 screenA322300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13248 screenA322300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13280_13312 : List CellEndpoint := [
  ⟨3444535,3736370⟩,
  ⟨3444492,3736332⟩,
  ⟨3444450,3736294⟩,
  ⟨3444408,3736257⟩,
  ⟨3444366,3736219⟩,
  ⟨3444324,3736181⟩,
  ⟨3444281,3736143⟩,
  ⟨3444239,3736105⟩,
  ⟨3444197,3736067⟩,
  ⟨3444155,3736029⟩,
  ⟨3444112,3735991⟩,
  ⟨3444070,3735954⟩,
  ⟨3444028,3735916⟩,
  ⟨3443986,3735878⟩,
  ⟨3443944,3735840⟩,
  ⟨3443901,3735802⟩,
  ⟨3443859,3735764⟩,
  ⟨3443817,3735726⟩,
  ⟨3443775,3735689⟩,
  ⟨3443733,3735651⟩,
  ⟨3443690,3735613⟩,
  ⟨3443648,3735575⟩,
  ⟨3443606,3735537⟩,
  ⟨3443564,3735499⟩,
  ⟨3443522,3735462⟩,
  ⟨3443480,3735424⟩,
  ⟨3443437,3735386⟩,
  ⟨3443395,3735348⟩,
  ⟨3443353,3735310⟩,
  ⟨3443311,3735273⟩,
  ⟨3443269,3735235⟩,
  ⟨3443227,3735197⟩
]

theorem screenA322300Block13280_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13280 screenA322300Boundary13312 screenA322300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13280 screenA322300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12800_12864 : List CellEndpoint := screenA322300Rows12800_12832++screenA322300Rows12832_12864
theorem screenA322300Block12800_12864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12800 screenA322300Boundary12864 screenA322300Rows12800_12864 :=
  screenA322300Block12800_12832.append screenA322300Block12832_12864

def screenA322300Rows12864_12928 : List CellEndpoint := screenA322300Rows12864_12896++screenA322300Rows12896_12928
theorem screenA322300Block12864_12928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12864 screenA322300Boundary12928 screenA322300Rows12864_12928 :=
  screenA322300Block12864_12896.append screenA322300Block12896_12928

def screenA322300Rows12800_12928 : List CellEndpoint := screenA322300Rows12800_12864++screenA322300Rows12864_12928
theorem screenA322300Block12800_12928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12800 screenA322300Boundary12928 screenA322300Rows12800_12928 :=
  screenA322300Block12800_12864.append screenA322300Block12864_12928

def screenA322300Rows12928_12992 : List CellEndpoint := screenA322300Rows12928_12960++screenA322300Rows12960_12992
theorem screenA322300Block12928_12992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12928 screenA322300Boundary12992 screenA322300Rows12928_12992 :=
  screenA322300Block12928_12960.append screenA322300Block12960_12992

def screenA322300Rows12992_13056 : List CellEndpoint := screenA322300Rows12992_13024++screenA322300Rows13024_13056
theorem screenA322300Block12992_13056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12992 screenA322300Boundary13056 screenA322300Rows12992_13056 :=
  screenA322300Block12992_13024.append screenA322300Block13024_13056

def screenA322300Rows12928_13056 : List CellEndpoint := screenA322300Rows12928_12992++screenA322300Rows12992_13056
theorem screenA322300Block12928_13056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12928 screenA322300Boundary13056 screenA322300Rows12928_13056 :=
  screenA322300Block12928_12992.append screenA322300Block12992_13056

def screenA322300Rows12800_13056 : List CellEndpoint := screenA322300Rows12800_12928++screenA322300Rows12928_13056
theorem screenA322300Block12800_13056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12800 screenA322300Boundary13056 screenA322300Rows12800_13056 :=
  screenA322300Block12800_12928.append screenA322300Block12928_13056

def screenA322300Rows13056_13120 : List CellEndpoint := screenA322300Rows13056_13088++screenA322300Rows13088_13120
theorem screenA322300Block13056_13120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13056 screenA322300Boundary13120 screenA322300Rows13056_13120 :=
  screenA322300Block13056_13088.append screenA322300Block13088_13120

def screenA322300Rows13120_13184 : List CellEndpoint := screenA322300Rows13120_13152++screenA322300Rows13152_13184
theorem screenA322300Block13120_13184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13120 screenA322300Boundary13184 screenA322300Rows13120_13184 :=
  screenA322300Block13120_13152.append screenA322300Block13152_13184

def screenA322300Rows13056_13184 : List CellEndpoint := screenA322300Rows13056_13120++screenA322300Rows13120_13184
theorem screenA322300Block13056_13184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13056 screenA322300Boundary13184 screenA322300Rows13056_13184 :=
  screenA322300Block13056_13120.append screenA322300Block13120_13184

def screenA322300Rows13184_13248 : List CellEndpoint := screenA322300Rows13184_13216++screenA322300Rows13216_13248
theorem screenA322300Block13184_13248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13184 screenA322300Boundary13248 screenA322300Rows13184_13248 :=
  screenA322300Block13184_13216.append screenA322300Block13216_13248

def screenA322300Rows13248_13312 : List CellEndpoint := screenA322300Rows13248_13280++screenA322300Rows13280_13312
theorem screenA322300Block13248_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13248 screenA322300Boundary13312 screenA322300Rows13248_13312 :=
  screenA322300Block13248_13280.append screenA322300Block13280_13312

def screenA322300Rows13184_13312 : List CellEndpoint := screenA322300Rows13184_13248++screenA322300Rows13248_13312
theorem screenA322300Block13184_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13184 screenA322300Boundary13312 screenA322300Rows13184_13312 :=
  screenA322300Block13184_13248.append screenA322300Block13248_13312

def screenA322300Rows13056_13312 : List CellEndpoint := screenA322300Rows13056_13184++screenA322300Rows13184_13312
theorem screenA322300Block13056_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13056 screenA322300Boundary13312 screenA322300Rows13056_13312 :=
  screenA322300Block13056_13184.append screenA322300Block13184_13312

def screenA322300Rows12800_13312 : List CellEndpoint := screenA322300Rows12800_13056++screenA322300Rows13056_13312
theorem screenA322300Block12800_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12800 screenA322300Boundary13312 screenA322300Rows12800_13312 :=
  screenA322300Block12800_13056.append screenA322300Block13056_13312

end V8.RealModel.ScreenGrid
