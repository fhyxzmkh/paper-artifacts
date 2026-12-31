import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows15360_15392 : List CellEndpoint := [
  ⟨3529307,3817798⟩,
  ⟨3529271,3817766⟩,
  ⟨3529235,3817734⟩,
  ⟨3529199,3817702⟩,
  ⟨3529162,3817670⟩,
  ⟨3529126,3817638⟩,
  ⟨3529090,3817606⟩,
  ⟨3529054,3817573⟩,
  ⟨3529018,3817541⟩,
  ⟨3528982,3817509⟩,
  ⟨3528946,3817477⟩,
  ⟨3528910,3817445⟩,
  ⟨3528874,3817413⟩,
  ⟨3528838,3817381⟩,
  ⟨3528802,3817349⟩,
  ⟨3528766,3817317⟩,
  ⟨3528729,3817284⟩,
  ⟨3528693,3817252⟩,
  ⟨3528657,3817220⟩,
  ⟨3528621,3817188⟩,
  ⟨3528585,3817156⟩,
  ⟨3528549,3817124⟩,
  ⟨3528513,3817092⟩,
  ⟨3528477,3817060⟩,
  ⟨3528441,3817028⟩,
  ⟨3528405,3816996⟩,
  ⟨3528369,3816963⟩,
  ⟨3528333,3816931⟩,
  ⟨3528297,3816899⟩,
  ⟨3528261,3816867⟩,
  ⟨3528225,3816835⟩,
  ⟨3528189,3816803⟩
]

theorem screenB577900Block15360_15392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary15392 screenB577900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15360 screenB577900Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15392_15424 : List CellEndpoint := [
  ⟨3528153,3816771⟩,
  ⟨3528117,3816739⟩,
  ⟨3528080,3816707⟩,
  ⟨3528044,3816675⟩,
  ⟨3528008,3816643⟩,
  ⟨3527972,3816611⟩,
  ⟨3527936,3816579⟩,
  ⟨3527900,3816547⟩,
  ⟨3527864,3816514⟩,
  ⟨3527828,3816482⟩,
  ⟨3527792,3816450⟩,
  ⟨3527756,3816418⟩,
  ⟨3527720,3816386⟩,
  ⟨3527684,3816354⟩,
  ⟨3527648,3816322⟩,
  ⟨3527612,3816290⟩,
  ⟨3527576,3816258⟩,
  ⟨3527540,3816226⟩,
  ⟨3527504,3816194⟩,
  ⟨3527468,3816162⟩,
  ⟨3527432,3816130⟩,
  ⟨3527396,3816098⟩,
  ⟨3527360,3816066⟩,
  ⟨3527324,3816034⟩,
  ⟨3527288,3816002⟩,
  ⟨3527252,3815970⟩,
  ⟨3527216,3815938⟩,
  ⟨3527180,3815906⟩,
  ⟨3527144,3815874⟩,
  ⟨3527108,3815842⟩,
  ⟨3527072,3815810⟩,
  ⟨3527036,3815778⟩
]

theorem screenB577900Block15392_15424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15392 screenB577900Boundary15424 screenB577900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15392 screenB577900Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15424_15456 : List CellEndpoint := [
  ⟨3527000,3815746⟩,
  ⟨3526964,3815714⟩,
  ⟨3526928,3815682⟩,
  ⟨3526892,3815650⟩,
  ⟨3526856,3815618⟩,
  ⟨3526820,3815586⟩,
  ⟨3526784,3815554⟩,
  ⟨3526748,3815522⟩,
  ⟨3526712,3815490⟩,
  ⟨3526676,3815458⟩,
  ⟨3526640,3815426⟩,
  ⟨3526605,3815394⟩,
  ⟨3526569,3815362⟩,
  ⟨3526533,3815330⟩,
  ⟨3526497,3815298⟩,
  ⟨3526461,3815266⟩,
  ⟨3526425,3815234⟩,
  ⟨3526389,3815202⟩,
  ⟨3526353,3815170⟩,
  ⟨3526317,3815138⟩,
  ⟨3526281,3815106⟩,
  ⟨3526245,3815074⟩,
  ⟨3526209,3815042⟩,
  ⟨3526173,3815010⟩,
  ⟨3526137,3814978⟩,
  ⟨3526101,3814946⟩,
  ⟨3526065,3814914⟩,
  ⟨3526029,3814882⟩,
  ⟨3525993,3814850⟩,
  ⟨3525958,3814818⟩,
  ⟨3525922,3814786⟩,
  ⟨3525886,3814754⟩
]

theorem screenB577900Block15424_15456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15424 screenB577900Boundary15456 screenB577900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15424 screenB577900Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15456_15488 : List CellEndpoint := [
  ⟨3525850,3814722⟩,
  ⟨3525814,3814690⟩,
  ⟨3525778,3814658⟩,
  ⟨3525742,3814626⟩,
  ⟨3525706,3814594⟩,
  ⟨3525670,3814562⟩,
  ⟨3525634,3814530⟩,
  ⟨3525598,3814498⟩,
  ⟨3525562,3814466⟩,
  ⟨3525526,3814435⟩,
  ⟨3525491,3814403⟩,
  ⟨3525455,3814371⟩,
  ⟨3525419,3814339⟩,
  ⟨3525383,3814307⟩,
  ⟨3525347,3814275⟩,
  ⟨3525311,3814243⟩,
  ⟨3525275,3814211⟩,
  ⟨3525239,3814179⟩,
  ⟨3525203,3814147⟩,
  ⟨3525167,3814115⟩,
  ⟨3525132,3814083⟩,
  ⟨3525096,3814051⟩,
  ⟨3525060,3814019⟩,
  ⟨3525024,3813988⟩,
  ⟨3524988,3813956⟩,
  ⟨3524952,3813924⟩,
  ⟨3524916,3813892⟩,
  ⟨3524880,3813860⟩,
  ⟨3524845,3813828⟩,
  ⟨3524809,3813796⟩,
  ⟨3524773,3813764⟩,
  ⟨3524737,3813732⟩
]

theorem screenB577900Block15456_15488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15456 screenB577900Boundary15488 screenB577900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15456 screenB577900Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15488_15520 : List CellEndpoint := [
  ⟨3524701,3813700⟩,
  ⟨3524665,3813669⟩,
  ⟨3524629,3813637⟩,
  ⟨3524593,3813605⟩,
  ⟨3524558,3813573⟩,
  ⟨3524522,3813541⟩,
  ⟨3524486,3813509⟩,
  ⟨3524450,3813477⟩,
  ⟨3524414,3813445⟩,
  ⟨3524378,3813413⟩,
  ⟨3524342,3813382⟩,
  ⟨3524307,3813350⟩,
  ⟨3524271,3813318⟩,
  ⟨3524235,3813286⟩,
  ⟨3524199,3813254⟩,
  ⟨3524163,3813222⟩,
  ⟨3524127,3813190⟩,
  ⟨3524092,3813158⟩,
  ⟨3524056,3813127⟩,
  ⟨3524020,3813095⟩,
  ⟨3523984,3813063⟩,
  ⟨3523948,3813031⟩,
  ⟨3523912,3812999⟩,
  ⟨3523877,3812967⟩,
  ⟨3523841,3812935⟩,
  ⟨3523805,3812904⟩,
  ⟨3523769,3812872⟩,
  ⟨3523733,3812840⟩,
  ⟨3523698,3812808⟩,
  ⟨3523662,3812776⟩,
  ⟨3523626,3812744⟩,
  ⟨3523590,3812712⟩
]

theorem screenB577900Block15488_15520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15488 screenB577900Boundary15520 screenB577900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15488 screenB577900Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15520_15552 : List CellEndpoint := [
  ⟨3523554,3812681⟩,
  ⟨3523518,3812649⟩,
  ⟨3523483,3812617⟩,
  ⟨3523447,3812585⟩,
  ⟨3523411,3812553⟩,
  ⟨3523375,3812521⟩,
  ⟨3523339,3812490⟩,
  ⟨3523304,3812458⟩,
  ⟨3523268,3812426⟩,
  ⟨3523232,3812394⟩,
  ⟨3523196,3812362⟩,
  ⟨3523160,3812330⟩,
  ⟨3523125,3812299⟩,
  ⟨3523089,3812267⟩,
  ⟨3523053,3812235⟩,
  ⟨3523017,3812203⟩,
  ⟨3522982,3812171⟩,
  ⟨3522946,3812140⟩,
  ⟨3522910,3812108⟩,
  ⟨3522874,3812076⟩,
  ⟨3522838,3812044⟩,
  ⟨3522803,3812012⟩,
  ⟨3522767,3811981⟩,
  ⟨3522731,3811949⟩,
  ⟨3522695,3811917⟩,
  ⟨3522660,3811885⟩,
  ⟨3522624,3811853⟩,
  ⟨3522588,3811822⟩,
  ⟨3522552,3811790⟩,
  ⟨3522516,3811758⟩,
  ⟨3522481,3811726⟩,
  ⟨3522445,3811694⟩
]

theorem screenB577900Block15520_15552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15520 screenB577900Boundary15552 screenB577900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15520 screenB577900Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15552_15584 : List CellEndpoint := [
  ⟨3522409,3811663⟩,
  ⟨3522373,3811631⟩,
  ⟨3522338,3811599⟩,
  ⟨3522302,3811567⟩,
  ⟨3522266,3811536⟩,
  ⟨3522230,3811504⟩,
  ⟨3522195,3811472⟩,
  ⟨3522159,3811440⟩,
  ⟨3522123,3811408⟩,
  ⟨3522087,3811377⟩,
  ⟨3522052,3811345⟩,
  ⟨3522016,3811313⟩,
  ⟨3521980,3811281⟩,
  ⟨3521945,3811250⟩,
  ⟨3521909,3811218⟩,
  ⟨3521873,3811186⟩,
  ⟨3521837,3811154⟩,
  ⟨3521802,3811123⟩,
  ⟨3521766,3811091⟩,
  ⟨3521730,3811059⟩,
  ⟨3521695,3811027⟩,
  ⟨3521659,3810996⟩,
  ⟨3521623,3810964⟩,
  ⟨3521587,3810932⟩,
  ⟨3521552,3810900⟩,
  ⟨3521516,3810869⟩,
  ⟨3521480,3810837⟩,
  ⟨3521445,3810805⟩,
  ⟨3521409,3810773⟩,
  ⟨3521373,3810742⟩,
  ⟨3521337,3810710⟩,
  ⟨3521302,3810678⟩
]

theorem screenB577900Block15552_15584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15552 screenB577900Boundary15584 screenB577900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15552 screenB577900Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15584_15616 : List CellEndpoint := [
  ⟨3521266,3810647⟩,
  ⟨3521230,3810615⟩,
  ⟨3521195,3810583⟩,
  ⟨3521159,3810551⟩,
  ⟨3521123,3810520⟩,
  ⟨3521088,3810488⟩,
  ⟨3521052,3810456⟩,
  ⟨3521016,3810425⟩,
  ⟨3520981,3810393⟩,
  ⟨3520945,3810361⟩,
  ⟨3520909,3810329⟩,
  ⟨3520874,3810298⟩,
  ⟨3520838,3810266⟩,
  ⟨3520802,3810234⟩,
  ⟨3520766,3810203⟩,
  ⟨3520731,3810171⟩,
  ⟨3520695,3810139⟩,
  ⟨3520659,3810108⟩,
  ⟨3520624,3810076⟩,
  ⟨3520588,3810044⟩,
  ⟨3520552,3810012⟩,
  ⟨3520517,3809981⟩,
  ⟨3520481,3809949⟩,
  ⟨3520446,3809917⟩,
  ⟨3520410,3809886⟩,
  ⟨3520374,3809854⟩,
  ⟨3520339,3809822⟩,
  ⟨3520303,3809791⟩,
  ⟨3520267,3809759⟩,
  ⟨3520232,3809727⟩,
  ⟨3520196,3809696⟩,
  ⟨3520160,3809664⟩
]

theorem screenB577900Block15584_15616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15584 screenB577900Boundary15616 screenB577900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15584 screenB577900Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15616_15648 : List CellEndpoint := [
  ⟨3520125,3809632⟩,
  ⟨3520089,3809601⟩,
  ⟨3520053,3809569⟩,
  ⟨3520018,3809537⟩,
  ⟨3519982,3809506⟩,
  ⟨3519947,3809474⟩,
  ⟨3519911,3809442⟩,
  ⟨3519875,3809411⟩,
  ⟨3519840,3809379⟩,
  ⟨3519804,3809347⟩,
  ⟨3519768,3809316⟩,
  ⟨3519733,3809284⟩,
  ⟨3519697,3809252⟩,
  ⟨3519662,3809221⟩,
  ⟨3519626,3809189⟩,
  ⟨3519590,3809158⟩,
  ⟨3519555,3809126⟩,
  ⟨3519519,3809094⟩,
  ⟨3519483,3809063⟩,
  ⟨3519448,3809031⟩,
  ⟨3519412,3808999⟩,
  ⟨3519377,3808968⟩,
  ⟨3519341,3808936⟩,
  ⟨3519305,3808904⟩,
  ⟨3519270,3808873⟩,
  ⟨3519234,3808841⟩,
  ⟨3519199,3808810⟩,
  ⟨3519163,3808778⟩,
  ⟨3519128,3808746⟩,
  ⟨3519092,3808715⟩,
  ⟨3519056,3808683⟩,
  ⟨3519021,3808652⟩
]

theorem screenB577900Block15616_15648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15616 screenB577900Boundary15648 screenB577900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15616 screenB577900Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15648_15680 : List CellEndpoint := [
  ⟨3518985,3808620⟩,
  ⟨3518950,3808588⟩,
  ⟨3518914,3808557⟩,
  ⟨3518878,3808525⟩,
  ⟨3518843,3808493⟩,
  ⟨3518807,3808462⟩,
  ⟨3518772,3808430⟩,
  ⟨3518736,3808399⟩,
  ⟨3518701,3808367⟩,
  ⟨3518665,3808336⟩,
  ⟨3518629,3808304⟩,
  ⟨3518594,3808272⟩,
  ⟨3518558,3808241⟩,
  ⟨3518523,3808209⟩,
  ⟨3518487,3808178⟩,
  ⟨3518452,3808146⟩,
  ⟨3518416,3808114⟩,
  ⟨3518381,3808083⟩,
  ⟨3518345,3808051⟩,
  ⟨3518309,3808020⟩,
  ⟨3518274,3807988⟩,
  ⟨3518238,3807957⟩,
  ⟨3518203,3807925⟩,
  ⟨3518167,3807893⟩,
  ⟨3518132,3807862⟩,
  ⟨3518096,3807830⟩,
  ⟨3518061,3807799⟩,
  ⟨3518025,3807767⟩,
  ⟨3517990,3807736⟩,
  ⟨3517954,3807704⟩,
  ⟨3517919,3807672⟩,
  ⟨3517883,3807641⟩
]

theorem screenB577900Block15648_15680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15648 screenB577900Boundary15680 screenB577900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15648 screenB577900Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15680_15712 : List CellEndpoint := [
  ⟨3517848,3807609⟩,
  ⟨3517812,3807578⟩,
  ⟨3517776,3807546⟩,
  ⟨3517741,3807515⟩,
  ⟨3517705,3807483⟩,
  ⟨3517670,3807452⟩,
  ⟨3517634,3807420⟩,
  ⟨3517599,3807389⟩,
  ⟨3517563,3807357⟩,
  ⟨3517528,3807325⟩,
  ⟨3517492,3807294⟩,
  ⟨3517457,3807262⟩,
  ⟨3517421,3807231⟩,
  ⟨3517386,3807199⟩,
  ⟨3517350,3807168⟩,
  ⟨3517315,3807136⟩,
  ⟨3517279,3807105⟩,
  ⟨3517244,3807073⟩,
  ⟨3517208,3807042⟩,
  ⟨3517173,3807010⟩,
  ⟨3517137,3806979⟩,
  ⟨3517102,3806947⟩,
  ⟨3517066,3806916⟩,
  ⟨3517031,3806884⟩,
  ⟨3516995,3806853⟩,
  ⟨3516960,3806821⟩,
  ⟨3516924,3806790⟩,
  ⟨3516889,3806758⟩,
  ⟨3516853,3806727⟩,
  ⟨3516818,3806695⟩,
  ⟨3516782,3806664⟩,
  ⟨3516747,3806632⟩
]

theorem screenB577900Block15680_15712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15680 screenB577900Boundary15712 screenB577900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15680 screenB577900Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15712_15744 : List CellEndpoint := [
  ⟨3516712,3806601⟩,
  ⟨3516676,3806569⟩,
  ⟨3516641,3806538⟩,
  ⟨3516605,3806506⟩,
  ⟨3516570,3806475⟩,
  ⟨3516534,3806443⟩,
  ⟨3516499,3806412⟩,
  ⟨3516463,3806380⟩,
  ⟨3516428,3806349⟩,
  ⟨3516392,3806317⟩,
  ⟨3516357,3806286⟩,
  ⟨3516321,3806254⟩,
  ⟨3516286,3806223⟩,
  ⟨3516251,3806191⟩,
  ⟨3516215,3806160⟩,
  ⟨3516180,3806128⟩,
  ⟨3516144,3806097⟩,
  ⟨3516109,3806065⟩,
  ⟨3516073,3806034⟩,
  ⟨3516038,3806002⟩,
  ⟨3516002,3805971⟩,
  ⟨3515967,3805940⟩,
  ⟨3515932,3805908⟩,
  ⟨3515896,3805877⟩,
  ⟨3515861,3805845⟩,
  ⟨3515825,3805814⟩,
  ⟨3515790,3805782⟩,
  ⟨3515754,3805751⟩,
  ⟨3515719,3805719⟩,
  ⟨3515684,3805688⟩,
  ⟨3515648,3805657⟩,
  ⟨3515613,3805625⟩
]

theorem screenB577900Block15712_15744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15712 screenB577900Boundary15744 screenB577900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15712 screenB577900Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15744_15776 : List CellEndpoint := [
  ⟨3515577,3805594⟩,
  ⟨3515542,3805562⟩,
  ⟨3515506,3805531⟩,
  ⟨3515471,3805499⟩,
  ⟨3515436,3805468⟩,
  ⟨3515400,3805436⟩,
  ⟨3515365,3805405⟩,
  ⟨3515329,3805374⟩,
  ⟨3515294,3805342⟩,
  ⟨3515259,3805311⟩,
  ⟨3515223,3805279⟩,
  ⟨3515188,3805248⟩,
  ⟨3515152,3805216⟩,
  ⟨3515117,3805185⟩,
  ⟨3515082,3805154⟩,
  ⟨3515046,3805122⟩,
  ⟨3515011,3805091⟩,
  ⟨3514975,3805059⟩,
  ⟨3514940,3805028⟩,
  ⟨3514905,3804997⟩,
  ⟨3514869,3804965⟩,
  ⟨3514834,3804934⟩,
  ⟨3514799,3804902⟩,
  ⟨3514763,3804871⟩,
  ⟨3514728,3804840⟩,
  ⟨3514692,3804808⟩,
  ⟨3514657,3804777⟩,
  ⟨3514622,3804745⟩,
  ⟨3514586,3804714⟩,
  ⟨3514551,3804683⟩,
  ⟨3514516,3804651⟩,
  ⟨3514480,3804620⟩
]

theorem screenB577900Block15744_15776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15744 screenB577900Boundary15776 screenB577900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15744 screenB577900Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15776_15808 : List CellEndpoint := [
  ⟨3514445,3804588⟩,
  ⟨3514410,3804557⟩,
  ⟨3514374,3804526⟩,
  ⟨3514339,3804494⟩,
  ⟨3514303,3804463⟩,
  ⟨3514268,3804432⟩,
  ⟨3514233,3804400⟩,
  ⟨3514197,3804369⟩,
  ⟨3514162,3804337⟩,
  ⟨3514127,3804306⟩,
  ⟨3514091,3804275⟩,
  ⟨3514056,3804243⟩,
  ⟨3514021,3804212⟩,
  ⟨3513985,3804181⟩,
  ⟨3513950,3804149⟩,
  ⟨3513915,3804118⟩,
  ⟨3513879,3804087⟩,
  ⟨3513844,3804055⟩,
  ⟨3513809,3804024⟩,
  ⟨3513773,3803993⟩,
  ⟨3513738,3803961⟩,
  ⟨3513703,3803930⟩,
  ⟨3513667,3803898⟩,
  ⟨3513632,3803867⟩,
  ⟨3513597,3803836⟩,
  ⟨3513561,3803804⟩,
  ⟨3513526,3803773⟩,
  ⟨3513491,3803742⟩,
  ⟨3513456,3803710⟩,
  ⟨3513420,3803679⟩,
  ⟨3513385,3803648⟩,
  ⟨3513350,3803616⟩
]

theorem screenB577900Block15776_15808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15776 screenB577900Boundary15808 screenB577900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15776 screenB577900Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15808_15840 : List CellEndpoint := [
  ⟨3513314,3803585⟩,
  ⟨3513279,3803554⟩,
  ⟨3513244,3803522⟩,
  ⟨3513208,3803491⟩,
  ⟨3513173,3803460⟩,
  ⟨3513138,3803429⟩,
  ⟨3513103,3803397⟩,
  ⟨3513067,3803366⟩,
  ⟨3513032,3803335⟩,
  ⟨3512997,3803303⟩,
  ⟨3512961,3803272⟩,
  ⟨3512926,3803241⟩,
  ⟨3512891,3803209⟩,
  ⟨3512856,3803178⟩,
  ⟨3512820,3803147⟩,
  ⟨3512785,3803115⟩,
  ⟨3512750,3803084⟩,
  ⟨3512714,3803053⟩,
  ⟨3512679,3803022⟩,
  ⟨3512644,3802990⟩,
  ⟨3512609,3802959⟩,
  ⟨3512573,3802928⟩,
  ⟨3512538,3802896⟩,
  ⟨3512503,3802865⟩,
  ⟨3512468,3802834⟩,
  ⟨3512432,3802803⟩,
  ⟨3512397,3802771⟩,
  ⟨3512362,3802740⟩,
  ⟨3512327,3802709⟩,
  ⟨3512291,3802677⟩,
  ⟨3512256,3802646⟩,
  ⟨3512221,3802615⟩
]

theorem screenB577900Block15808_15840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15808 screenB577900Boundary15840 screenB577900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15808 screenB577900Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15840_15872 : List CellEndpoint := [
  ⟨3512186,3802584⟩,
  ⟨3512150,3802552⟩,
  ⟨3512115,3802521⟩,
  ⟨3512080,3802490⟩,
  ⟨3512045,3802459⟩,
  ⟨3512009,3802427⟩,
  ⟨3511974,3802396⟩,
  ⟨3511939,3802365⟩,
  ⟨3511904,3802333⟩,
  ⟨3511868,3802302⟩,
  ⟨3511833,3802271⟩,
  ⟨3511798,3802240⟩,
  ⟨3511763,3802208⟩,
  ⟨3511728,3802177⟩,
  ⟨3511692,3802146⟩,
  ⟨3511657,3802115⟩,
  ⟨3511622,3802083⟩,
  ⟨3511587,3802052⟩,
  ⟨3511551,3802021⟩,
  ⟨3511516,3801990⟩,
  ⟨3511481,3801959⟩,
  ⟨3511446,3801927⟩,
  ⟨3511411,3801896⟩,
  ⟨3511375,3801865⟩,
  ⟨3511340,3801834⟩,
  ⟨3511305,3801802⟩,
  ⟨3511270,3801771⟩,
  ⟨3511235,3801740⟩,
  ⟨3511199,3801709⟩,
  ⟨3511164,3801677⟩,
  ⟨3511129,3801646⟩,
  ⟨3511094,3801615⟩
]

theorem screenB577900Block15840_15872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15840 screenB577900Boundary15872 screenB577900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15840 screenB577900Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15872_15904 : List CellEndpoint := [
  ⟨3511059,3801584⟩,
  ⟨3511023,3801553⟩,
  ⟨3510988,3801521⟩,
  ⟨3510953,3801490⟩,
  ⟨3510918,3801459⟩,
  ⟨3510883,3801428⟩,
  ⟨3510847,3801397⟩,
  ⟨3510812,3801365⟩,
  ⟨3510777,3801334⟩,
  ⟨3510742,3801303⟩,
  ⟨3510707,3801272⟩,
  ⟨3510672,3801241⟩,
  ⟨3510636,3801209⟩,
  ⟨3510601,3801178⟩,
  ⟨3510566,3801147⟩,
  ⟨3510531,3801116⟩,
  ⟨3510496,3801085⟩,
  ⟨3510460,3801053⟩,
  ⟨3510425,3801022⟩,
  ⟨3510390,3800991⟩,
  ⟨3510355,3800960⟩,
  ⟨3510320,3800929⟩,
  ⟨3510285,3800898⟩,
  ⟨3510249,3800866⟩,
  ⟨3510214,3800835⟩,
  ⟨3510179,3800804⟩,
  ⟨3510144,3800773⟩,
  ⟨3510109,3800742⟩,
  ⟨3510074,3800711⟩,
  ⟨3510039,3800679⟩,
  ⟨3510003,3800648⟩,
  ⟨3509968,3800617⟩
]

theorem screenB577900Block15872_15904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15872 screenB577900Boundary15904 screenB577900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15872 screenB577900Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15904_15936 : List CellEndpoint := [
  ⟨3509933,3800586⟩,
  ⟨3509898,3800555⟩,
  ⟨3509863,3800524⟩,
  ⟨3509828,3800492⟩,
  ⟨3509793,3800461⟩,
  ⟨3509757,3800430⟩,
  ⟨3509722,3800399⟩,
  ⟨3509687,3800368⟩,
  ⟨3509652,3800337⟩,
  ⟨3509617,3800305⟩,
  ⟨3509582,3800274⟩,
  ⟨3509547,3800243⟩,
  ⟨3509512,3800212⟩,
  ⟨3509476,3800181⟩,
  ⟨3509441,3800150⟩,
  ⟨3509406,3800119⟩,
  ⟨3509371,3800088⟩,
  ⟨3509336,3800056⟩,
  ⟨3509301,3800025⟩,
  ⟨3509266,3799994⟩,
  ⟨3509231,3799963⟩,
  ⟨3509196,3799932⟩,
  ⟨3509160,3799901⟩,
  ⟨3509125,3799870⟩,
  ⟨3509090,3799839⟩,
  ⟨3509055,3799807⟩,
  ⟨3509020,3799776⟩,
  ⟨3508985,3799745⟩,
  ⟨3508950,3799714⟩,
  ⟨3508915,3799683⟩,
  ⟨3508880,3799652⟩,
  ⟨3508845,3799621⟩
]

theorem screenB577900Block15904_15936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15904 screenB577900Boundary15936 screenB577900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15904 screenB577900Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15936_15968 : List CellEndpoint := [
  ⟨3508809,3799590⟩,
  ⟨3508774,3799559⟩,
  ⟨3508739,3799527⟩,
  ⟨3508704,3799496⟩,
  ⟨3508669,3799465⟩,
  ⟨3508634,3799434⟩,
  ⟨3508599,3799403⟩,
  ⟨3508564,3799372⟩,
  ⟨3508529,3799341⟩,
  ⟨3508494,3799310⟩,
  ⟨3508459,3799279⟩,
  ⟨3508424,3799248⟩,
  ⟨3508389,3799217⟩,
  ⟨3508354,3799185⟩,
  ⟨3508318,3799154⟩,
  ⟨3508283,3799123⟩,
  ⟨3508248,3799092⟩,
  ⟨3508213,3799061⟩,
  ⟨3508178,3799030⟩,
  ⟨3508143,3798999⟩,
  ⟨3508108,3798968⟩,
  ⟨3508073,3798937⟩,
  ⟨3508038,3798906⟩,
  ⟨3508003,3798875⟩,
  ⟨3507968,3798844⟩,
  ⟨3507933,3798813⟩,
  ⟨3507898,3798782⟩,
  ⟨3507863,3798750⟩,
  ⟨3507828,3798719⟩,
  ⟨3507793,3798688⟩,
  ⟨3507758,3798657⟩,
  ⟨3507723,3798626⟩
]

theorem screenB577900Block15936_15968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15936 screenB577900Boundary15968 screenB577900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15936 screenB577900Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15968_16000 : List CellEndpoint := [
  ⟨3507688,3798595⟩,
  ⟨3507653,3798564⟩,
  ⟨3507618,3798533⟩,
  ⟨3507583,3798502⟩,
  ⟨3507548,3798471⟩,
  ⟨3507513,3798440⟩,
  ⟨3507477,3798409⟩,
  ⟨3507442,3798378⟩,
  ⟨3507407,3798347⟩,
  ⟨3507372,3798316⟩,
  ⟨3507337,3798285⟩,
  ⟨3507302,3798254⟩,
  ⟨3507267,3798223⟩,
  ⟨3507232,3798192⟩,
  ⟨3507197,3798161⟩,
  ⟨3507162,3798130⟩,
  ⟨3507127,3798099⟩,
  ⟨3507092,3798068⟩,
  ⟨3507057,3798037⟩,
  ⟨3507022,3798006⟩,
  ⟨3506987,3797975⟩,
  ⟨3506952,3797944⟩,
  ⟨3506917,3797913⟩,
  ⟨3506882,3797882⟩,
  ⟨3506847,3797851⟩,
  ⟨3506812,3797820⟩,
  ⟨3506777,3797789⟩,
  ⟨3506743,3797758⟩,
  ⟨3506708,3797727⟩,
  ⟨3506673,3797696⟩,
  ⟨3506638,3797665⟩,
  ⟨3506603,3797634⟩
]

theorem screenB577900Block15968_16000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15968 screenB577900Boundary16000 screenB577900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15968 screenB577900Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16000_16032 : List CellEndpoint := [
  ⟨3506568,3797603⟩,
  ⟨3506533,3797572⟩,
  ⟨3506498,3797541⟩,
  ⟨3506463,3797510⟩,
  ⟨3506428,3797479⟩,
  ⟨3506393,3797448⟩,
  ⟨3506358,3797417⟩,
  ⟨3506323,3797386⟩,
  ⟨3506288,3797355⟩,
  ⟨3506253,3797324⟩,
  ⟨3506218,3797293⟩,
  ⟨3506183,3797262⟩,
  ⟨3506148,3797231⟩,
  ⟨3506113,3797200⟩,
  ⟨3506078,3797169⟩,
  ⟨3506043,3797138⟩,
  ⟨3506008,3797107⟩,
  ⟨3505973,3797076⟩,
  ⟨3505938,3797045⟩,
  ⟨3505903,3797014⟩,
  ⟨3505868,3796983⟩,
  ⟨3505834,3796952⟩,
  ⟨3505799,3796921⟩,
  ⟨3505764,3796890⟩,
  ⟨3505729,3796859⟩,
  ⟨3505694,3796828⟩,
  ⟨3505659,3796797⟩,
  ⟨3505624,3796766⟩,
  ⟨3505589,3796735⟩,
  ⟨3505554,3796704⟩,
  ⟨3505519,3796673⟩,
  ⟨3505484,3796643⟩
]

theorem screenB577900Block16000_16032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16000 screenB577900Boundary16032 screenB577900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16000 screenB577900Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16032_16064 : List CellEndpoint := [
  ⟨3505449,3796612⟩,
  ⟨3505414,3796581⟩,
  ⟨3505379,3796550⟩,
  ⟨3505344,3796519⟩,
  ⟨3505310,3796488⟩,
  ⟨3505275,3796457⟩,
  ⟨3505240,3796426⟩,
  ⟨3505205,3796395⟩,
  ⟨3505170,3796364⟩,
  ⟨3505135,3796333⟩,
  ⟨3505100,3796302⟩,
  ⟨3505065,3796271⟩,
  ⟨3505030,3796240⟩,
  ⟨3504995,3796210⟩,
  ⟨3504960,3796179⟩,
  ⟨3504926,3796148⟩,
  ⟨3504891,3796117⟩,
  ⟨3504856,3796086⟩,
  ⟨3504821,3796055⟩,
  ⟨3504786,3796024⟩,
  ⟨3504751,3795993⟩,
  ⟨3504716,3795962⟩,
  ⟨3504681,3795931⟩,
  ⟨3504646,3795900⟩,
  ⟨3504612,3795870⟩,
  ⟨3504577,3795839⟩,
  ⟨3504542,3795808⟩,
  ⟨3504507,3795777⟩,
  ⟨3504472,3795746⟩,
  ⟨3504437,3795715⟩,
  ⟨3504402,3795684⟩,
  ⟨3504367,3795653⟩
]

theorem screenB577900Block16032_16064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16032 screenB577900Boundary16064 screenB577900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16032 screenB577900Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16064_16096 : List CellEndpoint := [
  ⟨3504333,3795622⟩,
  ⟨3504298,3795592⟩,
  ⟨3504263,3795561⟩,
  ⟨3504228,3795530⟩,
  ⟨3504193,3795499⟩,
  ⟨3504158,3795468⟩,
  ⟨3504123,3795437⟩,
  ⟨3504089,3795406⟩,
  ⟨3504054,3795375⟩,
  ⟨3504019,3795344⟩,
  ⟨3503984,3795314⟩,
  ⟨3503949,3795283⟩,
  ⟨3503914,3795252⟩,
  ⟨3503879,3795221⟩,
  ⟨3503845,3795190⟩,
  ⟨3503810,3795159⟩,
  ⟨3503775,3795128⟩,
  ⟨3503740,3795098⟩,
  ⟨3503705,3795067⟩,
  ⟨3503670,3795036⟩,
  ⟨3503636,3795005⟩,
  ⟨3503601,3794974⟩,
  ⟨3503566,3794943⟩,
  ⟨3503531,3794912⟩,
  ⟨3503496,3794882⟩,
  ⟨3503461,3794851⟩,
  ⟨3503427,3794820⟩,
  ⟨3503392,3794789⟩,
  ⟨3503357,3794758⟩,
  ⟨3503322,3794727⟩,
  ⟨3503287,3794697⟩,
  ⟨3503252,3794666⟩
]

theorem screenB577900Block16064_16096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16064 screenB577900Boundary16096 screenB577900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16064 screenB577900Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16096_16128 : List CellEndpoint := [
  ⟨3503218,3794635⟩,
  ⟨3503183,3794604⟩,
  ⟨3503148,3794573⟩,
  ⟨3503113,3794542⟩,
  ⟨3503078,3794512⟩,
  ⟨3503044,3794481⟩,
  ⟨3503009,3794450⟩,
  ⟨3502974,3794419⟩,
  ⟨3502939,3794388⟩,
  ⟨3502904,3794358⟩,
  ⟨3502870,3794327⟩,
  ⟨3502835,3794296⟩,
  ⟨3502800,3794265⟩,
  ⟨3502765,3794234⟩,
  ⟨3502730,3794203⟩,
  ⟨3502696,3794173⟩,
  ⟨3502661,3794142⟩,
  ⟨3502626,3794111⟩,
  ⟨3502591,3794080⟩,
  ⟨3502556,3794049⟩,
  ⟨3502522,3794019⟩,
  ⟨3502487,3793988⟩,
  ⟨3502452,3793957⟩,
  ⟨3502417,3793926⟩,
  ⟨3502383,3793895⟩,
  ⟨3502348,3793865⟩,
  ⟨3502313,3793834⟩,
  ⟨3502278,3793803⟩,
  ⟨3502243,3793772⟩,
  ⟨3502209,3793742⟩,
  ⟨3502174,3793711⟩,
  ⟨3502139,3793680⟩
]

theorem screenB577900Block16096_16128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16096 screenB577900Boundary16128 screenB577900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16096 screenB577900Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16128_16160 : List CellEndpoint := [
  ⟨3502104,3793649⟩,
  ⟨3502070,3793618⟩,
  ⟨3502035,3793588⟩,
  ⟨3502000,3793557⟩,
  ⟨3501965,3793526⟩,
  ⟨3501931,3793495⟩,
  ⟨3501896,3793465⟩,
  ⟨3501861,3793434⟩,
  ⟨3501826,3793403⟩,
  ⟨3501792,3793372⟩,
  ⟨3501757,3793342⟩,
  ⟨3501722,3793311⟩,
  ⟨3501687,3793280⟩,
  ⟨3501653,3793249⟩,
  ⟨3501618,3793219⟩,
  ⟨3501583,3793188⟩,
  ⟨3501548,3793157⟩,
  ⟨3501514,3793126⟩,
  ⟨3501479,3793096⟩,
  ⟨3501444,3793065⟩,
  ⟨3501410,3793034⟩,
  ⟨3501375,3793003⟩,
  ⟨3501340,3792973⟩,
  ⟨3501305,3792942⟩,
  ⟨3501271,3792911⟩,
  ⟨3501236,3792880⟩,
  ⟨3501201,3792850⟩,
  ⟨3501166,3792819⟩,
  ⟨3501132,3792788⟩,
  ⟨3501097,3792757⟩,
  ⟨3501062,3792727⟩,
  ⟨3501028,3792696⟩
]

theorem screenB577900Block16128_16160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16128 screenB577900Boundary16160 screenB577900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16128 screenB577900Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16160_16192 : List CellEndpoint := [
  ⟨3500993,3792665⟩,
  ⟨3500958,3792635⟩,
  ⟨3500924,3792604⟩,
  ⟨3500889,3792573⟩,
  ⟨3500854,3792542⟩,
  ⟨3500819,3792512⟩,
  ⟨3500785,3792481⟩,
  ⟨3500750,3792450⟩,
  ⟨3500715,3792420⟩,
  ⟨3500681,3792389⟩,
  ⟨3500646,3792358⟩,
  ⟨3500611,3792327⟩,
  ⟨3500577,3792297⟩,
  ⟨3500542,3792266⟩,
  ⟨3500507,3792235⟩,
  ⟨3500473,3792205⟩,
  ⟨3500438,3792174⟩,
  ⟨3500403,3792143⟩,
  ⟨3500368,3792112⟩,
  ⟨3500334,3792082⟩,
  ⟨3500299,3792051⟩,
  ⟨3500264,3792020⟩,
  ⟨3500230,3791990⟩,
  ⟨3500195,3791959⟩,
  ⟨3500160,3791928⟩,
  ⟨3500126,3791898⟩,
  ⟨3500091,3791867⟩,
  ⟨3500056,3791836⟩,
  ⟨3500022,3791806⟩,
  ⟨3499987,3791775⟩,
  ⟨3499952,3791744⟩,
  ⟨3499918,3791714⟩
]

theorem screenB577900Block16160_16192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16160 screenB577900Boundary16192 screenB577900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16160 screenB577900Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16192_16224 : List CellEndpoint := [
  ⟨3499883,3791683⟩,
  ⟨3499848,3791652⟩,
  ⟨3499814,3791622⟩,
  ⟨3499779,3791591⟩,
  ⟨3499744,3791560⟩,
  ⟨3499710,3791530⟩,
  ⟨3499675,3791499⟩,
  ⟨3499640,3791468⟩,
  ⟨3499606,3791438⟩,
  ⟨3499571,3791407⟩,
  ⟨3499537,3791376⟩,
  ⟨3499502,3791346⟩,
  ⟨3499467,3791315⟩,
  ⟨3499433,3791284⟩,
  ⟨3499398,3791254⟩,
  ⟨3499363,3791223⟩,
  ⟨3499329,3791192⟩,
  ⟨3499294,3791162⟩,
  ⟨3499259,3791131⟩,
  ⟨3499225,3791101⟩,
  ⟨3499190,3791070⟩,
  ⟨3499156,3791039⟩,
  ⟨3499121,3791009⟩,
  ⟨3499086,3790978⟩,
  ⟨3499052,3790947⟩,
  ⟨3499017,3790917⟩,
  ⟨3498982,3790886⟩,
  ⟨3498948,3790855⟩,
  ⟨3498913,3790825⟩,
  ⟨3498879,3790794⟩,
  ⟨3498844,3790764⟩,
  ⟨3498809,3790733⟩
]

theorem screenB577900Block16192_16224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16192 screenB577900Boundary16224 screenB577900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16192 screenB577900Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16224_16256 : List CellEndpoint := [
  ⟨3498775,3790702⟩,
  ⟨3498740,3790672⟩,
  ⟨3498706,3790641⟩,
  ⟨3498671,3790611⟩,
  ⟨3498636,3790580⟩,
  ⟨3498602,3790549⟩,
  ⟨3498567,3790519⟩,
  ⟨3498533,3790488⟩,
  ⟨3498498,3790458⟩,
  ⟨3498463,3790427⟩,
  ⟨3498429,3790396⟩,
  ⟨3498394,3790366⟩,
  ⟨3498360,3790335⟩,
  ⟨3498325,3790305⟩,
  ⟨3498291,3790274⟩,
  ⟨3498256,3790243⟩,
  ⟨3498221,3790213⟩,
  ⟨3498187,3790182⟩,
  ⟨3498152,3790152⟩,
  ⟨3498118,3790121⟩,
  ⟨3498083,3790090⟩,
  ⟨3498049,3790060⟩,
  ⟨3498014,3790029⟩,
  ⟨3497979,3789999⟩,
  ⟨3497945,3789968⟩,
  ⟨3497910,3789938⟩,
  ⟨3497876,3789907⟩,
  ⟨3497841,3789876⟩,
  ⟨3497807,3789846⟩,
  ⟨3497772,3789815⟩,
  ⟨3497737,3789785⟩,
  ⟨3497703,3789754⟩
]

theorem screenB577900Block16224_16256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16224 screenB577900Boundary16256 screenB577900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16224 screenB577900Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16256_16288 : List CellEndpoint := [
  ⟨3497668,3789724⟩,
  ⟨3497634,3789693⟩,
  ⟨3497599,3789662⟩,
  ⟨3497565,3789632⟩,
  ⟨3497530,3789601⟩,
  ⟨3497496,3789571⟩,
  ⟨3497461,3789540⟩,
  ⟨3497427,3789510⟩,
  ⟨3497392,3789479⟩,
  ⟨3497358,3789449⟩,
  ⟨3497323,3789418⟩,
  ⟨3497288,3789387⟩,
  ⟨3497254,3789357⟩,
  ⟨3497219,3789326⟩,
  ⟨3497185,3789296⟩,
  ⟨3497150,3789265⟩,
  ⟨3497116,3789235⟩,
  ⟨3497081,3789204⟩,
  ⟨3497047,3789174⟩,
  ⟨3497012,3789143⟩,
  ⟨3496978,3789113⟩,
  ⟨3496943,3789082⟩,
  ⟨3496909,3789052⟩,
  ⟨3496874,3789021⟩,
  ⟨3496840,3788991⟩,
  ⟨3496805,3788960⟩,
  ⟨3496771,3788929⟩,
  ⟨3496736,3788899⟩,
  ⟨3496702,3788868⟩,
  ⟨3496667,3788838⟩,
  ⟨3496633,3788807⟩,
  ⟨3496598,3788777⟩
]

theorem screenB577900Block16256_16288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16256 screenB577900Boundary16288 screenB577900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16256 screenB577900Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16288_16320 : List CellEndpoint := [
  ⟨3496564,3788746⟩,
  ⟨3496529,3788716⟩,
  ⟨3496495,3788685⟩,
  ⟨3496460,3788655⟩,
  ⟨3496426,3788624⟩,
  ⟨3496391,3788594⟩,
  ⟨3496357,3788563⟩,
  ⟨3496322,3788533⟩,
  ⟨3496288,3788502⟩,
  ⟨3496253,3788472⟩,
  ⟨3496219,3788441⟩,
  ⟨3496184,3788411⟩,
  ⟨3496150,3788380⟩,
  ⟨3496115,3788350⟩,
  ⟨3496081,3788319⟩,
  ⟨3496046,3788289⟩,
  ⟨3496012,3788258⟩,
  ⟨3495977,3788228⟩,
  ⟨3495943,3788197⟩,
  ⟨3495909,3788167⟩,
  ⟨3495874,3788137⟩,
  ⟨3495840,3788106⟩,
  ⟨3495805,3788076⟩,
  ⟨3495771,3788045⟩,
  ⟨3495736,3788015⟩,
  ⟨3495702,3787984⟩,
  ⟨3495667,3787954⟩,
  ⟨3495633,3787923⟩,
  ⟨3495598,3787893⟩,
  ⟨3495564,3787862⟩,
  ⟨3495530,3787832⟩,
  ⟨3495495,3787801⟩
]

theorem screenB577900Block16288_16320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16288 screenB577900Boundary16320 screenB577900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16288 screenB577900Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16320_16352 : List CellEndpoint := [
  ⟨3495461,3787771⟩,
  ⟨3495426,3787740⟩,
  ⟨3495392,3787710⟩,
  ⟨3495357,3787680⟩,
  ⟨3495323,3787649⟩,
  ⟨3495288,3787619⟩,
  ⟨3495254,3787588⟩,
  ⟨3495220,3787558⟩,
  ⟨3495185,3787527⟩,
  ⟨3495151,3787497⟩,
  ⟨3495116,3787466⟩,
  ⟨3495082,3787436⟩,
  ⟨3495047,3787406⟩,
  ⟨3495013,3787375⟩,
  ⟨3494979,3787345⟩,
  ⟨3494944,3787314⟩,
  ⟨3494910,3787284⟩,
  ⟨3494875,3787253⟩,
  ⟨3494841,3787223⟩,
  ⟨3494806,3787193⟩,
  ⟨3494772,3787162⟩,
  ⟨3494738,3787132⟩,
  ⟨3494703,3787101⟩,
  ⟨3494669,3787071⟩,
  ⟨3494634,3787040⟩,
  ⟨3494600,3787010⟩,
  ⟨3494566,3786980⟩,
  ⟨3494531,3786949⟩,
  ⟨3494497,3786919⟩,
  ⟨3494462,3786888⟩,
  ⟨3494428,3786858⟩,
  ⟨3494394,3786828⟩
]

theorem screenB577900Block16320_16352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16320 screenB577900Boundary16352 screenB577900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16320 screenB577900Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows16352_16384 : List CellEndpoint := [
  ⟨3494359,3786797⟩,
  ⟨3494325,3786767⟩,
  ⟨3494290,3786736⟩,
  ⟨3494256,3786706⟩,
  ⟨3494222,3786676⟩,
  ⟨3494187,3786645⟩,
  ⟨3494153,3786615⟩,
  ⟨3494118,3786584⟩,
  ⟨3494084,3786554⟩,
  ⟨3494050,3786524⟩,
  ⟨3494015,3786493⟩,
  ⟨3493981,3786463⟩,
  ⟨3493946,3786432⟩,
  ⟨3493912,3786402⟩,
  ⟨3493878,3786372⟩,
  ⟨3493843,3786341⟩,
  ⟨3493809,3786311⟩,
  ⟨3493775,3786281⟩,
  ⟨3493740,3786250⟩,
  ⟨3493706,3786220⟩,
  ⟨3493672,3786189⟩,
  ⟨3493637,3786159⟩,
  ⟨3493603,3786129⟩,
  ⟨3493568,3786098⟩,
  ⟨3493534,3786068⟩,
  ⟨3493500,3786038⟩,
  ⟨3493465,3786007⟩,
  ⟨3493431,3785977⟩,
  ⟨3493397,3785946⟩,
  ⟨3493362,3785916⟩,
  ⟨3493328,3785886⟩,
  ⟨3493294,3785855⟩
]

theorem screenB577900Block16352_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16352 screenB577900Boundary16384 screenB577900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 16352 screenB577900Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15360_15424 : List CellEndpoint := screenB577900Rows15360_15392++screenB577900Rows15392_15424
theorem screenB577900Block15360_15424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary15424 screenB577900Rows15360_15424 :=
  screenB577900Block15360_15392.append screenB577900Block15392_15424

def screenB577900Rows15424_15488 : List CellEndpoint := screenB577900Rows15424_15456++screenB577900Rows15456_15488
theorem screenB577900Block15424_15488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15424 screenB577900Boundary15488 screenB577900Rows15424_15488 :=
  screenB577900Block15424_15456.append screenB577900Block15456_15488

def screenB577900Rows15360_15488 : List CellEndpoint := screenB577900Rows15360_15424++screenB577900Rows15424_15488
theorem screenB577900Block15360_15488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary15488 screenB577900Rows15360_15488 :=
  screenB577900Block15360_15424.append screenB577900Block15424_15488

def screenB577900Rows15488_15552 : List CellEndpoint := screenB577900Rows15488_15520++screenB577900Rows15520_15552
theorem screenB577900Block15488_15552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15488 screenB577900Boundary15552 screenB577900Rows15488_15552 :=
  screenB577900Block15488_15520.append screenB577900Block15520_15552

def screenB577900Rows15552_15616 : List CellEndpoint := screenB577900Rows15552_15584++screenB577900Rows15584_15616
theorem screenB577900Block15552_15616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15552 screenB577900Boundary15616 screenB577900Rows15552_15616 :=
  screenB577900Block15552_15584.append screenB577900Block15584_15616

def screenB577900Rows15488_15616 : List CellEndpoint := screenB577900Rows15488_15552++screenB577900Rows15552_15616
theorem screenB577900Block15488_15616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15488 screenB577900Boundary15616 screenB577900Rows15488_15616 :=
  screenB577900Block15488_15552.append screenB577900Block15552_15616

def screenB577900Rows15360_15616 : List CellEndpoint := screenB577900Rows15360_15488++screenB577900Rows15488_15616
theorem screenB577900Block15360_15616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary15616 screenB577900Rows15360_15616 :=
  screenB577900Block15360_15488.append screenB577900Block15488_15616

def screenB577900Rows15616_15680 : List CellEndpoint := screenB577900Rows15616_15648++screenB577900Rows15648_15680
theorem screenB577900Block15616_15680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15616 screenB577900Boundary15680 screenB577900Rows15616_15680 :=
  screenB577900Block15616_15648.append screenB577900Block15648_15680

def screenB577900Rows15680_15744 : List CellEndpoint := screenB577900Rows15680_15712++screenB577900Rows15712_15744
theorem screenB577900Block15680_15744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15680 screenB577900Boundary15744 screenB577900Rows15680_15744 :=
  screenB577900Block15680_15712.append screenB577900Block15712_15744

def screenB577900Rows15616_15744 : List CellEndpoint := screenB577900Rows15616_15680++screenB577900Rows15680_15744
theorem screenB577900Block15616_15744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15616 screenB577900Boundary15744 screenB577900Rows15616_15744 :=
  screenB577900Block15616_15680.append screenB577900Block15680_15744

def screenB577900Rows15744_15808 : List CellEndpoint := screenB577900Rows15744_15776++screenB577900Rows15776_15808
theorem screenB577900Block15744_15808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15744 screenB577900Boundary15808 screenB577900Rows15744_15808 :=
  screenB577900Block15744_15776.append screenB577900Block15776_15808

def screenB577900Rows15808_15872 : List CellEndpoint := screenB577900Rows15808_15840++screenB577900Rows15840_15872
theorem screenB577900Block15808_15872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15808 screenB577900Boundary15872 screenB577900Rows15808_15872 :=
  screenB577900Block15808_15840.append screenB577900Block15840_15872

def screenB577900Rows15744_15872 : List CellEndpoint := screenB577900Rows15744_15808++screenB577900Rows15808_15872
theorem screenB577900Block15744_15872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15744 screenB577900Boundary15872 screenB577900Rows15744_15872 :=
  screenB577900Block15744_15808.append screenB577900Block15808_15872

def screenB577900Rows15616_15872 : List CellEndpoint := screenB577900Rows15616_15744++screenB577900Rows15744_15872
theorem screenB577900Block15616_15872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15616 screenB577900Boundary15872 screenB577900Rows15616_15872 :=
  screenB577900Block15616_15744.append screenB577900Block15744_15872

def screenB577900Rows15360_15872 : List CellEndpoint := screenB577900Rows15360_15616++screenB577900Rows15616_15872
theorem screenB577900Block15360_15872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary15872 screenB577900Rows15360_15872 :=
  screenB577900Block15360_15616.append screenB577900Block15616_15872

def screenB577900Rows15872_15936 : List CellEndpoint := screenB577900Rows15872_15904++screenB577900Rows15904_15936
theorem screenB577900Block15872_15936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15872 screenB577900Boundary15936 screenB577900Rows15872_15936 :=
  screenB577900Block15872_15904.append screenB577900Block15904_15936

def screenB577900Rows15936_16000 : List CellEndpoint := screenB577900Rows15936_15968++screenB577900Rows15968_16000
theorem screenB577900Block15936_16000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15936 screenB577900Boundary16000 screenB577900Rows15936_16000 :=
  screenB577900Block15936_15968.append screenB577900Block15968_16000

def screenB577900Rows15872_16000 : List CellEndpoint := screenB577900Rows15872_15936++screenB577900Rows15936_16000
theorem screenB577900Block15872_16000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15872 screenB577900Boundary16000 screenB577900Rows15872_16000 :=
  screenB577900Block15872_15936.append screenB577900Block15936_16000

def screenB577900Rows16000_16064 : List CellEndpoint := screenB577900Rows16000_16032++screenB577900Rows16032_16064
theorem screenB577900Block16000_16064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16000 screenB577900Boundary16064 screenB577900Rows16000_16064 :=
  screenB577900Block16000_16032.append screenB577900Block16032_16064

def screenB577900Rows16064_16128 : List CellEndpoint := screenB577900Rows16064_16096++screenB577900Rows16096_16128
theorem screenB577900Block16064_16128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16064 screenB577900Boundary16128 screenB577900Rows16064_16128 :=
  screenB577900Block16064_16096.append screenB577900Block16096_16128

def screenB577900Rows16000_16128 : List CellEndpoint := screenB577900Rows16000_16064++screenB577900Rows16064_16128
theorem screenB577900Block16000_16128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16000 screenB577900Boundary16128 screenB577900Rows16000_16128 :=
  screenB577900Block16000_16064.append screenB577900Block16064_16128

def screenB577900Rows15872_16128 : List CellEndpoint := screenB577900Rows15872_16000++screenB577900Rows16000_16128
theorem screenB577900Block15872_16128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15872 screenB577900Boundary16128 screenB577900Rows15872_16128 :=
  screenB577900Block15872_16000.append screenB577900Block16000_16128

def screenB577900Rows16128_16192 : List CellEndpoint := screenB577900Rows16128_16160++screenB577900Rows16160_16192
theorem screenB577900Block16128_16192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16128 screenB577900Boundary16192 screenB577900Rows16128_16192 :=
  screenB577900Block16128_16160.append screenB577900Block16160_16192

def screenB577900Rows16192_16256 : List CellEndpoint := screenB577900Rows16192_16224++screenB577900Rows16224_16256
theorem screenB577900Block16192_16256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16192 screenB577900Boundary16256 screenB577900Rows16192_16256 :=
  screenB577900Block16192_16224.append screenB577900Block16224_16256

def screenB577900Rows16128_16256 : List CellEndpoint := screenB577900Rows16128_16192++screenB577900Rows16192_16256
theorem screenB577900Block16128_16256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16128 screenB577900Boundary16256 screenB577900Rows16128_16256 :=
  screenB577900Block16128_16192.append screenB577900Block16192_16256

def screenB577900Rows16256_16320 : List CellEndpoint := screenB577900Rows16256_16288++screenB577900Rows16288_16320
theorem screenB577900Block16256_16320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16256 screenB577900Boundary16320 screenB577900Rows16256_16320 :=
  screenB577900Block16256_16288.append screenB577900Block16288_16320

def screenB577900Rows16320_16384 : List CellEndpoint := screenB577900Rows16320_16352++screenB577900Rows16352_16384
theorem screenB577900Block16320_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16320 screenB577900Boundary16384 screenB577900Rows16320_16384 :=
  screenB577900Block16320_16352.append screenB577900Block16352_16384

def screenB577900Rows16256_16384 : List CellEndpoint := screenB577900Rows16256_16320++screenB577900Rows16320_16384
theorem screenB577900Block16256_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16256 screenB577900Boundary16384 screenB577900Rows16256_16384 :=
  screenB577900Block16256_16320.append screenB577900Block16320_16384

def screenB577900Rows16128_16384 : List CellEndpoint := screenB577900Rows16128_16256++screenB577900Rows16256_16384
theorem screenB577900Block16128_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary16128 screenB577900Boundary16384 screenB577900Rows16128_16384 :=
  screenB577900Block16128_16256.append screenB577900Block16256_16384

def screenB577900Rows15872_16384 : List CellEndpoint := screenB577900Rows15872_16128++screenB577900Rows16128_16384
theorem screenB577900Block15872_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15872 screenB577900Boundary16384 screenB577900Rows15872_16384 :=
  screenB577900Block15872_16128.append screenB577900Block16128_16384

def screenB577900Rows15360_16384 : List CellEndpoint := screenB577900Rows15360_15872++screenB577900Rows15872_16384
theorem screenB577900Block15360_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15360 screenB577900Boundary16384 screenB577900Rows15360_16384 :=
  screenB577900Block15360_15872.append screenB577900Block15872_16384

end V8.RealModel.ScreenGrid
