import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows15360_15392 : List CellEndpoint := [
  ⟨3542991,3829995⟩,
  ⟨3542955,3829963⟩,
  ⟨3542920,3829931⟩,
  ⟨3542884,3829899⟩,
  ⟨3542848,3829867⟩,
  ⟨3542812,3829835⟩,
  ⟨3542776,3829803⟩,
  ⟨3542740,3829771⟩,
  ⟨3542704,3829739⟩,
  ⟨3542668,3829707⟩,
  ⟨3542633,3829675⟩,
  ⟨3542597,3829643⟩,
  ⟨3542561,3829611⟩,
  ⟨3542525,3829579⟩,
  ⟨3542489,3829547⟩,
  ⟨3542453,3829515⟩,
  ⟨3542417,3829483⟩,
  ⟨3542381,3829451⟩,
  ⟨3542346,3829419⟩,
  ⟨3542310,3829387⟩,
  ⟨3542274,3829355⟩,
  ⟨3542238,3829323⟩,
  ⟨3542202,3829291⟩,
  ⟨3542166,3829259⟩,
  ⟨3542130,3829227⟩,
  ⟨3542095,3829195⟩,
  ⟨3542059,3829163⟩,
  ⟨3542023,3829131⟩,
  ⟨3541987,3829099⟩,
  ⟨3541951,3829067⟩,
  ⟨3541915,3829035⟩,
  ⟨3541879,3829003⟩
]

theorem screenA606900Block15360_15392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary15392 screenA606900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15360 screenA606900Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15392_15424 : List CellEndpoint := [
  ⟨3541844,3828971⟩,
  ⟨3541808,3828939⟩,
  ⟨3541772,3828907⟩,
  ⟨3541736,3828875⟩,
  ⟨3541700,3828843⟩,
  ⟨3541664,3828811⟩,
  ⟨3541629,3828779⟩,
  ⟨3541593,3828747⟩,
  ⟨3541557,3828715⟩,
  ⟨3541521,3828683⟩,
  ⟨3541485,3828651⟩,
  ⟨3541449,3828619⟩,
  ⟨3541414,3828587⟩,
  ⟨3541378,3828555⟩,
  ⟨3541342,3828523⟩,
  ⟨3541306,3828491⟩,
  ⟨3541270,3828459⟩,
  ⟨3541235,3828427⟩,
  ⟨3541199,3828395⟩,
  ⟨3541163,3828363⟩,
  ⟨3541127,3828331⟩,
  ⟨3541091,3828300⟩,
  ⟨3541056,3828268⟩,
  ⟨3541020,3828236⟩,
  ⟨3540984,3828204⟩,
  ⟨3540948,3828172⟩,
  ⟨3540912,3828140⟩,
  ⟨3540877,3828108⟩,
  ⟨3540841,3828076⟩,
  ⟨3540805,3828044⟩,
  ⟨3540769,3828012⟩,
  ⟨3540733,3827980⟩
]

theorem screenA606900Block15392_15424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15392 screenA606900Boundary15424 screenA606900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15392 screenA606900Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15424_15456 : List CellEndpoint := [
  ⟨3540698,3827948⟩,
  ⟨3540662,3827916⟩,
  ⟨3540626,3827884⟩,
  ⟨3540590,3827852⟩,
  ⟨3540554,3827821⟩,
  ⟨3540519,3827789⟩,
  ⟨3540483,3827757⟩,
  ⟨3540447,3827725⟩,
  ⟨3540411,3827693⟩,
  ⟨3540376,3827661⟩,
  ⟨3540340,3827629⟩,
  ⟨3540304,3827597⟩,
  ⟨3540268,3827565⟩,
  ⟨3540233,3827533⟩,
  ⟨3540197,3827501⟩,
  ⟨3540161,3827470⟩,
  ⟨3540125,3827438⟩,
  ⟨3540089,3827406⟩,
  ⟨3540054,3827374⟩,
  ⟨3540018,3827342⟩,
  ⟨3539982,3827310⟩,
  ⟨3539946,3827278⟩,
  ⟨3539911,3827246⟩,
  ⟨3539875,3827214⟩,
  ⟨3539839,3827183⟩,
  ⟨3539803,3827151⟩,
  ⟨3539768,3827119⟩,
  ⟨3539732,3827087⟩,
  ⟨3539696,3827055⟩,
  ⟨3539661,3827023⟩,
  ⟨3539625,3826991⟩,
  ⟨3539589,3826959⟩
]

theorem screenA606900Block15424_15456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15424 screenA606900Boundary15456 screenA606900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15424 screenA606900Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15456_15488 : List CellEndpoint := [
  ⟨3539553,3826928⟩,
  ⟨3539518,3826896⟩,
  ⟨3539482,3826864⟩,
  ⟨3539446,3826832⟩,
  ⟨3539410,3826800⟩,
  ⟨3539375,3826768⟩,
  ⟨3539339,3826736⟩,
  ⟨3539303,3826705⟩,
  ⟨3539268,3826673⟩,
  ⟨3539232,3826641⟩,
  ⟨3539196,3826609⟩,
  ⟨3539160,3826577⟩,
  ⟨3539125,3826545⟩,
  ⟨3539089,3826514⟩,
  ⟨3539053,3826482⟩,
  ⟨3539018,3826450⟩,
  ⟨3538982,3826418⟩,
  ⟨3538946,3826386⟩,
  ⟨3538911,3826354⟩,
  ⟨3538875,3826323⟩,
  ⟨3538839,3826291⟩,
  ⟨3538803,3826259⟩,
  ⟨3538768,3826227⟩,
  ⟨3538732,3826195⟩,
  ⟨3538696,3826163⟩,
  ⟨3538661,3826132⟩,
  ⟨3538625,3826100⟩,
  ⟨3538589,3826068⟩,
  ⟨3538554,3826036⟩,
  ⟨3538518,3826004⟩,
  ⟨3538482,3825972⟩,
  ⟨3538447,3825941⟩
]

theorem screenA606900Block15456_15488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15456 screenA606900Boundary15488 screenA606900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15456 screenA606900Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15488_15520 : List CellEndpoint := [
  ⟨3538411,3825909⟩,
  ⟨3538375,3825877⟩,
  ⟨3538340,3825845⟩,
  ⟨3538304,3825813⟩,
  ⟨3538268,3825782⟩,
  ⟨3538233,3825750⟩,
  ⟨3538197,3825718⟩,
  ⟨3538161,3825686⟩,
  ⟨3538126,3825654⟩,
  ⟨3538090,3825623⟩,
  ⟨3538054,3825591⟩,
  ⟨3538019,3825559⟩,
  ⟨3537983,3825527⟩,
  ⟨3537947,3825496⟩,
  ⟨3537912,3825464⟩,
  ⟨3537876,3825432⟩,
  ⟨3537841,3825400⟩,
  ⟨3537805,3825368⟩,
  ⟨3537769,3825337⟩,
  ⟨3537734,3825305⟩,
  ⟨3537698,3825273⟩,
  ⟨3537662,3825241⟩,
  ⟨3537627,3825210⟩,
  ⟨3537591,3825178⟩,
  ⟨3537555,3825146⟩,
  ⟨3537520,3825114⟩,
  ⟨3537484,3825083⟩,
  ⟨3537449,3825051⟩,
  ⟨3537413,3825019⟩,
  ⟨3537377,3824987⟩,
  ⟨3537342,3824956⟩,
  ⟨3537306,3824924⟩
]

theorem screenA606900Block15488_15520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15488 screenA606900Boundary15520 screenA606900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15488 screenA606900Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15520_15552 : List CellEndpoint := [
  ⟨3537271,3824892⟩,
  ⟨3537235,3824860⟩,
  ⟨3537199,3824829⟩,
  ⟨3537164,3824797⟩,
  ⟨3537128,3824765⟩,
  ⟨3537093,3824733⟩,
  ⟨3537057,3824702⟩,
  ⟨3537021,3824670⟩,
  ⟨3536986,3824638⟩,
  ⟨3536950,3824606⟩,
  ⟨3536915,3824575⟩,
  ⟨3536879,3824543⟩,
  ⟨3536843,3824511⟩,
  ⟨3536808,3824479⟩,
  ⟨3536772,3824448⟩,
  ⟨3536737,3824416⟩,
  ⟨3536701,3824384⟩,
  ⟨3536665,3824353⟩,
  ⟨3536630,3824321⟩,
  ⟨3536594,3824289⟩,
  ⟨3536559,3824257⟩,
  ⟨3536523,3824226⟩,
  ⟨3536488,3824194⟩,
  ⟨3536452,3824162⟩,
  ⟨3536416,3824131⟩,
  ⟨3536381,3824099⟩,
  ⟨3536345,3824067⟩,
  ⟨3536310,3824035⟩,
  ⟨3536274,3824004⟩,
  ⟨3536239,3823972⟩,
  ⟨3536203,3823940⟩,
  ⟨3536168,3823909⟩
]

theorem screenA606900Block15520_15552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15520 screenA606900Boundary15552 screenA606900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15520 screenA606900Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15552_15584 : List CellEndpoint := [
  ⟨3536132,3823877⟩,
  ⟨3536096,3823845⟩,
  ⟨3536061,3823814⟩,
  ⟨3536025,3823782⟩,
  ⟨3535990,3823750⟩,
  ⟨3535954,3823719⟩,
  ⟨3535919,3823687⟩,
  ⟨3535883,3823655⟩,
  ⟨3535848,3823624⟩,
  ⟨3535812,3823592⟩,
  ⟨3535777,3823560⟩,
  ⟨3535741,3823528⟩,
  ⟨3535706,3823497⟩,
  ⟨3535670,3823465⟩,
  ⟨3535634,3823433⟩,
  ⟨3535599,3823402⟩,
  ⟨3535563,3823370⟩,
  ⟨3535528,3823338⟩,
  ⟨3535492,3823307⟩,
  ⟨3535457,3823275⟩,
  ⟨3535421,3823244⟩,
  ⟨3535386,3823212⟩,
  ⟨3535350,3823180⟩,
  ⟨3535315,3823149⟩,
  ⟨3535279,3823117⟩,
  ⟨3535244,3823085⟩,
  ⟨3535208,3823054⟩,
  ⟨3535173,3823022⟩,
  ⟨3535137,3822990⟩,
  ⟨3535102,3822959⟩,
  ⟨3535066,3822927⟩,
  ⟨3535031,3822895⟩
]

theorem screenA606900Block15552_15584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15552 screenA606900Boundary15584 screenA606900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15552 screenA606900Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15584_15616 : List CellEndpoint := [
  ⟨3534995,3822864⟩,
  ⟨3534960,3822832⟩,
  ⟨3534924,3822801⟩,
  ⟨3534889,3822769⟩,
  ⟨3534853,3822737⟩,
  ⟨3534818,3822706⟩,
  ⟨3534782,3822674⟩,
  ⟨3534747,3822642⟩,
  ⟨3534711,3822611⟩,
  ⟨3534676,3822579⟩,
  ⟨3534640,3822548⟩,
  ⟨3534605,3822516⟩,
  ⟨3534569,3822484⟩,
  ⟨3534534,3822453⟩,
  ⟨3534498,3822421⟩,
  ⟨3534463,3822389⟩,
  ⟨3534427,3822358⟩,
  ⟨3534392,3822326⟩,
  ⟨3534357,3822295⟩,
  ⟨3534321,3822263⟩,
  ⟨3534286,3822231⟩,
  ⟨3534250,3822200⟩,
  ⟨3534215,3822168⟩,
  ⟨3534179,3822137⟩,
  ⟨3534144,3822105⟩,
  ⟨3534108,3822074⟩,
  ⟨3534073,3822042⟩,
  ⟨3534037,3822010⟩,
  ⟨3534002,3821979⟩,
  ⟨3533966,3821947⟩,
  ⟨3533931,3821916⟩,
  ⟨3533896,3821884⟩
]

theorem screenA606900Block15584_15616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15584 screenA606900Boundary15616 screenA606900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15584 screenA606900Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15616_15648 : List CellEndpoint := [
  ⟨3533860,3821852⟩,
  ⟨3533825,3821821⟩,
  ⟨3533789,3821789⟩,
  ⟨3533754,3821758⟩,
  ⟨3533718,3821726⟩,
  ⟨3533683,3821695⟩,
  ⟨3533647,3821663⟩,
  ⟨3533612,3821631⟩,
  ⟨3533577,3821600⟩,
  ⟨3533541,3821568⟩,
  ⟨3533506,3821537⟩,
  ⟨3533470,3821505⟩,
  ⟨3533435,3821474⟩,
  ⟨3533400,3821442⟩,
  ⟨3533364,3821411⟩,
  ⟨3533329,3821379⟩,
  ⟨3533293,3821347⟩,
  ⟨3533258,3821316⟩,
  ⟨3533222,3821284⟩,
  ⟨3533187,3821253⟩,
  ⟨3533152,3821221⟩,
  ⟨3533116,3821190⟩,
  ⟨3533081,3821158⟩,
  ⟨3533045,3821127⟩,
  ⟨3533010,3821095⟩,
  ⟨3532975,3821064⟩,
  ⟨3532939,3821032⟩,
  ⟨3532904,3821001⟩,
  ⟨3532868,3820969⟩,
  ⟨3532833,3820937⟩,
  ⟨3532798,3820906⟩,
  ⟨3532762,3820874⟩
]

theorem screenA606900Block15616_15648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15616 screenA606900Boundary15648 screenA606900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15616 screenA606900Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15648_15680 : List CellEndpoint := [
  ⟨3532727,3820843⟩,
  ⟨3532691,3820811⟩,
  ⟨3532656,3820780⟩,
  ⟨3532621,3820748⟩,
  ⟨3532585,3820717⟩,
  ⟨3532550,3820685⟩,
  ⟨3532515,3820654⟩,
  ⟨3532479,3820622⟩,
  ⟨3532444,3820591⟩,
  ⟨3532408,3820559⟩,
  ⟨3532373,3820528⟩,
  ⟨3532338,3820496⟩,
  ⟨3532302,3820465⟩,
  ⟨3532267,3820433⟩,
  ⟨3532232,3820402⟩,
  ⟨3532196,3820370⟩,
  ⟨3532161,3820339⟩,
  ⟨3532126,3820307⟩,
  ⟨3532090,3820276⟩,
  ⟨3532055,3820244⟩,
  ⟨3532019,3820213⟩,
  ⟨3531984,3820181⟩,
  ⟨3531949,3820150⟩,
  ⟨3531913,3820118⟩,
  ⟨3531878,3820087⟩,
  ⟨3531843,3820056⟩,
  ⟨3531807,3820024⟩,
  ⟨3531772,3819993⟩,
  ⟨3531737,3819961⟩,
  ⟨3531701,3819930⟩,
  ⟨3531666,3819898⟩,
  ⟨3531631,3819867⟩
]

theorem screenA606900Block15648_15680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15648 screenA606900Boundary15680 screenA606900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15648 screenA606900Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15680_15712 : List CellEndpoint := [
  ⟨3531595,3819835⟩,
  ⟨3531560,3819804⟩,
  ⟨3531525,3819772⟩,
  ⟨3531489,3819741⟩,
  ⟨3531454,3819709⟩,
  ⟨3531419,3819678⟩,
  ⟨3531383,3819647⟩,
  ⟨3531348,3819615⟩,
  ⟨3531313,3819584⟩,
  ⟨3531278,3819552⟩,
  ⟨3531242,3819521⟩,
  ⟨3531207,3819489⟩,
  ⟨3531172,3819458⟩,
  ⟨3531136,3819426⟩,
  ⟨3531101,3819395⟩,
  ⟨3531066,3819364⟩,
  ⟨3531030,3819332⟩,
  ⟨3530995,3819301⟩,
  ⟨3530960,3819269⟩,
  ⟨3530925,3819238⟩,
  ⟨3530889,3819206⟩,
  ⟨3530854,3819175⟩,
  ⟨3530819,3819144⟩,
  ⟨3530783,3819112⟩,
  ⟨3530748,3819081⟩,
  ⟨3530713,3819049⟩,
  ⟨3530678,3819018⟩,
  ⟨3530642,3818986⟩,
  ⟨3530607,3818955⟩,
  ⟨3530572,3818924⟩,
  ⟨3530536,3818892⟩,
  ⟨3530501,3818861⟩
]

theorem screenA606900Block15680_15712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15680 screenA606900Boundary15712 screenA606900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15680 screenA606900Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15712_15744 : List CellEndpoint := [
  ⟨3530466,3818829⟩,
  ⟨3530431,3818798⟩,
  ⟨3530395,3818767⟩,
  ⟨3530360,3818735⟩,
  ⟨3530325,3818704⟩,
  ⟨3530290,3818672⟩,
  ⟨3530254,3818641⟩,
  ⟨3530219,3818610⟩,
  ⟨3530184,3818578⟩,
  ⟨3530148,3818547⟩,
  ⟨3530113,3818515⟩,
  ⟨3530078,3818484⟩,
  ⟨3530043,3818453⟩,
  ⟨3530007,3818421⟩,
  ⟨3529972,3818390⟩,
  ⟨3529937,3818358⟩,
  ⟨3529902,3818327⟩,
  ⟨3529866,3818296⟩,
  ⟨3529831,3818264⟩,
  ⟨3529796,3818233⟩,
  ⟨3529761,3818202⟩,
  ⟨3529726,3818170⟩,
  ⟨3529690,3818139⟩,
  ⟨3529655,3818108⟩,
  ⟨3529620,3818076⟩,
  ⟨3529585,3818045⟩,
  ⟨3529549,3818013⟩,
  ⟨3529514,3817982⟩,
  ⟨3529479,3817951⟩,
  ⟨3529444,3817919⟩,
  ⟨3529408,3817888⟩,
  ⟨3529373,3817857⟩
]

theorem screenA606900Block15712_15744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15712 screenA606900Boundary15744 screenA606900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15712 screenA606900Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15744_15776 : List CellEndpoint := [
  ⟨3529338,3817825⟩,
  ⟨3529303,3817794⟩,
  ⟨3529268,3817763⟩,
  ⟨3529232,3817731⟩,
  ⟨3529197,3817700⟩,
  ⟨3529162,3817669⟩,
  ⟨3529127,3817637⟩,
  ⟨3529092,3817606⟩,
  ⟨3529056,3817575⟩,
  ⟨3529021,3817543⟩,
  ⟨3528986,3817512⟩,
  ⟨3528951,3817481⟩,
  ⟨3528916,3817449⟩,
  ⟨3528880,3817418⟩,
  ⟨3528845,3817387⟩,
  ⟨3528810,3817355⟩,
  ⟨3528775,3817324⟩,
  ⟨3528740,3817293⟩,
  ⟨3528704,3817261⟩,
  ⟨3528669,3817230⟩,
  ⟨3528634,3817199⟩,
  ⟨3528599,3817167⟩,
  ⟨3528564,3817136⟩,
  ⟨3528528,3817105⟩,
  ⟨3528493,3817073⟩,
  ⟨3528458,3817042⟩,
  ⟨3528423,3817011⟩,
  ⟨3528388,3816980⟩,
  ⟨3528353,3816948⟩,
  ⟨3528317,3816917⟩,
  ⟨3528282,3816886⟩,
  ⟨3528247,3816854⟩
]

theorem screenA606900Block15744_15776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15744 screenA606900Boundary15776 screenA606900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15744 screenA606900Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15776_15808 : List CellEndpoint := [
  ⟨3528212,3816823⟩,
  ⟨3528177,3816792⟩,
  ⟨3528142,3816760⟩,
  ⟨3528106,3816729⟩,
  ⟨3528071,3816698⟩,
  ⟨3528036,3816667⟩,
  ⟨3528001,3816635⟩,
  ⟨3527966,3816604⟩,
  ⟨3527931,3816573⟩,
  ⟨3527896,3816541⟩,
  ⟨3527860,3816510⟩,
  ⟨3527825,3816479⟩,
  ⟨3527790,3816448⟩,
  ⟨3527755,3816416⟩,
  ⟨3527720,3816385⟩,
  ⟨3527685,3816354⟩,
  ⟨3527650,3816323⟩,
  ⟨3527614,3816291⟩,
  ⟨3527579,3816260⟩,
  ⟨3527544,3816229⟩,
  ⟨3527509,3816198⟩,
  ⟨3527474,3816166⟩,
  ⟨3527439,3816135⟩,
  ⟨3527404,3816104⟩,
  ⟨3527369,3816073⟩,
  ⟨3527333,3816041⟩,
  ⟨3527298,3816010⟩,
  ⟨3527263,3815979⟩,
  ⟨3527228,3815948⟩,
  ⟨3527193,3815916⟩,
  ⟨3527158,3815885⟩,
  ⟨3527123,3815854⟩
]

theorem screenA606900Block15776_15808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15776 screenA606900Boundary15808 screenA606900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15776 screenA606900Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15808_15840 : List CellEndpoint := [
  ⟨3527088,3815823⟩,
  ⟨3527052,3815791⟩,
  ⟨3527017,3815760⟩,
  ⟨3526982,3815729⟩,
  ⟨3526947,3815698⟩,
  ⟨3526912,3815666⟩,
  ⟨3526877,3815635⟩,
  ⟨3526842,3815604⟩,
  ⟨3526807,3815573⟩,
  ⟨3526772,3815542⟩,
  ⟨3526737,3815510⟩,
  ⟨3526702,3815479⟩,
  ⟨3526666,3815448⟩,
  ⟨3526631,3815417⟩,
  ⟨3526596,3815385⟩,
  ⟨3526561,3815354⟩,
  ⟨3526526,3815323⟩,
  ⟨3526491,3815292⟩,
  ⟨3526456,3815261⟩,
  ⟨3526421,3815229⟩,
  ⟨3526386,3815198⟩,
  ⟨3526351,3815167⟩,
  ⟨3526316,3815136⟩,
  ⟨3526281,3815105⟩,
  ⟨3526246,3815073⟩,
  ⟨3526211,3815042⟩,
  ⟨3526175,3815011⟩,
  ⟨3526140,3814980⟩,
  ⟨3526105,3814949⟩,
  ⟨3526070,3814917⟩,
  ⟨3526035,3814886⟩,
  ⟨3526000,3814855⟩
]

theorem screenA606900Block15808_15840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15808 screenA606900Boundary15840 screenA606900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15808 screenA606900Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15840_15872 : List CellEndpoint := [
  ⟨3525965,3814824⟩,
  ⟨3525930,3814793⟩,
  ⟨3525895,3814762⟩,
  ⟨3525860,3814730⟩,
  ⟨3525825,3814699⟩,
  ⟨3525790,3814668⟩,
  ⟨3525755,3814637⟩,
  ⟨3525720,3814606⟩,
  ⟨3525685,3814575⟩,
  ⟨3525650,3814543⟩,
  ⟨3525615,3814512⟩,
  ⟨3525580,3814481⟩,
  ⟨3525545,3814450⟩,
  ⟨3525510,3814419⟩,
  ⟨3525475,3814388⟩,
  ⟨3525440,3814356⟩,
  ⟨3525404,3814325⟩,
  ⟨3525369,3814294⟩,
  ⟨3525334,3814263⟩,
  ⟨3525299,3814232⟩,
  ⟨3525264,3814201⟩,
  ⟨3525229,3814170⟩,
  ⟨3525194,3814138⟩,
  ⟨3525159,3814107⟩,
  ⟨3525124,3814076⟩,
  ⟨3525089,3814045⟩,
  ⟨3525054,3814014⟩,
  ⟨3525019,3813983⟩,
  ⟨3524984,3813952⟩,
  ⟨3524949,3813920⟩,
  ⟨3524914,3813889⟩,
  ⟨3524879,3813858⟩
]

theorem screenA606900Block15840_15872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15840 screenA606900Boundary15872 screenA606900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15840 screenA606900Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15360_15424 : List CellEndpoint := screenA606900Rows15360_15392++screenA606900Rows15392_15424
theorem screenA606900Block15360_15424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary15424 screenA606900Rows15360_15424 :=
  screenA606900Block15360_15392.append screenA606900Block15392_15424

def screenA606900Rows15424_15488 : List CellEndpoint := screenA606900Rows15424_15456++screenA606900Rows15456_15488
theorem screenA606900Block15424_15488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15424 screenA606900Boundary15488 screenA606900Rows15424_15488 :=
  screenA606900Block15424_15456.append screenA606900Block15456_15488

def screenA606900Rows15360_15488 : List CellEndpoint := screenA606900Rows15360_15424++screenA606900Rows15424_15488
theorem screenA606900Block15360_15488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary15488 screenA606900Rows15360_15488 :=
  screenA606900Block15360_15424.append screenA606900Block15424_15488

def screenA606900Rows15488_15552 : List CellEndpoint := screenA606900Rows15488_15520++screenA606900Rows15520_15552
theorem screenA606900Block15488_15552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15488 screenA606900Boundary15552 screenA606900Rows15488_15552 :=
  screenA606900Block15488_15520.append screenA606900Block15520_15552

def screenA606900Rows15552_15616 : List CellEndpoint := screenA606900Rows15552_15584++screenA606900Rows15584_15616
theorem screenA606900Block15552_15616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15552 screenA606900Boundary15616 screenA606900Rows15552_15616 :=
  screenA606900Block15552_15584.append screenA606900Block15584_15616

def screenA606900Rows15488_15616 : List CellEndpoint := screenA606900Rows15488_15552++screenA606900Rows15552_15616
theorem screenA606900Block15488_15616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15488 screenA606900Boundary15616 screenA606900Rows15488_15616 :=
  screenA606900Block15488_15552.append screenA606900Block15552_15616

def screenA606900Rows15360_15616 : List CellEndpoint := screenA606900Rows15360_15488++screenA606900Rows15488_15616
theorem screenA606900Block15360_15616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary15616 screenA606900Rows15360_15616 :=
  screenA606900Block15360_15488.append screenA606900Block15488_15616

def screenA606900Rows15616_15680 : List CellEndpoint := screenA606900Rows15616_15648++screenA606900Rows15648_15680
theorem screenA606900Block15616_15680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15616 screenA606900Boundary15680 screenA606900Rows15616_15680 :=
  screenA606900Block15616_15648.append screenA606900Block15648_15680

def screenA606900Rows15680_15744 : List CellEndpoint := screenA606900Rows15680_15712++screenA606900Rows15712_15744
theorem screenA606900Block15680_15744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15680 screenA606900Boundary15744 screenA606900Rows15680_15744 :=
  screenA606900Block15680_15712.append screenA606900Block15712_15744

def screenA606900Rows15616_15744 : List CellEndpoint := screenA606900Rows15616_15680++screenA606900Rows15680_15744
theorem screenA606900Block15616_15744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15616 screenA606900Boundary15744 screenA606900Rows15616_15744 :=
  screenA606900Block15616_15680.append screenA606900Block15680_15744

def screenA606900Rows15744_15808 : List CellEndpoint := screenA606900Rows15744_15776++screenA606900Rows15776_15808
theorem screenA606900Block15744_15808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15744 screenA606900Boundary15808 screenA606900Rows15744_15808 :=
  screenA606900Block15744_15776.append screenA606900Block15776_15808

def screenA606900Rows15808_15872 : List CellEndpoint := screenA606900Rows15808_15840++screenA606900Rows15840_15872
theorem screenA606900Block15808_15872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15808 screenA606900Boundary15872 screenA606900Rows15808_15872 :=
  screenA606900Block15808_15840.append screenA606900Block15840_15872

def screenA606900Rows15744_15872 : List CellEndpoint := screenA606900Rows15744_15808++screenA606900Rows15808_15872
theorem screenA606900Block15744_15872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15744 screenA606900Boundary15872 screenA606900Rows15744_15872 :=
  screenA606900Block15744_15808.append screenA606900Block15808_15872

def screenA606900Rows15616_15872 : List CellEndpoint := screenA606900Rows15616_15744++screenA606900Rows15744_15872
theorem screenA606900Block15616_15872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15616 screenA606900Boundary15872 screenA606900Rows15616_15872 :=
  screenA606900Block15616_15744.append screenA606900Block15744_15872

def screenA606900Rows15360_15872 : List CellEndpoint := screenA606900Rows15360_15616++screenA606900Rows15616_15872
theorem screenA606900Block15360_15872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary15872 screenA606900Rows15360_15872 :=
  screenA606900Block15360_15616.append screenA606900Block15616_15872

end V8.RealModel.ScreenGrid
