import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows15360_15392 : List CellEndpoint := [
  ⟨3539640,3827005⟩,
  ⟨3539604,3826973⟩,
  ⟨3539568,3826941⟩,
  ⟨3539532,3826909⟩,
  ⟨3539496,3826877⟩,
  ⟨3539460,3826845⟩,
  ⟨3539424,3826813⟩,
  ⟨3539389,3826781⟩,
  ⟨3539353,3826749⟩,
  ⟨3539317,3826717⟩,
  ⟨3539281,3826685⟩,
  ⟨3539245,3826653⟩,
  ⟨3539209,3826621⟩,
  ⟨3539173,3826589⟩,
  ⟨3539137,3826557⟩,
  ⟨3539101,3826524⟩,
  ⟨3539065,3826492⟩,
  ⟨3539029,3826460⟩,
  ⟨3538993,3826428⟩,
  ⟨3538957,3826396⟩,
  ⟨3538922,3826364⟩,
  ⟨3538886,3826332⟩,
  ⟨3538850,3826300⟩,
  ⟨3538814,3826268⟩,
  ⟨3538778,3826236⟩,
  ⟨3538742,3826204⟩,
  ⟨3538706,3826172⟩,
  ⟨3538670,3826140⟩,
  ⟨3538634,3826108⟩,
  ⟨3538598,3826076⟩,
  ⟨3538562,3826044⟩,
  ⟨3538527,3826012⟩
]

theorem screenB599700Block15360_15392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary15392 screenB599700Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15360 screenB599700Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15392_15424 : List CellEndpoint := [
  ⟨3538491,3825980⟩,
  ⟨3538455,3825948⟩,
  ⟨3538419,3825916⟩,
  ⟨3538383,3825884⟩,
  ⟨3538347,3825852⟩,
  ⟨3538311,3825820⟩,
  ⟨3538275,3825788⟩,
  ⟨3538240,3825756⟩,
  ⟨3538204,3825724⟩,
  ⟨3538168,3825692⟩,
  ⟨3538132,3825660⟩,
  ⟨3538096,3825628⟩,
  ⟨3538060,3825596⟩,
  ⟨3538024,3825564⟩,
  ⟨3537988,3825532⟩,
  ⟨3537953,3825500⟩,
  ⟨3537917,3825468⟩,
  ⟨3537881,3825436⟩,
  ⟨3537845,3825404⟩,
  ⟨3537809,3825372⟩,
  ⟨3537773,3825340⟩,
  ⟨3537737,3825308⟩,
  ⟨3537702,3825277⟩,
  ⟨3537666,3825245⟩,
  ⟨3537630,3825213⟩,
  ⟨3537594,3825181⟩,
  ⟨3537558,3825149⟩,
  ⟨3537522,3825117⟩,
  ⟨3537487,3825085⟩,
  ⟨3537451,3825053⟩,
  ⟨3537415,3825021⟩,
  ⟨3537379,3824989⟩
]

theorem screenB599700Block15392_15424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15392 screenB599700Boundary15424 screenB599700Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15392 screenB599700Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15424_15456 : List CellEndpoint := [
  ⟨3537343,3824957⟩,
  ⟨3537307,3824925⟩,
  ⟨3537272,3824893⟩,
  ⟨3537236,3824861⟩,
  ⟨3537200,3824829⟩,
  ⟨3537164,3824797⟩,
  ⟨3537128,3824765⟩,
  ⟨3537092,3824733⟩,
  ⟨3537057,3824701⟩,
  ⟨3537021,3824670⟩,
  ⟨3536985,3824638⟩,
  ⟨3536949,3824606⟩,
  ⟨3536913,3824574⟩,
  ⟨3536878,3824542⟩,
  ⟨3536842,3824510⟩,
  ⟨3536806,3824478⟩,
  ⟨3536770,3824446⟩,
  ⟨3536734,3824414⟩,
  ⟨3536699,3824382⟩,
  ⟨3536663,3824350⟩,
  ⟨3536627,3824318⟩,
  ⟨3536591,3824287⟩,
  ⟨3536555,3824255⟩,
  ⟨3536520,3824223⟩,
  ⟨3536484,3824191⟩,
  ⟨3536448,3824159⟩,
  ⟨3536412,3824127⟩,
  ⟨3536376,3824095⟩,
  ⟨3536341,3824063⟩,
  ⟨3536305,3824031⟩,
  ⟨3536269,3823999⟩,
  ⟨3536233,3823968⟩
]

theorem screenB599700Block15424_15456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15424 screenB599700Boundary15456 screenB599700Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15424 screenB599700Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15456_15488 : List CellEndpoint := [
  ⟨3536198,3823936⟩,
  ⟨3536162,3823904⟩,
  ⟨3536126,3823872⟩,
  ⟨3536090,3823840⟩,
  ⟨3536055,3823808⟩,
  ⟨3536019,3823776⟩,
  ⟨3535983,3823744⟩,
  ⟨3535947,3823712⟩,
  ⟨3535911,3823681⟩,
  ⟨3535876,3823649⟩,
  ⟨3535840,3823617⟩,
  ⟨3535804,3823585⟩,
  ⟨3535768,3823553⟩,
  ⟨3535733,3823521⟩,
  ⟨3535697,3823489⟩,
  ⟨3535661,3823458⟩,
  ⟨3535625,3823426⟩,
  ⟨3535590,3823394⟩,
  ⟨3535554,3823362⟩,
  ⟨3535518,3823330⟩,
  ⟨3535483,3823298⟩,
  ⟨3535447,3823266⟩,
  ⟨3535411,3823235⟩,
  ⟨3535375,3823203⟩,
  ⟨3535340,3823171⟩,
  ⟨3535304,3823139⟩,
  ⟨3535268,3823107⟩,
  ⟨3535232,3823075⟩,
  ⟨3535197,3823044⟩,
  ⟨3535161,3823012⟩,
  ⟨3535125,3822980⟩,
  ⟨3535090,3822948⟩
]

theorem screenB599700Block15456_15488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15456 screenB599700Boundary15488 screenB599700Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15456 screenB599700Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15488_15520 : List CellEndpoint := [
  ⟨3535054,3822916⟩,
  ⟨3535018,3822884⟩,
  ⟨3534982,3822853⟩,
  ⟨3534947,3822821⟩,
  ⟨3534911,3822789⟩,
  ⟨3534875,3822757⟩,
  ⟨3534840,3822725⟩,
  ⟨3534804,3822693⟩,
  ⟨3534768,3822662⟩,
  ⟨3534732,3822630⟩,
  ⟨3534697,3822598⟩,
  ⟨3534661,3822566⟩,
  ⟨3534625,3822534⟩,
  ⟨3534590,3822503⟩,
  ⟨3534554,3822471⟩,
  ⟨3534518,3822439⟩,
  ⟨3534483,3822407⟩,
  ⟨3534447,3822375⟩,
  ⟨3534411,3822344⟩,
  ⟨3534375,3822312⟩,
  ⟨3534340,3822280⟩,
  ⟨3534304,3822248⟩,
  ⟨3534268,3822216⟩,
  ⟨3534233,3822185⟩,
  ⟨3534197,3822153⟩,
  ⟨3534161,3822121⟩,
  ⟨3534126,3822089⟩,
  ⟨3534090,3822057⟩,
  ⟨3534054,3822026⟩,
  ⟨3534019,3821994⟩,
  ⟨3533983,3821962⟩,
  ⟨3533947,3821930⟩
]

theorem screenB599700Block15488_15520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15488 screenB599700Boundary15520 screenB599700Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15488 screenB599700Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15520_15552 : List CellEndpoint := [
  ⟨3533912,3821899⟩,
  ⟨3533876,3821867⟩,
  ⟨3533840,3821835⟩,
  ⟨3533805,3821803⟩,
  ⟨3533769,3821772⟩,
  ⟨3533733,3821740⟩,
  ⟨3533698,3821708⟩,
  ⟨3533662,3821676⟩,
  ⟨3533626,3821644⟩,
  ⟨3533591,3821613⟩,
  ⟨3533555,3821581⟩,
  ⟨3533520,3821549⟩,
  ⟨3533484,3821517⟩,
  ⟨3533448,3821486⟩,
  ⟨3533413,3821454⟩,
  ⟨3533377,3821422⟩,
  ⟨3533341,3821390⟩,
  ⟨3533306,3821359⟩,
  ⟨3533270,3821327⟩,
  ⟨3533234,3821295⟩,
  ⟨3533199,3821264⟩,
  ⟨3533163,3821232⟩,
  ⟨3533128,3821200⟩,
  ⟨3533092,3821168⟩,
  ⟨3533056,3821137⟩,
  ⟨3533021,3821105⟩,
  ⟨3532985,3821073⟩,
  ⟨3532949,3821041⟩,
  ⟨3532914,3821010⟩,
  ⟨3532878,3820978⟩,
  ⟨3532843,3820946⟩,
  ⟨3532807,3820915⟩
]

theorem screenB599700Block15520_15552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15520 screenB599700Boundary15552 screenB599700Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15520 screenB599700Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15552_15584 : List CellEndpoint := [
  ⟨3532771,3820883⟩,
  ⟨3532736,3820851⟩,
  ⟨3532700,3820819⟩,
  ⟨3532665,3820788⟩,
  ⟨3532629,3820756⟩,
  ⟨3532593,3820724⟩,
  ⟨3532558,3820693⟩,
  ⟨3532522,3820661⟩,
  ⟨3532487,3820629⟩,
  ⟨3532451,3820597⟩,
  ⟨3532415,3820566⟩,
  ⟨3532380,3820534⟩,
  ⟨3532344,3820502⟩,
  ⟨3532309,3820471⟩,
  ⟨3532273,3820439⟩,
  ⟨3532238,3820407⟩,
  ⟨3532202,3820376⟩,
  ⟨3532166,3820344⟩,
  ⟨3532131,3820312⟩,
  ⟨3532095,3820281⟩,
  ⟨3532060,3820249⟩,
  ⟨3532024,3820217⟩,
  ⟨3531989,3820186⟩,
  ⟨3531953,3820154⟩,
  ⟨3531917,3820122⟩,
  ⟨3531882,3820091⟩,
  ⟨3531846,3820059⟩,
  ⟨3531811,3820027⟩,
  ⟨3531775,3819996⟩,
  ⟨3531740,3819964⟩,
  ⟨3531704,3819932⟩,
  ⟨3531669,3819901⟩
]

theorem screenB599700Block15552_15584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15552 screenB599700Boundary15584 screenB599700Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15552 screenB599700Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15584_15616 : List CellEndpoint := [
  ⟨3531633,3819869⟩,
  ⟨3531598,3819837⟩,
  ⟨3531562,3819806⟩,
  ⟨3531526,3819774⟩,
  ⟨3531491,3819742⟩,
  ⟨3531455,3819711⟩,
  ⟨3531420,3819679⟩,
  ⟨3531384,3819647⟩,
  ⟨3531349,3819616⟩,
  ⟨3531313,3819584⟩,
  ⟨3531278,3819552⟩,
  ⟨3531242,3819521⟩,
  ⟨3531207,3819489⟩,
  ⟨3531171,3819458⟩,
  ⟨3531136,3819426⟩,
  ⟨3531100,3819394⟩,
  ⟨3531065,3819363⟩,
  ⟨3531029,3819331⟩,
  ⟨3530994,3819299⟩,
  ⟨3530958,3819268⟩,
  ⟨3530923,3819236⟩,
  ⟨3530887,3819205⟩,
  ⟨3530852,3819173⟩,
  ⟨3530816,3819141⟩,
  ⟨3530781,3819110⟩,
  ⟨3530745,3819078⟩,
  ⟨3530710,3819047⟩,
  ⟨3530674,3819015⟩,
  ⟨3530639,3818983⟩,
  ⟨3530603,3818952⟩,
  ⟨3530568,3818920⟩,
  ⟨3530532,3818888⟩
]

theorem screenB599700Block15584_15616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15584 screenB599700Boundary15616 screenB599700Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15584 screenB599700Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15616_15648 : List CellEndpoint := [
  ⟨3530497,3818857⟩,
  ⟨3530461,3818825⟩,
  ⟨3530426,3818794⟩,
  ⟨3530390,3818762⟩,
  ⟨3530355,3818731⟩,
  ⟨3530319,3818699⟩,
  ⟨3530284,3818667⟩,
  ⟨3530248,3818636⟩,
  ⟨3530213,3818604⟩,
  ⟨3530177,3818573⟩,
  ⟨3530142,3818541⟩,
  ⟨3530106,3818509⟩,
  ⟨3530071,3818478⟩,
  ⟨3530035,3818446⟩,
  ⟨3530000,3818415⟩,
  ⟨3529964,3818383⟩,
  ⟨3529929,3818352⟩,
  ⟨3529893,3818320⟩,
  ⟨3529858,3818288⟩,
  ⟨3529823,3818257⟩,
  ⟨3529787,3818225⟩,
  ⟨3529752,3818194⟩,
  ⟨3529716,3818162⟩,
  ⟨3529681,3818131⟩,
  ⟨3529645,3818099⟩,
  ⟨3529610,3818067⟩,
  ⟨3529574,3818036⟩,
  ⟨3529539,3818004⟩,
  ⟨3529504,3817973⟩,
  ⟨3529468,3817941⟩,
  ⟨3529433,3817910⟩,
  ⟨3529397,3817878⟩
]

theorem screenB599700Block15616_15648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15616 screenB599700Boundary15648 screenB599700Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15616 screenB599700Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15648_15680 : List CellEndpoint := [
  ⟨3529362,3817847⟩,
  ⟨3529326,3817815⟩,
  ⟨3529291,3817784⟩,
  ⟨3529256,3817752⟩,
  ⟨3529220,3817721⟩,
  ⟨3529185,3817689⟩,
  ⟨3529149,3817657⟩,
  ⟨3529114,3817626⟩,
  ⟨3529078,3817594⟩,
  ⟨3529043,3817563⟩,
  ⟨3529008,3817531⟩,
  ⟨3528972,3817500⟩,
  ⟨3528937,3817468⟩,
  ⟨3528901,3817437⟩,
  ⟨3528866,3817405⟩,
  ⟨3528831,3817374⟩,
  ⟨3528795,3817342⟩,
  ⟨3528760,3817311⟩,
  ⟨3528724,3817279⟩,
  ⟨3528689,3817248⟩,
  ⟨3528653,3817216⟩,
  ⟨3528618,3817185⟩,
  ⟨3528583,3817153⟩,
  ⟨3528547,3817122⟩,
  ⟨3528512,3817090⟩,
  ⟨3528477,3817059⟩,
  ⟨3528441,3817027⟩,
  ⟨3528406,3816996⟩,
  ⟨3528370,3816964⟩,
  ⟨3528335,3816933⟩,
  ⟨3528300,3816901⟩,
  ⟨3528264,3816870⟩
]

theorem screenB599700Block15648_15680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15648 screenB599700Boundary15680 screenB599700Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15648 screenB599700Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15680_15712 : List CellEndpoint := [
  ⟨3528229,3816838⟩,
  ⟨3528193,3816807⟩,
  ⟨3528158,3816775⟩,
  ⟨3528123,3816744⟩,
  ⟨3528087,3816712⟩,
  ⟨3528052,3816681⟩,
  ⟨3528017,3816649⟩,
  ⟨3527981,3816618⟩,
  ⟨3527946,3816586⟩,
  ⟨3527910,3816555⟩,
  ⟨3527875,3816524⟩,
  ⟨3527840,3816492⟩,
  ⟨3527804,3816461⟩,
  ⟨3527769,3816429⟩,
  ⟨3527734,3816398⟩,
  ⟨3527698,3816366⟩,
  ⟨3527663,3816335⟩,
  ⟨3527628,3816303⟩,
  ⟨3527592,3816272⟩,
  ⟨3527557,3816240⟩,
  ⟨3527522,3816209⟩,
  ⟨3527486,3816177⟩,
  ⟨3527451,3816146⟩,
  ⟨3527416,3816115⟩,
  ⟨3527380,3816083⟩,
  ⟨3527345,3816052⟩,
  ⟨3527310,3816020⟩,
  ⟨3527274,3815989⟩,
  ⟨3527239,3815957⟩,
  ⟨3527204,3815926⟩,
  ⟨3527168,3815895⟩,
  ⟨3527133,3815863⟩
]

theorem screenB599700Block15680_15712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15680 screenB599700Boundary15712 screenB599700Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15680 screenB599700Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15712_15744 : List CellEndpoint := [
  ⟨3527098,3815832⟩,
  ⟨3527062,3815800⟩,
  ⟨3527027,3815769⟩,
  ⟨3526992,3815737⟩,
  ⟨3526956,3815706⟩,
  ⟨3526921,3815675⟩,
  ⟨3526886,3815643⟩,
  ⟨3526850,3815612⟩,
  ⟨3526815,3815580⟩,
  ⟨3526780,3815549⟩,
  ⟨3526745,3815518⟩,
  ⟨3526709,3815486⟩,
  ⟨3526674,3815455⟩,
  ⟨3526639,3815423⟩,
  ⟨3526603,3815392⟩,
  ⟨3526568,3815360⟩,
  ⟨3526533,3815329⟩,
  ⟨3526497,3815298⟩,
  ⟨3526462,3815266⟩,
  ⟨3526427,3815235⟩,
  ⟨3526392,3815204⟩,
  ⟨3526356,3815172⟩,
  ⟨3526321,3815141⟩,
  ⟨3526286,3815109⟩,
  ⟨3526250,3815078⟩,
  ⟨3526215,3815047⟩,
  ⟨3526180,3815015⟩,
  ⟨3526145,3814984⟩,
  ⟨3526109,3814952⟩,
  ⟨3526074,3814921⟩,
  ⟨3526039,3814890⟩,
  ⟨3526004,3814858⟩
]

theorem screenB599700Block15712_15744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15712 screenB599700Boundary15744 screenB599700Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15712 screenB599700Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15744_15776 : List CellEndpoint := [
  ⟨3525968,3814827⟩,
  ⟨3525933,3814796⟩,
  ⟨3525898,3814764⟩,
  ⟨3525862,3814733⟩,
  ⟨3525827,3814701⟩,
  ⟨3525792,3814670⟩,
  ⟨3525757,3814639⟩,
  ⟨3525721,3814607⟩,
  ⟨3525686,3814576⟩,
  ⟨3525651,3814545⟩,
  ⟨3525616,3814513⟩,
  ⟨3525580,3814482⟩,
  ⟨3525545,3814451⟩,
  ⟨3525510,3814419⟩,
  ⟨3525475,3814388⟩,
  ⟨3525439,3814357⟩,
  ⟨3525404,3814325⟩,
  ⟨3525369,3814294⟩,
  ⟨3525334,3814263⟩,
  ⟨3525299,3814231⟩,
  ⟨3525263,3814200⟩,
  ⟨3525228,3814169⟩,
  ⟨3525193,3814137⟩,
  ⟨3525158,3814106⟩,
  ⟨3525122,3814075⟩,
  ⟨3525087,3814043⟩,
  ⟨3525052,3814012⟩,
  ⟨3525017,3813981⟩,
  ⟨3524982,3813949⟩,
  ⟨3524946,3813918⟩,
  ⟨3524911,3813887⟩,
  ⟨3524876,3813855⟩
]

theorem screenB599700Block15744_15776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15744 screenB599700Boundary15776 screenB599700Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15744 screenB599700Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15776_15808 : List CellEndpoint := [
  ⟨3524841,3813824⟩,
  ⟨3524805,3813793⟩,
  ⟨3524770,3813761⟩,
  ⟨3524735,3813730⟩,
  ⟨3524700,3813699⟩,
  ⟨3524665,3813667⟩,
  ⟨3524629,3813636⟩,
  ⟨3524594,3813605⟩,
  ⟨3524559,3813574⟩,
  ⟨3524524,3813542⟩,
  ⟨3524489,3813511⟩,
  ⟨3524453,3813480⟩,
  ⟨3524418,3813448⟩,
  ⟨3524383,3813417⟩,
  ⟨3524348,3813386⟩,
  ⟨3524313,3813354⟩,
  ⟨3524278,3813323⟩,
  ⟨3524242,3813292⟩,
  ⟨3524207,3813261⟩,
  ⟨3524172,3813229⟩,
  ⟨3524137,3813198⟩,
  ⟨3524102,3813167⟩,
  ⟨3524066,3813135⟩,
  ⟨3524031,3813104⟩,
  ⟨3523996,3813073⟩,
  ⟨3523961,3813042⟩,
  ⟨3523926,3813010⟩,
  ⟨3523891,3812979⟩,
  ⟨3523855,3812948⟩,
  ⟨3523820,3812917⟩,
  ⟨3523785,3812885⟩,
  ⟨3523750,3812854⟩
]

theorem screenB599700Block15776_15808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15776 screenB599700Boundary15808 screenB599700Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15776 screenB599700Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15808_15840 : List CellEndpoint := [
  ⟨3523715,3812823⟩,
  ⟨3523680,3812792⟩,
  ⟨3523645,3812760⟩,
  ⟨3523609,3812729⟩,
  ⟨3523574,3812698⟩,
  ⟨3523539,3812667⟩,
  ⟨3523504,3812635⟩,
  ⟨3523469,3812604⟩,
  ⟨3523434,3812573⟩,
  ⟨3523399,3812542⟩,
  ⟨3523363,3812510⟩,
  ⟨3523328,3812479⟩,
  ⟨3523293,3812448⟩,
  ⟨3523258,3812417⟩,
  ⟨3523223,3812385⟩,
  ⟨3523188,3812354⟩,
  ⟨3523153,3812323⟩,
  ⟨3523117,3812292⟩,
  ⟨3523082,3812260⟩,
  ⟨3523047,3812229⟩,
  ⟨3523012,3812198⟩,
  ⟨3522977,3812167⟩,
  ⟨3522942,3812136⟩,
  ⟨3522907,3812104⟩,
  ⟨3522872,3812073⟩,
  ⟨3522836,3812042⟩,
  ⟨3522801,3812011⟩,
  ⟨3522766,3811979⟩,
  ⟨3522731,3811948⟩,
  ⟨3522696,3811917⟩,
  ⟨3522661,3811886⟩,
  ⟨3522626,3811855⟩
]

theorem screenB599700Block15808_15840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15808 screenB599700Boundary15840 screenB599700Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15808 screenB599700Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15840_15872 : List CellEndpoint := [
  ⟨3522591,3811823⟩,
  ⟨3522556,3811792⟩,
  ⟨3522521,3811761⟩,
  ⟨3522485,3811730⟩,
  ⟨3522450,3811699⟩,
  ⟨3522415,3811667⟩,
  ⟨3522380,3811636⟩,
  ⟨3522345,3811605⟩,
  ⟨3522310,3811574⟩,
  ⟨3522275,3811543⟩,
  ⟨3522240,3811511⟩,
  ⟨3522205,3811480⟩,
  ⟨3522170,3811449⟩,
  ⟨3522135,3811418⟩,
  ⟨3522099,3811387⟩,
  ⟨3522064,3811356⟩,
  ⟨3522029,3811324⟩,
  ⟨3521994,3811293⟩,
  ⟨3521959,3811262⟩,
  ⟨3521924,3811231⟩,
  ⟨3521889,3811200⟩,
  ⟨3521854,3811169⟩,
  ⟨3521819,3811137⟩,
  ⟨3521784,3811106⟩,
  ⟨3521749,3811075⟩,
  ⟨3521714,3811044⟩,
  ⟨3521679,3811013⟩,
  ⟨3521644,3810982⟩,
  ⟨3521609,3810950⟩,
  ⟨3521574,3810919⟩,
  ⟨3521538,3810888⟩,
  ⟨3521503,3810857⟩
]

theorem screenB599700Block15840_15872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15840 screenB599700Boundary15872 screenB599700Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15840 screenB599700Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15872_15904 : List CellEndpoint := [
  ⟨3521468,3810826⟩,
  ⟨3521433,3810795⟩,
  ⟨3521398,3810764⟩,
  ⟨3521363,3810732⟩,
  ⟨3521328,3810701⟩,
  ⟨3521293,3810670⟩,
  ⟨3521258,3810639⟩,
  ⟨3521223,3810608⟩,
  ⟨3521188,3810577⟩,
  ⟨3521153,3810546⟩,
  ⟨3521118,3810514⟩,
  ⟨3521083,3810483⟩,
  ⟨3521048,3810452⟩,
  ⟨3521013,3810421⟩,
  ⟨3520978,3810390⟩,
  ⟨3520943,3810359⟩,
  ⟨3520908,3810328⟩,
  ⟨3520873,3810297⟩,
  ⟨3520838,3810265⟩,
  ⟨3520803,3810234⟩,
  ⟨3520768,3810203⟩,
  ⟨3520733,3810172⟩,
  ⟨3520698,3810141⟩,
  ⟨3520663,3810110⟩,
  ⟨3520628,3810079⟩,
  ⟨3520593,3810048⟩,
  ⟨3520558,3810017⟩,
  ⟨3520523,3809985⟩,
  ⟨3520488,3809954⟩,
  ⟨3520453,3809923⟩,
  ⟨3520418,3809892⟩,
  ⟨3520383,3809861⟩
]

theorem screenB599700Block15872_15904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15872 screenB599700Boundary15904 screenB599700Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15872 screenB599700Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15904_15936 : List CellEndpoint := [
  ⟨3520348,3809830⟩,
  ⟨3520313,3809799⟩,
  ⟨3520278,3809768⟩,
  ⟨3520243,3809737⟩,
  ⟨3520208,3809706⟩,
  ⟨3520173,3809675⟩,
  ⟨3520138,3809643⟩,
  ⟨3520103,3809612⟩,
  ⟨3520068,3809581⟩,
  ⟨3520033,3809550⟩,
  ⟨3519998,3809519⟩,
  ⟨3519963,3809488⟩,
  ⟨3519928,3809457⟩,
  ⟨3519893,3809426⟩,
  ⟨3519858,3809395⟩,
  ⟨3519823,3809364⟩,
  ⟨3519788,3809333⟩,
  ⟨3519753,3809302⟩,
  ⟨3519718,3809271⟩,
  ⟨3519683,3809240⟩,
  ⟨3519648,3809209⟩,
  ⟨3519613,3809177⟩,
  ⟨3519578,3809146⟩,
  ⟨3519544,3809115⟩,
  ⟨3519509,3809084⟩,
  ⟨3519474,3809053⟩,
  ⟨3519439,3809022⟩,
  ⟨3519404,3808991⟩,
  ⟨3519369,3808960⟩,
  ⟨3519334,3808929⟩,
  ⟨3519299,3808898⟩,
  ⟨3519264,3808867⟩
]

theorem screenB599700Block15904_15936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15904 screenB599700Boundary15936 screenB599700Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15904 screenB599700Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15936_15968 : List CellEndpoint := [
  ⟨3519229,3808836⟩,
  ⟨3519194,3808805⟩,
  ⟨3519159,3808774⟩,
  ⟨3519124,3808743⟩,
  ⟨3519089,3808712⟩,
  ⟨3519054,3808681⟩,
  ⟨3519019,3808650⟩,
  ⟨3518985,3808619⟩,
  ⟨3518950,3808588⟩,
  ⟨3518915,3808557⟩,
  ⟨3518880,3808526⟩,
  ⟨3518845,3808495⟩,
  ⟨3518810,3808464⟩,
  ⟨3518775,3808433⟩,
  ⟨3518740,3808402⟩,
  ⟨3518705,3808371⟩,
  ⟨3518670,3808340⟩,
  ⟨3518635,3808309⟩,
  ⟨3518600,3808278⟩,
  ⟨3518566,3808247⟩,
  ⟨3518531,3808216⟩,
  ⟨3518496,3808185⟩,
  ⟨3518461,3808154⟩,
  ⟨3518426,3808123⟩,
  ⟨3518391,3808092⟩,
  ⟨3518356,3808061⟩,
  ⟨3518321,3808030⟩,
  ⟨3518286,3807999⟩,
  ⟨3518252,3807968⟩,
  ⟨3518217,3807937⟩,
  ⟨3518182,3807906⟩,
  ⟨3518147,3807875⟩
]

theorem screenB599700Block15936_15968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15936 screenB599700Boundary15968 screenB599700Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15936 screenB599700Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15968_16000 : List CellEndpoint := [
  ⟨3518112,3807844⟩,
  ⟨3518077,3807813⟩,
  ⟨3518042,3807782⟩,
  ⟨3518007,3807751⟩,
  ⟨3517972,3807720⟩,
  ⟨3517938,3807689⟩,
  ⟨3517903,3807658⟩,
  ⟨3517868,3807627⟩,
  ⟨3517833,3807596⟩,
  ⟨3517798,3807565⟩,
  ⟨3517763,3807534⟩,
  ⟨3517728,3807503⟩,
  ⟨3517694,3807472⟩,
  ⟨3517659,3807441⟩,
  ⟨3517624,3807410⟩,
  ⟨3517589,3807379⟩,
  ⟨3517554,3807348⟩,
  ⟨3517519,3807317⟩,
  ⟨3517484,3807286⟩,
  ⟨3517450,3807255⟩,
  ⟨3517415,3807224⟩,
  ⟨3517380,3807193⟩,
  ⟨3517345,3807162⟩,
  ⟨3517310,3807132⟩,
  ⟨3517275,3807101⟩,
  ⟨3517240,3807070⟩,
  ⟨3517206,3807039⟩,
  ⟨3517171,3807008⟩,
  ⟨3517136,3806977⟩,
  ⟨3517101,3806946⟩,
  ⟨3517066,3806915⟩,
  ⟨3517031,3806884⟩
]

theorem screenB599700Block15968_16000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15968 screenB599700Boundary16000 screenB599700Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 15968 screenB599700Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16000_16032 : List CellEndpoint := [
  ⟨3516997,3806853⟩,
  ⟨3516962,3806822⟩,
  ⟨3516927,3806791⟩,
  ⟨3516892,3806760⟩,
  ⟨3516857,3806729⟩,
  ⟨3516822,3806699⟩,
  ⟨3516788,3806668⟩,
  ⟨3516753,3806637⟩,
  ⟨3516718,3806606⟩,
  ⟨3516683,3806575⟩,
  ⟨3516648,3806544⟩,
  ⟨3516614,3806513⟩,
  ⟨3516579,3806482⟩,
  ⟨3516544,3806451⟩,
  ⟨3516509,3806420⟩,
  ⟨3516474,3806389⟩,
  ⟨3516440,3806359⟩,
  ⟨3516405,3806328⟩,
  ⟨3516370,3806297⟩,
  ⟨3516335,3806266⟩,
  ⟨3516300,3806235⟩,
  ⟨3516266,3806204⟩,
  ⟨3516231,3806173⟩,
  ⟨3516196,3806142⟩,
  ⟨3516161,3806111⟩,
  ⟨3516126,3806081⟩,
  ⟨3516092,3806050⟩,
  ⟨3516057,3806019⟩,
  ⟨3516022,3805988⟩,
  ⟨3515987,3805957⟩,
  ⟨3515952,3805926⟩,
  ⟨3515918,3805895⟩
]

theorem screenB599700Block16000_16032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16000 screenB599700Boundary16032 screenB599700Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16000 screenB599700Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16032_16064 : List CellEndpoint := [
  ⟨3515883,3805864⟩,
  ⟨3515848,3805833⟩,
  ⟨3515813,3805803⟩,
  ⟨3515779,3805772⟩,
  ⟨3515744,3805741⟩,
  ⟨3515709,3805710⟩,
  ⟨3515674,3805679⟩,
  ⟨3515640,3805648⟩,
  ⟨3515605,3805617⟩,
  ⟨3515570,3805587⟩,
  ⟨3515535,3805556⟩,
  ⟨3515501,3805525⟩,
  ⟨3515466,3805494⟩,
  ⟨3515431,3805463⟩,
  ⟨3515396,3805432⟩,
  ⟨3515361,3805401⟩,
  ⟨3515327,3805371⟩,
  ⟨3515292,3805340⟩,
  ⟨3515257,3805309⟩,
  ⟨3515222,3805278⟩,
  ⟨3515188,3805247⟩,
  ⟨3515153,3805216⟩,
  ⟨3515118,3805186⟩,
  ⟨3515084,3805155⟩,
  ⟨3515049,3805124⟩,
  ⟨3515014,3805093⟩,
  ⟨3514979,3805062⟩,
  ⟨3514945,3805031⟩,
  ⟨3514910,3805001⟩,
  ⟨3514875,3804970⟩,
  ⟨3514840,3804939⟩,
  ⟨3514806,3804908⟩
]

theorem screenB599700Block16032_16064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16032 screenB599700Boundary16064 screenB599700Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16032 screenB599700Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16064_16096 : List CellEndpoint := [
  ⟨3514771,3804877⟩,
  ⟨3514736,3804847⟩,
  ⟨3514702,3804816⟩,
  ⟨3514667,3804785⟩,
  ⟨3514632,3804754⟩,
  ⟨3514597,3804723⟩,
  ⟨3514563,3804692⟩,
  ⟨3514528,3804662⟩,
  ⟨3514493,3804631⟩,
  ⟨3514459,3804600⟩,
  ⟨3514424,3804569⟩,
  ⟨3514389,3804538⟩,
  ⟨3514354,3804508⟩,
  ⟨3514320,3804477⟩,
  ⟨3514285,3804446⟩,
  ⟨3514250,3804415⟩,
  ⟨3514216,3804384⟩,
  ⟨3514181,3804354⟩,
  ⟨3514146,3804323⟩,
  ⟨3514112,3804292⟩,
  ⟨3514077,3804261⟩,
  ⟨3514042,3804231⟩,
  ⟨3514008,3804200⟩,
  ⟨3513973,3804169⟩,
  ⟨3513938,3804138⟩,
  ⟨3513903,3804107⟩,
  ⟨3513869,3804077⟩,
  ⟨3513834,3804046⟩,
  ⟨3513799,3804015⟩,
  ⟨3513765,3803984⟩,
  ⟨3513730,3803954⟩,
  ⟨3513695,3803923⟩
]

theorem screenB599700Block16064_16096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16064 screenB599700Boundary16096 screenB599700Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16064 screenB599700Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16096_16128 : List CellEndpoint := [
  ⟨3513661,3803892⟩,
  ⟨3513626,3803861⟩,
  ⟨3513591,3803831⟩,
  ⟨3513557,3803800⟩,
  ⟨3513522,3803769⟩,
  ⟨3513487,3803738⟩,
  ⟨3513453,3803707⟩,
  ⟨3513418,3803677⟩,
  ⟨3513383,3803646⟩,
  ⟨3513349,3803615⟩,
  ⟨3513314,3803584⟩,
  ⟨3513280,3803554⟩,
  ⟨3513245,3803523⟩,
  ⟨3513210,3803492⟩,
  ⟨3513176,3803461⟩,
  ⟨3513141,3803431⟩,
  ⟨3513106,3803400⟩,
  ⟨3513072,3803369⟩,
  ⟨3513037,3803339⟩,
  ⟨3513002,3803308⟩,
  ⟨3512968,3803277⟩,
  ⟨3512933,3803246⟩,
  ⟨3512899,3803216⟩,
  ⟨3512864,3803185⟩,
  ⟨3512829,3803154⟩,
  ⟨3512795,3803123⟩,
  ⟨3512760,3803093⟩,
  ⟨3512725,3803062⟩,
  ⟨3512691,3803031⟩,
  ⟨3512656,3803001⟩,
  ⟨3512622,3802970⟩,
  ⟨3512587,3802939⟩
]

theorem screenB599700Block16096_16128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16096 screenB599700Boundary16128 screenB599700Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16096 screenB599700Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16128_16160 : List CellEndpoint := [
  ⟨3512552,3802908⟩,
  ⟨3512518,3802878⟩,
  ⟨3512483,3802847⟩,
  ⟨3512449,3802816⟩,
  ⟨3512414,3802786⟩,
  ⟨3512379,3802755⟩,
  ⟨3512345,3802724⟩,
  ⟨3512310,3802694⟩,
  ⟨3512276,3802663⟩,
  ⟨3512241,3802632⟩,
  ⟨3512206,3802601⟩,
  ⟨3512172,3802571⟩,
  ⟨3512137,3802540⟩,
  ⟨3512103,3802509⟩,
  ⟨3512068,3802479⟩,
  ⟨3512033,3802448⟩,
  ⟨3511999,3802417⟩,
  ⟨3511964,3802387⟩,
  ⟨3511930,3802356⟩,
  ⟨3511895,3802325⟩,
  ⟨3511860,3802295⟩,
  ⟨3511826,3802264⟩,
  ⟨3511791,3802233⟩,
  ⟨3511757,3802203⟩,
  ⟨3511722,3802172⟩,
  ⟨3511688,3802141⟩,
  ⟨3511653,3802111⟩,
  ⟨3511618,3802080⟩,
  ⟨3511584,3802049⟩,
  ⟨3511549,3802019⟩,
  ⟨3511515,3801988⟩,
  ⟨3511480,3801957⟩
]

theorem screenB599700Block16128_16160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16128 screenB599700Boundary16160 screenB599700Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16128 screenB599700Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16160_16192 : List CellEndpoint := [
  ⟨3511446,3801927⟩,
  ⟨3511411,3801896⟩,
  ⟨3511377,3801865⟩,
  ⟨3511342,3801835⟩,
  ⟨3511307,3801804⟩,
  ⟨3511273,3801773⟩,
  ⟨3511238,3801743⟩,
  ⟨3511204,3801712⟩,
  ⟨3511169,3801681⟩,
  ⟨3511135,3801651⟩,
  ⟨3511100,3801620⟩,
  ⟨3511066,3801589⟩,
  ⟨3511031,3801559⟩,
  ⟨3510996,3801528⟩,
  ⟨3510962,3801498⟩,
  ⟨3510927,3801467⟩,
  ⟨3510893,3801436⟩,
  ⟨3510858,3801406⟩,
  ⟨3510824,3801375⟩,
  ⟨3510789,3801344⟩,
  ⟨3510755,3801314⟩,
  ⟨3510720,3801283⟩,
  ⟨3510686,3801253⟩,
  ⟨3510651,3801222⟩,
  ⟨3510617,3801191⟩,
  ⟨3510582,3801161⟩,
  ⟨3510548,3801130⟩,
  ⟨3510513,3801100⟩,
  ⟨3510479,3801069⟩,
  ⟨3510444,3801038⟩,
  ⟨3510410,3801008⟩,
  ⟨3510375,3800977⟩
]

theorem screenB599700Block16160_16192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16160 screenB599700Boundary16192 screenB599700Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16160 screenB599700Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16192_16224 : List CellEndpoint := [
  ⟨3510340,3800946⟩,
  ⟨3510306,3800916⟩,
  ⟨3510271,3800885⟩,
  ⟨3510237,3800855⟩,
  ⟨3510202,3800824⟩,
  ⟨3510168,3800793⟩,
  ⟨3510133,3800763⟩,
  ⟨3510099,3800732⟩,
  ⟨3510064,3800702⟩,
  ⟨3510030,3800671⟩,
  ⟨3509995,3800641⟩,
  ⟨3509961,3800610⟩,
  ⟨3509926,3800579⟩,
  ⟨3509892,3800549⟩,
  ⟨3509857,3800518⟩,
  ⟨3509823,3800488⟩,
  ⟨3509788,3800457⟩,
  ⟨3509754,3800426⟩,
  ⟨3509720,3800396⟩,
  ⟨3509685,3800365⟩,
  ⟨3509651,3800335⟩,
  ⟨3509616,3800304⟩,
  ⟨3509582,3800274⟩,
  ⟨3509547,3800243⟩,
  ⟨3509513,3800212⟩,
  ⟨3509478,3800182⟩,
  ⟨3509444,3800151⟩,
  ⟨3509409,3800121⟩,
  ⟨3509375,3800090⟩,
  ⟨3509340,3800060⟩,
  ⟨3509306,3800029⟩,
  ⟨3509271,3799999⟩
]

theorem screenB599700Block16192_16224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16192 screenB599700Boundary16224 screenB599700Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16192 screenB599700Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16224_16256 : List CellEndpoint := [
  ⟨3509237,3799968⟩,
  ⟨3509202,3799937⟩,
  ⟨3509168,3799907⟩,
  ⟨3509134,3799876⟩,
  ⟨3509099,3799846⟩,
  ⟨3509065,3799815⟩,
  ⟨3509030,3799785⟩,
  ⟨3508996,3799754⟩,
  ⟨3508961,3799724⟩,
  ⟨3508927,3799693⟩,
  ⟨3508892,3799663⟩,
  ⟨3508858,3799632⟩,
  ⟨3508824,3799602⟩,
  ⟨3508789,3799571⟩,
  ⟨3508755,3799541⟩,
  ⟨3508720,3799510⟩,
  ⟨3508686,3799479⟩,
  ⟨3508651,3799449⟩,
  ⟨3508617,3799418⟩,
  ⟨3508583,3799388⟩,
  ⟨3508548,3799357⟩,
  ⟨3508514,3799327⟩,
  ⟨3508479,3799296⟩,
  ⟨3508445,3799266⟩,
  ⟨3508410,3799235⟩,
  ⟨3508376,3799205⟩,
  ⟨3508342,3799174⟩,
  ⟨3508307,3799144⟩,
  ⟨3508273,3799113⟩,
  ⟨3508238,3799083⟩,
  ⟨3508204,3799052⟩,
  ⟨3508170,3799022⟩
]

theorem screenB599700Block16224_16256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16224 screenB599700Boundary16256 screenB599700Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16224 screenB599700Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16256_16288 : List CellEndpoint := [
  ⟨3508135,3798991⟩,
  ⟨3508101,3798961⟩,
  ⟨3508066,3798930⟩,
  ⟨3508032,3798900⟩,
  ⟨3507998,3798869⟩,
  ⟨3507963,3798839⟩,
  ⟨3507929,3798808⟩,
  ⟨3507894,3798778⟩,
  ⟨3507860,3798747⟩,
  ⟨3507826,3798717⟩,
  ⟨3507791,3798686⟩,
  ⟨3507757,3798656⟩,
  ⟨3507722,3798625⟩,
  ⟨3507688,3798595⟩,
  ⟨3507654,3798565⟩,
  ⟨3507619,3798534⟩,
  ⟨3507585,3798504⟩,
  ⟨3507551,3798473⟩,
  ⟨3507516,3798443⟩,
  ⟨3507482,3798412⟩,
  ⟨3507447,3798382⟩,
  ⟨3507413,3798351⟩,
  ⟨3507379,3798321⟩,
  ⟨3507344,3798290⟩,
  ⟨3507310,3798260⟩,
  ⟨3507276,3798229⟩,
  ⟨3507241,3798199⟩,
  ⟨3507207,3798169⟩,
  ⟨3507173,3798138⟩,
  ⟨3507138,3798108⟩,
  ⟨3507104,3798077⟩,
  ⟨3507070,3798047⟩
]

theorem screenB599700Block16256_16288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16256 screenB599700Boundary16288 screenB599700Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16256 screenB599700Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16288_16320 : List CellEndpoint := [
  ⟨3507035,3798016⟩,
  ⟨3507001,3797986⟩,
  ⟨3506966,3797955⟩,
  ⟨3506932,3797925⟩,
  ⟨3506898,3797895⟩,
  ⟨3506863,3797864⟩,
  ⟨3506829,3797834⟩,
  ⟨3506795,3797803⟩,
  ⟨3506760,3797773⟩,
  ⟨3506726,3797742⟩,
  ⟨3506692,3797712⟩,
  ⟨3506657,3797682⟩,
  ⟨3506623,3797651⟩,
  ⟨3506589,3797621⟩,
  ⟨3506554,3797590⟩,
  ⟨3506520,3797560⟩,
  ⟨3506486,3797529⟩,
  ⟨3506451,3797499⟩,
  ⟨3506417,3797469⟩,
  ⟨3506383,3797438⟩,
  ⟨3506349,3797408⟩,
  ⟨3506314,3797377⟩,
  ⟨3506280,3797347⟩,
  ⟨3506246,3797317⟩,
  ⟨3506211,3797286⟩,
  ⟨3506177,3797256⟩,
  ⟨3506143,3797225⟩,
  ⟨3506108,3797195⟩,
  ⟨3506074,3797165⟩,
  ⟨3506040,3797134⟩,
  ⟨3506005,3797104⟩,
  ⟨3505971,3797073⟩
]

theorem screenB599700Block16288_16320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16288 screenB599700Boundary16320 screenB599700Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16288 screenB599700Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16320_16352 : List CellEndpoint := [
  ⟨3505937,3797043⟩,
  ⟨3505903,3797013⟩,
  ⟨3505868,3796982⟩,
  ⟨3505834,3796952⟩,
  ⟨3505800,3796921⟩,
  ⟨3505765,3796891⟩,
  ⟨3505731,3796861⟩,
  ⟨3505697,3796830⟩,
  ⟨3505662,3796800⟩,
  ⟨3505628,3796770⟩,
  ⟨3505594,3796739⟩,
  ⟨3505560,3796709⟩,
  ⟨3505525,3796678⟩,
  ⟨3505491,3796648⟩,
  ⟨3505457,3796618⟩,
  ⟨3505423,3796587⟩,
  ⟨3505388,3796557⟩,
  ⟨3505354,3796527⟩,
  ⟨3505320,3796496⟩,
  ⟨3505285,3796466⟩,
  ⟨3505251,3796435⟩,
  ⟨3505217,3796405⟩,
  ⟨3505183,3796375⟩,
  ⟨3505148,3796344⟩,
  ⟨3505114,3796314⟩,
  ⟨3505080,3796284⟩,
  ⟨3505046,3796253⟩,
  ⟨3505011,3796223⟩,
  ⟨3504977,3796193⟩,
  ⟨3504943,3796162⟩,
  ⟨3504909,3796132⟩,
  ⟨3504874,3796102⟩
]

theorem screenB599700Block16320_16352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16320 screenB599700Boundary16352 screenB599700Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16320 screenB599700Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows16352_16384 : List CellEndpoint := [
  ⟨3504840,3796071⟩,
  ⟨3504806,3796041⟩,
  ⟨3504772,3796011⟩,
  ⟨3504737,3795980⟩,
  ⟨3504703,3795950⟩,
  ⟨3504669,3795920⟩,
  ⟨3504635,3795889⟩,
  ⟨3504600,3795859⟩,
  ⟨3504566,3795829⟩,
  ⟨3504532,3795798⟩,
  ⟨3504498,3795768⟩,
  ⟨3504463,3795738⟩,
  ⟨3504429,3795707⟩,
  ⟨3504395,3795677⟩,
  ⟨3504361,3795647⟩,
  ⟨3504326,3795616⟩,
  ⟨3504292,3795586⟩,
  ⟨3504258,3795556⟩,
  ⟨3504224,3795526⟩,
  ⟨3504190,3795495⟩,
  ⟨3504155,3795465⟩,
  ⟨3504121,3795435⟩,
  ⟨3504087,3795404⟩,
  ⟨3504053,3795374⟩,
  ⟨3504019,3795344⟩,
  ⟨3503984,3795313⟩,
  ⟨3503950,3795283⟩,
  ⟨3503916,3795253⟩,
  ⟨3503882,3795223⟩,
  ⟨3503848,3795192⟩,
  ⟨3503813,3795162⟩,
  ⟨3503779,3795132⟩
]

theorem screenB599700Block16352_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16352 screenB599700Boundary16384 screenB599700Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 16352 screenB599700Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows15360_15424 : List CellEndpoint := screenB599700Rows15360_15392++screenB599700Rows15392_15424
theorem screenB599700Block15360_15424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary15424 screenB599700Rows15360_15424 :=
  screenB599700Block15360_15392.append screenB599700Block15392_15424

def screenB599700Rows15424_15488 : List CellEndpoint := screenB599700Rows15424_15456++screenB599700Rows15456_15488
theorem screenB599700Block15424_15488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15424 screenB599700Boundary15488 screenB599700Rows15424_15488 :=
  screenB599700Block15424_15456.append screenB599700Block15456_15488

def screenB599700Rows15360_15488 : List CellEndpoint := screenB599700Rows15360_15424++screenB599700Rows15424_15488
theorem screenB599700Block15360_15488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary15488 screenB599700Rows15360_15488 :=
  screenB599700Block15360_15424.append screenB599700Block15424_15488

def screenB599700Rows15488_15552 : List CellEndpoint := screenB599700Rows15488_15520++screenB599700Rows15520_15552
theorem screenB599700Block15488_15552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15488 screenB599700Boundary15552 screenB599700Rows15488_15552 :=
  screenB599700Block15488_15520.append screenB599700Block15520_15552

def screenB599700Rows15552_15616 : List CellEndpoint := screenB599700Rows15552_15584++screenB599700Rows15584_15616
theorem screenB599700Block15552_15616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15552 screenB599700Boundary15616 screenB599700Rows15552_15616 :=
  screenB599700Block15552_15584.append screenB599700Block15584_15616

def screenB599700Rows15488_15616 : List CellEndpoint := screenB599700Rows15488_15552++screenB599700Rows15552_15616
theorem screenB599700Block15488_15616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15488 screenB599700Boundary15616 screenB599700Rows15488_15616 :=
  screenB599700Block15488_15552.append screenB599700Block15552_15616

def screenB599700Rows15360_15616 : List CellEndpoint := screenB599700Rows15360_15488++screenB599700Rows15488_15616
theorem screenB599700Block15360_15616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary15616 screenB599700Rows15360_15616 :=
  screenB599700Block15360_15488.append screenB599700Block15488_15616

def screenB599700Rows15616_15680 : List CellEndpoint := screenB599700Rows15616_15648++screenB599700Rows15648_15680
theorem screenB599700Block15616_15680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15616 screenB599700Boundary15680 screenB599700Rows15616_15680 :=
  screenB599700Block15616_15648.append screenB599700Block15648_15680

def screenB599700Rows15680_15744 : List CellEndpoint := screenB599700Rows15680_15712++screenB599700Rows15712_15744
theorem screenB599700Block15680_15744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15680 screenB599700Boundary15744 screenB599700Rows15680_15744 :=
  screenB599700Block15680_15712.append screenB599700Block15712_15744

def screenB599700Rows15616_15744 : List CellEndpoint := screenB599700Rows15616_15680++screenB599700Rows15680_15744
theorem screenB599700Block15616_15744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15616 screenB599700Boundary15744 screenB599700Rows15616_15744 :=
  screenB599700Block15616_15680.append screenB599700Block15680_15744

def screenB599700Rows15744_15808 : List CellEndpoint := screenB599700Rows15744_15776++screenB599700Rows15776_15808
theorem screenB599700Block15744_15808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15744 screenB599700Boundary15808 screenB599700Rows15744_15808 :=
  screenB599700Block15744_15776.append screenB599700Block15776_15808

def screenB599700Rows15808_15872 : List CellEndpoint := screenB599700Rows15808_15840++screenB599700Rows15840_15872
theorem screenB599700Block15808_15872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15808 screenB599700Boundary15872 screenB599700Rows15808_15872 :=
  screenB599700Block15808_15840.append screenB599700Block15840_15872

def screenB599700Rows15744_15872 : List CellEndpoint := screenB599700Rows15744_15808++screenB599700Rows15808_15872
theorem screenB599700Block15744_15872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15744 screenB599700Boundary15872 screenB599700Rows15744_15872 :=
  screenB599700Block15744_15808.append screenB599700Block15808_15872

def screenB599700Rows15616_15872 : List CellEndpoint := screenB599700Rows15616_15744++screenB599700Rows15744_15872
theorem screenB599700Block15616_15872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15616 screenB599700Boundary15872 screenB599700Rows15616_15872 :=
  screenB599700Block15616_15744.append screenB599700Block15744_15872

def screenB599700Rows15360_15872 : List CellEndpoint := screenB599700Rows15360_15616++screenB599700Rows15616_15872
theorem screenB599700Block15360_15872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary15872 screenB599700Rows15360_15872 :=
  screenB599700Block15360_15616.append screenB599700Block15616_15872

def screenB599700Rows15872_15936 : List CellEndpoint := screenB599700Rows15872_15904++screenB599700Rows15904_15936
theorem screenB599700Block15872_15936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15872 screenB599700Boundary15936 screenB599700Rows15872_15936 :=
  screenB599700Block15872_15904.append screenB599700Block15904_15936

def screenB599700Rows15936_16000 : List CellEndpoint := screenB599700Rows15936_15968++screenB599700Rows15968_16000
theorem screenB599700Block15936_16000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15936 screenB599700Boundary16000 screenB599700Rows15936_16000 :=
  screenB599700Block15936_15968.append screenB599700Block15968_16000

def screenB599700Rows15872_16000 : List CellEndpoint := screenB599700Rows15872_15936++screenB599700Rows15936_16000
theorem screenB599700Block15872_16000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15872 screenB599700Boundary16000 screenB599700Rows15872_16000 :=
  screenB599700Block15872_15936.append screenB599700Block15936_16000

def screenB599700Rows16000_16064 : List CellEndpoint := screenB599700Rows16000_16032++screenB599700Rows16032_16064
theorem screenB599700Block16000_16064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16000 screenB599700Boundary16064 screenB599700Rows16000_16064 :=
  screenB599700Block16000_16032.append screenB599700Block16032_16064

def screenB599700Rows16064_16128 : List CellEndpoint := screenB599700Rows16064_16096++screenB599700Rows16096_16128
theorem screenB599700Block16064_16128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16064 screenB599700Boundary16128 screenB599700Rows16064_16128 :=
  screenB599700Block16064_16096.append screenB599700Block16096_16128

def screenB599700Rows16000_16128 : List CellEndpoint := screenB599700Rows16000_16064++screenB599700Rows16064_16128
theorem screenB599700Block16000_16128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16000 screenB599700Boundary16128 screenB599700Rows16000_16128 :=
  screenB599700Block16000_16064.append screenB599700Block16064_16128

def screenB599700Rows15872_16128 : List CellEndpoint := screenB599700Rows15872_16000++screenB599700Rows16000_16128
theorem screenB599700Block15872_16128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15872 screenB599700Boundary16128 screenB599700Rows15872_16128 :=
  screenB599700Block15872_16000.append screenB599700Block16000_16128

def screenB599700Rows16128_16192 : List CellEndpoint := screenB599700Rows16128_16160++screenB599700Rows16160_16192
theorem screenB599700Block16128_16192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16128 screenB599700Boundary16192 screenB599700Rows16128_16192 :=
  screenB599700Block16128_16160.append screenB599700Block16160_16192

def screenB599700Rows16192_16256 : List CellEndpoint := screenB599700Rows16192_16224++screenB599700Rows16224_16256
theorem screenB599700Block16192_16256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16192 screenB599700Boundary16256 screenB599700Rows16192_16256 :=
  screenB599700Block16192_16224.append screenB599700Block16224_16256

def screenB599700Rows16128_16256 : List CellEndpoint := screenB599700Rows16128_16192++screenB599700Rows16192_16256
theorem screenB599700Block16128_16256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16128 screenB599700Boundary16256 screenB599700Rows16128_16256 :=
  screenB599700Block16128_16192.append screenB599700Block16192_16256

def screenB599700Rows16256_16320 : List CellEndpoint := screenB599700Rows16256_16288++screenB599700Rows16288_16320
theorem screenB599700Block16256_16320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16256 screenB599700Boundary16320 screenB599700Rows16256_16320 :=
  screenB599700Block16256_16288.append screenB599700Block16288_16320

def screenB599700Rows16320_16384 : List CellEndpoint := screenB599700Rows16320_16352++screenB599700Rows16352_16384
theorem screenB599700Block16320_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16320 screenB599700Boundary16384 screenB599700Rows16320_16384 :=
  screenB599700Block16320_16352.append screenB599700Block16352_16384

def screenB599700Rows16256_16384 : List CellEndpoint := screenB599700Rows16256_16320++screenB599700Rows16320_16384
theorem screenB599700Block16256_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16256 screenB599700Boundary16384 screenB599700Rows16256_16384 :=
  screenB599700Block16256_16320.append screenB599700Block16320_16384

def screenB599700Rows16128_16384 : List CellEndpoint := screenB599700Rows16128_16256++screenB599700Rows16256_16384
theorem screenB599700Block16128_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary16128 screenB599700Boundary16384 screenB599700Rows16128_16384 :=
  screenB599700Block16128_16256.append screenB599700Block16256_16384

def screenB599700Rows15872_16384 : List CellEndpoint := screenB599700Rows15872_16128++screenB599700Rows16128_16384
theorem screenB599700Block15872_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15872 screenB599700Boundary16384 screenB599700Rows15872_16384 :=
  screenB599700Block15872_16128.append screenB599700Block16128_16384

def screenB599700Rows15360_16384 : List CellEndpoint := screenB599700Rows15360_15872++screenB599700Rows15872_16384
theorem screenB599700Block15360_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary15360 screenB599700Boundary16384 screenB599700Rows15360_16384 :=
  screenB599700Block15360_15872.append screenB599700Block15872_16384

end V8.RealModel.ScreenGrid
