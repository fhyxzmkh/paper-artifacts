import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows08704_08736 : List CellEndpoint := [
  ⟨3502940,3786767⟩,
  ⟨3502878,3786710⟩,
  ⟨3502816,3786653⟩,
  ⟨3502754,3786596⟩,
  ⟨3502692,3786539⟩,
  ⟨3502630,3786482⟩,
  ⟨3502569,3786425⟩,
  ⟨3502507,3786367⟩,
  ⟨3502445,3786310⟩,
  ⟨3502383,3786253⟩,
  ⟨3502321,3786196⟩,
  ⟨3502259,3786139⟩,
  ⟨3502197,3786082⟩,
  ⟨3502136,3786025⟩,
  ⟨3502074,3785968⟩,
  ⟨3502012,3785911⟩,
  ⟨3501950,3785854⟩,
  ⟨3501888,3785797⟩,
  ⟨3501827,3785740⟩,
  ⟨3501765,3785683⟩,
  ⟨3501703,3785626⟩,
  ⟨3501641,3785569⟩,
  ⟨3501579,3785512⟩,
  ⟨3501518,3785455⟩,
  ⟨3501456,3785398⟩,
  ⟨3501394,3785341⟩,
  ⟨3501332,3785284⟩,
  ⟨3501271,3785227⟩,
  ⟨3501209,3785170⟩,
  ⟨3501147,3785113⟩,
  ⟨3501085,3785056⟩,
  ⟨3501024,3784999⟩
]

theorem screenA175400Block08704_08736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08704 screenA175400Boundary08736 screenA175400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8704 screenA175400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08736_08768 : List CellEndpoint := [
  ⟨3500962,3784942⟩,
  ⟨3500900,3784885⟩,
  ⟨3500839,3784828⟩,
  ⟨3500777,3784772⟩,
  ⟨3500715,3784715⟩,
  ⟨3500654,3784658⟩,
  ⟨3500592,3784601⟩,
  ⟨3500530,3784544⟩,
  ⟨3500468,3784487⟩,
  ⟨3500407,3784430⟩,
  ⟨3500345,3784373⟩,
  ⟨3500283,3784316⟩,
  ⟨3500222,3784259⟩,
  ⟨3500160,3784203⟩,
  ⟨3500099,3784146⟩,
  ⟨3500037,3784089⟩,
  ⟨3499975,3784032⟩,
  ⟨3499914,3783975⟩,
  ⟨3499852,3783918⟩,
  ⟨3499790,3783862⟩,
  ⟨3499729,3783805⟩,
  ⟨3499667,3783748⟩,
  ⟨3499606,3783691⟩,
  ⟨3499544,3783634⟩,
  ⟨3499482,3783578⟩,
  ⟨3499421,3783521⟩,
  ⟨3499359,3783464⟩,
  ⟨3499298,3783407⟩,
  ⟨3499236,3783350⟩,
  ⟨3499175,3783294⟩,
  ⟨3499113,3783237⟩,
  ⟨3499052,3783180⟩
]

theorem screenA175400Block08736_08768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08736 screenA175400Boundary08768 screenA175400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8736 screenA175400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08768_08800 : List CellEndpoint := [
  ⟨3498990,3783123⟩,
  ⟨3498929,3783067⟩,
  ⟨3498867,3783010⟩,
  ⟨3498806,3782953⟩,
  ⟨3498744,3782896⟩,
  ⟨3498683,3782840⟩,
  ⟨3498621,3782783⟩,
  ⟨3498560,3782726⟩,
  ⟨3498498,3782669⟩,
  ⟨3498437,3782613⟩,
  ⟨3498375,3782556⟩,
  ⟨3498314,3782499⟩,
  ⟨3498252,3782443⟩,
  ⟨3498191,3782386⟩,
  ⟨3498129,3782329⟩,
  ⟨3498068,3782273⟩,
  ⟨3498006,3782216⟩,
  ⟨3497945,3782159⟩,
  ⟨3497883,3782103⟩,
  ⟨3497822,3782046⟩,
  ⟨3497761,3781989⟩,
  ⟨3497699,3781933⟩,
  ⟨3497638,3781876⟩,
  ⟨3497576,3781820⟩,
  ⟨3497515,3781763⟩,
  ⟨3497454,3781706⟩,
  ⟨3497392,3781650⟩,
  ⟨3497331,3781593⟩,
  ⟨3497269,3781536⟩,
  ⟨3497208,3781480⟩,
  ⟨3497147,3781423⟩,
  ⟨3497085,3781367⟩
]

theorem screenA175400Block08768_08800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08768 screenA175400Boundary08800 screenA175400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8768 screenA175400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08800_08832 : List CellEndpoint := [
  ⟨3497024,3781310⟩,
  ⟨3496963,3781254⟩,
  ⟨3496901,3781197⟩,
  ⟨3496840,3781140⟩,
  ⟨3496779,3781084⟩,
  ⟨3496717,3781027⟩,
  ⟨3496656,3780971⟩,
  ⟨3496595,3780914⟩,
  ⟨3496533,3780858⟩,
  ⟨3496472,3780801⟩,
  ⟨3496411,3780745⟩,
  ⟨3496350,3780688⟩,
  ⟨3496288,3780632⟩,
  ⟨3496227,3780575⟩,
  ⟨3496166,3780519⟩,
  ⟨3496104,3780462⟩,
  ⟨3496043,3780406⟩,
  ⟨3495982,3780349⟩,
  ⟨3495921,3780293⟩,
  ⟨3495859,3780236⟩,
  ⟨3495798,3780180⟩,
  ⟨3495737,3780123⟩,
  ⟨3495676,3780067⟩,
  ⟨3495615,3780011⟩,
  ⟨3495553,3779954⟩,
  ⟨3495492,3779898⟩,
  ⟨3495431,3779841⟩,
  ⟨3495370,3779785⟩,
  ⟨3495309,3779728⟩,
  ⟨3495247,3779672⟩,
  ⟨3495186,3779616⟩,
  ⟨3495125,3779559⟩
]

theorem screenA175400Block08800_08832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08800 screenA175400Boundary08832 screenA175400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8800 screenA175400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08832_08864 : List CellEndpoint := [
  ⟨3495064,3779503⟩,
  ⟨3495003,3779446⟩,
  ⟨3494942,3779390⟩,
  ⟨3494880,3779334⟩,
  ⟨3494819,3779277⟩,
  ⟨3494758,3779221⟩,
  ⟨3494697,3779165⟩,
  ⟨3494636,3779108⟩,
  ⟨3494575,3779052⟩,
  ⟨3494514,3778996⟩,
  ⟨3494452,3778939⟩,
  ⟨3494391,3778883⟩,
  ⟨3494330,3778827⟩,
  ⟨3494269,3778770⟩,
  ⟨3494208,3778714⟩,
  ⟨3494147,3778658⟩,
  ⟨3494086,3778601⟩,
  ⟨3494025,3778545⟩,
  ⟨3493964,3778489⟩,
  ⟨3493903,3778432⟩,
  ⟨3493842,3778376⟩,
  ⟨3493781,3778320⟩,
  ⟨3493720,3778264⟩,
  ⟨3493658,3778207⟩,
  ⟨3493597,3778151⟩,
  ⟨3493536,3778095⟩,
  ⟨3493475,3778039⟩,
  ⟨3493414,3777982⟩,
  ⟨3493353,3777926⟩,
  ⟨3493292,3777870⟩,
  ⟨3493231,3777814⟩,
  ⟨3493170,3777757⟩
]

theorem screenA175400Block08832_08864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08832 screenA175400Boundary08864 screenA175400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8832 screenA175400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08864_08896 : List CellEndpoint := [
  ⟨3493109,3777701⟩,
  ⟨3493048,3777645⟩,
  ⟨3492987,3777589⟩,
  ⟨3492926,3777533⟩,
  ⟨3492866,3777476⟩,
  ⟨3492805,3777420⟩,
  ⟨3492744,3777364⟩,
  ⟨3492683,3777308⟩,
  ⟨3492622,3777252⟩,
  ⟨3492561,3777196⟩,
  ⟨3492500,3777139⟩,
  ⟨3492439,3777083⟩,
  ⟨3492378,3777027⟩,
  ⟨3492317,3776971⟩,
  ⟨3492256,3776915⟩,
  ⟨3492195,3776859⟩,
  ⟨3492134,3776803⟩,
  ⟨3492074,3776747⟩,
  ⟨3492013,3776690⟩,
  ⟨3491952,3776634⟩,
  ⟨3491891,3776578⟩,
  ⟨3491830,3776522⟩,
  ⟨3491769,3776466⟩,
  ⟨3491708,3776410⟩,
  ⟨3491647,3776354⟩,
  ⟨3491587,3776298⟩,
  ⟨3491526,3776242⟩,
  ⟨3491465,3776186⟩,
  ⟨3491404,3776130⟩,
  ⟨3491343,3776074⟩,
  ⟨3491282,3776018⟩,
  ⟨3491222,3775961⟩
]

theorem screenA175400Block08864_08896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08864 screenA175400Boundary08896 screenA175400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8864 screenA175400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08896_08928 : List CellEndpoint := [
  ⟨3491161,3775905⟩,
  ⟨3491100,3775849⟩,
  ⟨3491039,3775793⟩,
  ⟨3490978,3775737⟩,
  ⟨3490918,3775681⟩,
  ⟨3490857,3775625⟩,
  ⟨3490796,3775569⟩,
  ⟨3490735,3775513⟩,
  ⟨3490675,3775457⟩,
  ⟨3490614,3775401⟩,
  ⟨3490553,3775345⟩,
  ⟨3490492,3775289⟩,
  ⟨3490432,3775233⟩,
  ⟨3490371,3775177⟩,
  ⟨3490310,3775122⟩,
  ⟨3490249,3775066⟩,
  ⟨3490189,3775010⟩,
  ⟨3490128,3774954⟩,
  ⟨3490067,3774898⟩,
  ⟨3490006,3774842⟩,
  ⟨3489946,3774786⟩,
  ⟨3489885,3774730⟩,
  ⟨3489824,3774674⟩,
  ⟨3489764,3774618⟩,
  ⟨3489703,3774562⟩,
  ⟨3489642,3774506⟩,
  ⟨3489582,3774451⟩,
  ⟨3489521,3774395⟩,
  ⟨3489460,3774339⟩,
  ⟨3489400,3774283⟩,
  ⟨3489339,3774227⟩,
  ⟨3489278,3774171⟩
]

theorem screenA175400Block08896_08928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08896 screenA175400Boundary08928 screenA175400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8896 screenA175400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08928_08960 : List CellEndpoint := [
  ⟨3489218,3774115⟩,
  ⟨3489157,3774059⟩,
  ⟨3489097,3774004⟩,
  ⟨3489036,3773948⟩,
  ⟨3488975,3773892⟩,
  ⟨3488915,3773836⟩,
  ⟨3488854,3773780⟩,
  ⟨3488794,3773724⟩,
  ⟨3488733,3773669⟩,
  ⟨3488672,3773613⟩,
  ⟨3488612,3773557⟩,
  ⟨3488551,3773501⟩,
  ⟨3488491,3773445⟩,
  ⟨3488430,3773390⟩,
  ⟨3488370,3773334⟩,
  ⟨3488309,3773278⟩,
  ⟨3488248,3773222⟩,
  ⟨3488188,3773167⟩,
  ⟨3488127,3773111⟩,
  ⟨3488067,3773055⟩,
  ⟨3488006,3772999⟩,
  ⟨3487946,3772944⟩,
  ⟨3487885,3772888⟩,
  ⟨3487825,3772832⟩,
  ⟨3487764,3772776⟩,
  ⟨3487704,3772721⟩,
  ⟨3487643,3772665⟩,
  ⟨3487583,3772609⟩,
  ⟨3487522,3772554⟩,
  ⟨3487462,3772498⟩,
  ⟨3487401,3772442⟩,
  ⟨3487341,3772386⟩
]

theorem screenA175400Block08928_08960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08928 screenA175400Boundary08960 screenA175400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8928 screenA175400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08960_08992 : List CellEndpoint := [
  ⟨3487281,3772331⟩,
  ⟨3487220,3772275⟩,
  ⟨3487160,3772219⟩,
  ⟨3487099,3772164⟩,
  ⟨3487039,3772108⟩,
  ⟨3486978,3772052⟩,
  ⟨3486918,3771997⟩,
  ⟨3486857,3771941⟩,
  ⟨3486797,3771886⟩,
  ⟨3486737,3771830⟩,
  ⟨3486676,3771774⟩,
  ⟨3486616,3771719⟩,
  ⟨3486555,3771663⟩,
  ⟨3486495,3771607⟩,
  ⟨3486435,3771552⟩,
  ⟨3486374,3771496⟩,
  ⟨3486314,3771441⟩,
  ⟨3486254,3771385⟩,
  ⟨3486193,3771329⟩,
  ⟨3486133,3771274⟩,
  ⟨3486073,3771218⟩,
  ⟨3486012,3771163⟩,
  ⟨3485952,3771107⟩,
  ⟨3485892,3771052⟩,
  ⟨3485831,3770996⟩,
  ⟨3485771,3770941⟩,
  ⟨3485711,3770885⟩,
  ⟨3485650,3770829⟩,
  ⟨3485590,3770774⟩,
  ⟨3485530,3770718⟩,
  ⟨3485469,3770663⟩,
  ⟨3485409,3770607⟩
]

theorem screenA175400Block08960_08992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08960 screenA175400Boundary08992 screenA175400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8960 screenA175400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08992_09024 : List CellEndpoint := [
  ⟨3485349,3770552⟩,
  ⟨3485289,3770496⟩,
  ⟨3485228,3770441⟩,
  ⟨3485168,3770385⟩,
  ⟨3485108,3770330⟩,
  ⟨3485048,3770274⟩,
  ⟨3484987,3770219⟩,
  ⟨3484927,3770164⟩,
  ⟨3484867,3770108⟩,
  ⟨3484807,3770053⟩,
  ⟨3484746,3769997⟩,
  ⟨3484686,3769942⟩,
  ⟨3484626,3769886⟩,
  ⟨3484566,3769831⟩,
  ⟨3484506,3769775⟩,
  ⟨3484445,3769720⟩,
  ⟨3484385,3769665⟩,
  ⟨3484325,3769609⟩,
  ⟨3484265,3769554⟩,
  ⟨3484205,3769498⟩,
  ⟨3484144,3769443⟩,
  ⟨3484084,3769388⟩,
  ⟨3484024,3769332⟩,
  ⟨3483964,3769277⟩,
  ⟨3483904,3769221⟩,
  ⟨3483844,3769166⟩,
  ⟨3483784,3769111⟩,
  ⟨3483723,3769055⟩,
  ⟨3483663,3769000⟩,
  ⟨3483603,3768945⟩,
  ⟨3483543,3768889⟩,
  ⟨3483483,3768834⟩
]

theorem screenA175400Block08992_09024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08992 screenA175400Boundary09024 screenA175400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8992 screenA175400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09024_09056 : List CellEndpoint := [
  ⟨3483423,3768779⟩,
  ⟨3483363,3768723⟩,
  ⟨3483303,3768668⟩,
  ⟨3483243,3768613⟩,
  ⟨3483183,3768557⟩,
  ⟨3483122,3768502⟩,
  ⟨3483062,3768447⟩,
  ⟨3483002,3768391⟩,
  ⟨3482942,3768336⟩,
  ⟨3482882,3768281⟩,
  ⟨3482822,3768226⟩,
  ⟨3482762,3768170⟩,
  ⟨3482702,3768115⟩,
  ⟨3482642,3768060⟩,
  ⟨3482582,3768005⟩,
  ⟨3482522,3767949⟩,
  ⟨3482462,3767894⟩,
  ⟨3482402,3767839⟩,
  ⟨3482342,3767784⟩,
  ⟨3482282,3767728⟩,
  ⟨3482222,3767673⟩,
  ⟨3482162,3767618⟩,
  ⟨3482102,3767563⟩,
  ⟨3482042,3767507⟩,
  ⟨3481982,3767452⟩,
  ⟨3481922,3767397⟩,
  ⟨3481862,3767342⟩,
  ⟨3481802,3767287⟩,
  ⟨3481742,3767231⟩,
  ⟨3481682,3767176⟩,
  ⟨3481622,3767121⟩,
  ⟨3481562,3767066⟩
]

theorem screenA175400Block09024_09056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09024 screenA175400Boundary09056 screenA175400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9024 screenA175400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09056_09088 : List CellEndpoint := [
  ⟨3481502,3767011⟩,
  ⟨3481442,3766956⟩,
  ⟨3481383,3766901⟩,
  ⟨3481323,3766845⟩,
  ⟨3481263,3766790⟩,
  ⟨3481203,3766735⟩,
  ⟨3481143,3766680⟩,
  ⟨3481083,3766625⟩,
  ⟨3481023,3766570⟩,
  ⟨3480963,3766515⟩,
  ⟨3480903,3766460⟩,
  ⟨3480843,3766404⟩,
  ⟨3480784,3766349⟩,
  ⟨3480724,3766294⟩,
  ⟨3480664,3766239⟩,
  ⟨3480604,3766184⟩,
  ⟨3480544,3766129⟩,
  ⟨3480484,3766074⟩,
  ⟨3480424,3766019⟩,
  ⟨3480365,3765964⟩,
  ⟨3480305,3765909⟩,
  ⟨3480245,3765854⟩,
  ⟨3480185,3765799⟩,
  ⟨3480125,3765744⟩,
  ⟨3480066,3765689⟩,
  ⟨3480006,3765634⟩,
  ⟨3479946,3765579⟩,
  ⟨3479886,3765524⟩,
  ⟨3479826,3765469⟩,
  ⟨3479767,3765414⟩,
  ⟨3479707,3765359⟩,
  ⟨3479647,3765304⟩
]

theorem screenA175400Block09056_09088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09056 screenA175400Boundary09088 screenA175400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9056 screenA175400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09088_09120 : List CellEndpoint := [
  ⟨3479587,3765249⟩,
  ⟨3479528,3765194⟩,
  ⟨3479468,3765139⟩,
  ⟨3479408,3765084⟩,
  ⟨3479348,3765029⟩,
  ⟨3479289,3764974⟩,
  ⟨3479229,3764919⟩,
  ⟨3479169,3764864⟩,
  ⟨3479109,3764809⟩,
  ⟨3479050,3764754⟩,
  ⟨3478990,3764699⟩,
  ⟨3478930,3764644⟩,
  ⟨3478871,3764589⟩,
  ⟨3478811,3764534⟩,
  ⟨3478751,3764479⟩,
  ⟨3478691,3764424⟩,
  ⟨3478632,3764369⟩,
  ⟨3478572,3764315⟩,
  ⟨3478512,3764260⟩,
  ⟨3478453,3764205⟩,
  ⟨3478393,3764150⟩,
  ⟨3478334,3764095⟩,
  ⟨3478274,3764040⟩,
  ⟨3478214,3763985⟩,
  ⟨3478155,3763930⟩,
  ⟨3478095,3763876⟩,
  ⟨3478035,3763821⟩,
  ⟨3477976,3763766⟩,
  ⟨3477916,3763711⟩,
  ⟨3477857,3763656⟩,
  ⟨3477797,3763601⟩,
  ⟨3477737,3763547⟩
]

theorem screenA175400Block09088_09120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09088 screenA175400Boundary09120 screenA175400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9088 screenA175400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09120_09152 : List CellEndpoint := [
  ⟨3477678,3763492⟩,
  ⟨3477618,3763437⟩,
  ⟨3477559,3763382⟩,
  ⟨3477499,3763327⟩,
  ⟨3477439,3763272⟩,
  ⟨3477380,3763218⟩,
  ⟨3477320,3763163⟩,
  ⟨3477261,3763108⟩,
  ⟨3477201,3763053⟩,
  ⟨3477142,3762999⟩,
  ⟨3477082,3762944⟩,
  ⟨3477023,3762889⟩,
  ⟨3476963,3762834⟩,
  ⟨3476904,3762780⟩,
  ⟨3476844,3762725⟩,
  ⟨3476785,3762670⟩,
  ⟨3476725,3762615⟩,
  ⟨3476666,3762561⟩,
  ⟨3476606,3762506⟩,
  ⟨3476547,3762451⟩,
  ⟨3476487,3762396⟩,
  ⟨3476428,3762342⟩,
  ⟨3476368,3762287⟩,
  ⟨3476309,3762232⟩,
  ⟨3476249,3762178⟩,
  ⟨3476190,3762123⟩,
  ⟨3476130,3762068⟩,
  ⟨3476071,3762014⟩,
  ⟨3476011,3761959⟩,
  ⟨3475952,3761904⟩,
  ⟨3475893,3761850⟩,
  ⟨3475833,3761795⟩
]

theorem screenA175400Block09120_09152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09120 screenA175400Boundary09152 screenA175400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9120 screenA175400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09152_09184 : List CellEndpoint := [
  ⟨3475774,3761740⟩,
  ⟨3475714,3761686⟩,
  ⟨3475655,3761631⟩,
  ⟨3475595,3761576⟩,
  ⟨3475536,3761522⟩,
  ⟨3475477,3761467⟩,
  ⟨3475417,3761413⟩,
  ⟨3475358,3761358⟩,
  ⟨3475299,3761303⟩,
  ⟨3475239,3761249⟩,
  ⟨3475180,3761194⟩,
  ⟨3475120,3761140⟩,
  ⟨3475061,3761085⟩,
  ⟨3475002,3761030⟩,
  ⟨3474942,3760976⟩,
  ⟨3474883,3760921⟩,
  ⟨3474824,3760867⟩,
  ⟨3474764,3760812⟩,
  ⟨3474705,3760758⟩,
  ⟨3474646,3760703⟩,
  ⟨3474586,3760648⟩,
  ⟨3474527,3760594⟩,
  ⟨3474468,3760539⟩,
  ⟨3474409,3760485⟩,
  ⟨3474349,3760430⟩,
  ⟨3474290,3760376⟩,
  ⟨3474231,3760321⟩,
  ⟨3474171,3760267⟩,
  ⟨3474112,3760212⟩,
  ⟨3474053,3760158⟩,
  ⟨3473994,3760103⟩,
  ⟨3473934,3760049⟩
]

theorem screenA175400Block09152_09184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09152 screenA175400Boundary09184 screenA175400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9152 screenA175400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09184_09216 : List CellEndpoint := [
  ⟨3473875,3759994⟩,
  ⟨3473816,3759940⟩,
  ⟨3473757,3759885⟩,
  ⟨3473697,3759831⟩,
  ⟨3473638,3759776⟩,
  ⟨3473579,3759722⟩,
  ⟨3473520,3759668⟩,
  ⟨3473460,3759613⟩,
  ⟨3473401,3759559⟩,
  ⟨3473342,3759504⟩,
  ⟨3473283,3759450⟩,
  ⟨3473224,3759395⟩,
  ⟨3473164,3759341⟩,
  ⟨3473105,3759287⟩,
  ⟨3473046,3759232⟩,
  ⟨3472987,3759178⟩,
  ⟨3472928,3759123⟩,
  ⟨3472868,3759069⟩,
  ⟨3472809,3759015⟩,
  ⟨3472750,3758960⟩,
  ⟨3472691,3758906⟩,
  ⟨3472632,3758851⟩,
  ⟨3472573,3758797⟩,
  ⟨3472514,3758743⟩,
  ⟨3472454,3758688⟩,
  ⟨3472395,3758634⟩,
  ⟨3472336,3758580⟩,
  ⟨3472277,3758525⟩,
  ⟨3472218,3758471⟩,
  ⟨3472159,3758417⟩,
  ⟨3472100,3758362⟩,
  ⟨3472041,3758308⟩
]

theorem screenA175400Block09184_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09184 screenA175400Boundary09216 screenA175400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9184 screenA175400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08704_08768 : List CellEndpoint := screenA175400Rows08704_08736++screenA175400Rows08736_08768
theorem screenA175400Block08704_08768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08704 screenA175400Boundary08768 screenA175400Rows08704_08768 :=
  screenA175400Block08704_08736.append screenA175400Block08736_08768

def screenA175400Rows08768_08832 : List CellEndpoint := screenA175400Rows08768_08800++screenA175400Rows08800_08832
theorem screenA175400Block08768_08832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08768 screenA175400Boundary08832 screenA175400Rows08768_08832 :=
  screenA175400Block08768_08800.append screenA175400Block08800_08832

def screenA175400Rows08704_08832 : List CellEndpoint := screenA175400Rows08704_08768++screenA175400Rows08768_08832
theorem screenA175400Block08704_08832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08704 screenA175400Boundary08832 screenA175400Rows08704_08832 :=
  screenA175400Block08704_08768.append screenA175400Block08768_08832

def screenA175400Rows08832_08896 : List CellEndpoint := screenA175400Rows08832_08864++screenA175400Rows08864_08896
theorem screenA175400Block08832_08896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08832 screenA175400Boundary08896 screenA175400Rows08832_08896 :=
  screenA175400Block08832_08864.append screenA175400Block08864_08896

def screenA175400Rows08896_08960 : List CellEndpoint := screenA175400Rows08896_08928++screenA175400Rows08928_08960
theorem screenA175400Block08896_08960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08896 screenA175400Boundary08960 screenA175400Rows08896_08960 :=
  screenA175400Block08896_08928.append screenA175400Block08928_08960

def screenA175400Rows08832_08960 : List CellEndpoint := screenA175400Rows08832_08896++screenA175400Rows08896_08960
theorem screenA175400Block08832_08960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08832 screenA175400Boundary08960 screenA175400Rows08832_08960 :=
  screenA175400Block08832_08896.append screenA175400Block08896_08960

def screenA175400Rows08704_08960 : List CellEndpoint := screenA175400Rows08704_08832++screenA175400Rows08832_08960
theorem screenA175400Block08704_08960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08704 screenA175400Boundary08960 screenA175400Rows08704_08960 :=
  screenA175400Block08704_08832.append screenA175400Block08832_08960

def screenA175400Rows08960_09024 : List CellEndpoint := screenA175400Rows08960_08992++screenA175400Rows08992_09024
theorem screenA175400Block08960_09024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08960 screenA175400Boundary09024 screenA175400Rows08960_09024 :=
  screenA175400Block08960_08992.append screenA175400Block08992_09024

def screenA175400Rows09024_09088 : List CellEndpoint := screenA175400Rows09024_09056++screenA175400Rows09056_09088
theorem screenA175400Block09024_09088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09024 screenA175400Boundary09088 screenA175400Rows09024_09088 :=
  screenA175400Block09024_09056.append screenA175400Block09056_09088

def screenA175400Rows08960_09088 : List CellEndpoint := screenA175400Rows08960_09024++screenA175400Rows09024_09088
theorem screenA175400Block08960_09088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08960 screenA175400Boundary09088 screenA175400Rows08960_09088 :=
  screenA175400Block08960_09024.append screenA175400Block09024_09088

def screenA175400Rows09088_09152 : List CellEndpoint := screenA175400Rows09088_09120++screenA175400Rows09120_09152
theorem screenA175400Block09088_09152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09088 screenA175400Boundary09152 screenA175400Rows09088_09152 :=
  screenA175400Block09088_09120.append screenA175400Block09120_09152

def screenA175400Rows09152_09216 : List CellEndpoint := screenA175400Rows09152_09184++screenA175400Rows09184_09216
theorem screenA175400Block09152_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09152 screenA175400Boundary09216 screenA175400Rows09152_09216 :=
  screenA175400Block09152_09184.append screenA175400Block09184_09216

def screenA175400Rows09088_09216 : List CellEndpoint := screenA175400Rows09088_09152++screenA175400Rows09152_09216
theorem screenA175400Block09088_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09088 screenA175400Boundary09216 screenA175400Rows09088_09216 :=
  screenA175400Block09088_09152.append screenA175400Block09152_09216

def screenA175400Rows08960_09216 : List CellEndpoint := screenA175400Rows08960_09088++screenA175400Rows09088_09216
theorem screenA175400Block08960_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08960 screenA175400Boundary09216 screenA175400Rows08960_09216 :=
  screenA175400Block08960_09088.append screenA175400Block09088_09216

def screenA175400Rows08704_09216 : List CellEndpoint := screenA175400Rows08704_08960++screenA175400Rows08960_09216
theorem screenA175400Block08704_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08704 screenA175400Boundary09216 screenA175400Rows08704_09216 :=
  screenA175400Block08704_08960.append screenA175400Block08960_09216

end V8.RealModel.ScreenGrid
