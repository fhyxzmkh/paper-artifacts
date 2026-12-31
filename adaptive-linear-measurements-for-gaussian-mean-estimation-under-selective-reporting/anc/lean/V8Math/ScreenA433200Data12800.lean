import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows12800_12832 : List CellEndpoint := [
  ⟨3548929,3833435⟩,
  ⟨3548887,3833397⟩,
  ⟨3548844,3833359⟩,
  ⟨3548801,3833320⟩,
  ⟨3548759,3833282⟩,
  ⟨3548716,3833243⟩,
  ⟨3548673,3833205⟩,
  ⟨3548631,3833167⟩,
  ⟨3548588,3833128⟩,
  ⟨3548546,3833090⟩,
  ⟨3548503,3833051⟩,
  ⟨3548460,3833013⟩,
  ⟨3548418,3832975⟩,
  ⟨3548375,3832936⟩,
  ⟨3548332,3832898⟩,
  ⟨3548290,3832859⟩,
  ⟨3548247,3832821⟩,
  ⟨3548205,3832783⟩,
  ⟨3548162,3832744⟩,
  ⟨3548119,3832706⟩,
  ⟨3548077,3832668⟩,
  ⟨3548034,3832629⟩,
  ⟨3547992,3832591⟩,
  ⟨3547949,3832552⟩,
  ⟨3547906,3832514⟩,
  ⟨3547864,3832476⟩,
  ⟨3547821,3832437⟩,
  ⟨3547779,3832399⟩,
  ⟨3547736,3832361⟩,
  ⟨3547693,3832322⟩,
  ⟨3547651,3832284⟩,
  ⟨3547608,3832246⟩
]

theorem screenA433200Block12800_12832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12800 screenA433200Boundary12832 screenA433200Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12800 screenA433200Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12832_12864 : List CellEndpoint := [
  ⟨3547566,3832207⟩,
  ⟨3547523,3832169⟩,
  ⟨3547481,3832131⟩,
  ⟨3547438,3832092⟩,
  ⟨3547395,3832054⟩,
  ⟨3547353,3832016⟩,
  ⟨3547310,3831977⟩,
  ⟨3547268,3831939⟩,
  ⟨3547225,3831901⟩,
  ⟨3547183,3831862⟩,
  ⟨3547140,3831824⟩,
  ⟨3547098,3831786⟩,
  ⟨3547055,3831748⟩,
  ⟨3547012,3831709⟩,
  ⟨3546970,3831671⟩,
  ⟨3546927,3831633⟩,
  ⟨3546885,3831594⟩,
  ⟨3546842,3831556⟩,
  ⟨3546800,3831518⟩,
  ⟨3546757,3831479⟩,
  ⟨3546715,3831441⟩,
  ⟨3546672,3831403⟩,
  ⟨3546630,3831365⟩,
  ⟨3546587,3831326⟩,
  ⟨3546545,3831288⟩,
  ⟨3546502,3831250⟩,
  ⟨3546460,3831212⟩,
  ⟨3546417,3831173⟩,
  ⟨3546375,3831135⟩,
  ⟨3546332,3831097⟩,
  ⟨3546290,3831059⟩,
  ⟨3546247,3831020⟩
]

theorem screenA433200Block12832_12864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12832 screenA433200Boundary12864 screenA433200Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12832 screenA433200Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12864_12896 : List CellEndpoint := [
  ⟨3546205,3830982⟩,
  ⟨3546162,3830944⟩,
  ⟨3546120,3830906⟩,
  ⟨3546077,3830867⟩,
  ⟨3546035,3830829⟩,
  ⟨3545992,3830791⟩,
  ⟨3545950,3830753⟩,
  ⟨3545907,3830714⟩,
  ⟨3545865,3830676⟩,
  ⟨3545822,3830638⟩,
  ⟨3545780,3830600⟩,
  ⟨3545737,3830561⟩,
  ⟨3545695,3830523⟩,
  ⟨3545652,3830485⟩,
  ⟨3545610,3830447⟩,
  ⟨3545568,3830409⟩,
  ⟨3545525,3830370⟩,
  ⟨3545483,3830332⟩,
  ⟨3545440,3830294⟩,
  ⟨3545398,3830256⟩,
  ⟨3545355,3830218⟩,
  ⟨3545313,3830179⟩,
  ⟨3545270,3830141⟩,
  ⟨3545228,3830103⟩,
  ⟨3545186,3830065⟩,
  ⟨3545143,3830027⟩,
  ⟨3545101,3829988⟩,
  ⟨3545058,3829950⟩,
  ⟨3545016,3829912⟩,
  ⟨3544974,3829874⟩,
  ⟨3544931,3829836⟩,
  ⟨3544889,3829798⟩
]

theorem screenA433200Block12864_12896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12864 screenA433200Boundary12896 screenA433200Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12864 screenA433200Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12896_12928 : List CellEndpoint := [
  ⟨3544846,3829759⟩,
  ⟨3544804,3829721⟩,
  ⟨3544761,3829683⟩,
  ⟨3544719,3829645⟩,
  ⟨3544677,3829607⟩,
  ⟨3544634,3829569⟩,
  ⟨3544592,3829530⟩,
  ⟨3544549,3829492⟩,
  ⟨3544507,3829454⟩,
  ⟨3544465,3829416⟩,
  ⟨3544422,3829378⟩,
  ⟨3544380,3829340⟩,
  ⟨3544338,3829302⟩,
  ⟨3544295,3829263⟩,
  ⟨3544253,3829225⟩,
  ⟨3544210,3829187⟩,
  ⟨3544168,3829149⟩,
  ⟨3544126,3829111⟩,
  ⟨3544083,3829073⟩,
  ⟨3544041,3829035⟩,
  ⟨3543999,3828997⟩,
  ⟨3543956,3828959⟩,
  ⟨3543914,3828920⟩,
  ⟨3543872,3828882⟩,
  ⟨3543829,3828844⟩,
  ⟨3543787,3828806⟩,
  ⟨3543744,3828768⟩,
  ⟨3543702,3828730⟩,
  ⟨3543660,3828692⟩,
  ⟨3543617,3828654⟩,
  ⟨3543575,3828616⟩,
  ⟨3543533,3828578⟩
]

theorem screenA433200Block12896_12928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12896 screenA433200Boundary12928 screenA433200Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12896 screenA433200Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12928_12960 : List CellEndpoint := [
  ⟨3543490,3828539⟩,
  ⟨3543448,3828501⟩,
  ⟨3543406,3828463⟩,
  ⟨3543363,3828425⟩,
  ⟨3543321,3828387⟩,
  ⟨3543279,3828349⟩,
  ⟨3543237,3828311⟩,
  ⟨3543194,3828273⟩,
  ⟨3543152,3828235⟩,
  ⟨3543110,3828197⟩,
  ⟨3543067,3828159⟩,
  ⟨3543025,3828121⟩,
  ⟨3542983,3828083⟩,
  ⟨3542940,3828045⟩,
  ⟨3542898,3828007⟩,
  ⟨3542856,3827969⟩,
  ⟨3542814,3827930⟩,
  ⟨3542771,3827892⟩,
  ⟨3542729,3827854⟩,
  ⟨3542687,3827816⟩,
  ⟨3542644,3827778⟩,
  ⟨3542602,3827740⟩,
  ⟨3542560,3827702⟩,
  ⟨3542518,3827664⟩,
  ⟨3542475,3827626⟩,
  ⟨3542433,3827588⟩,
  ⟨3542391,3827550⟩,
  ⟨3542349,3827512⟩,
  ⟨3542306,3827474⟩,
  ⟨3542264,3827436⟩,
  ⟨3542222,3827398⟩,
  ⟨3542180,3827360⟩
]

theorem screenA433200Block12928_12960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12928 screenA433200Boundary12960 screenA433200Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12928 screenA433200Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12960_12992 : List CellEndpoint := [
  ⟨3542137,3827322⟩,
  ⟨3542095,3827284⟩,
  ⟨3542053,3827246⟩,
  ⟨3542011,3827208⟩,
  ⟨3541968,3827170⟩,
  ⟨3541926,3827132⟩,
  ⟨3541884,3827094⟩,
  ⟨3541842,3827056⟩,
  ⟨3541800,3827018⟩,
  ⟨3541757,3826980⟩,
  ⟨3541715,3826942⟩,
  ⟨3541673,3826904⟩,
  ⟨3541631,3826866⟩,
  ⟨3541588,3826828⟩,
  ⟨3541546,3826790⟩,
  ⟨3541504,3826752⟩,
  ⟨3541462,3826715⟩,
  ⟨3541420,3826677⟩,
  ⟨3541377,3826639⟩,
  ⟨3541335,3826601⟩,
  ⟨3541293,3826563⟩,
  ⟨3541251,3826525⟩,
  ⟨3541209,3826487⟩,
  ⟨3541166,3826449⟩,
  ⟨3541124,3826411⟩,
  ⟨3541082,3826373⟩,
  ⟨3541040,3826335⟩,
  ⟨3540998,3826297⟩,
  ⟨3540956,3826259⟩,
  ⟨3540913,3826221⟩,
  ⟨3540871,3826183⟩,
  ⟨3540829,3826145⟩
]

theorem screenA433200Block12960_12992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12960 screenA433200Boundary12992 screenA433200Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12960 screenA433200Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12992_13024 : List CellEndpoint := [
  ⟨3540787,3826108⟩,
  ⟨3540745,3826070⟩,
  ⟨3540703,3826032⟩,
  ⟨3540660,3825994⟩,
  ⟨3540618,3825956⟩,
  ⟨3540576,3825918⟩,
  ⟨3540534,3825880⟩,
  ⟨3540492,3825842⟩,
  ⟨3540450,3825804⟩,
  ⟨3540407,3825766⟩,
  ⟨3540365,3825729⟩,
  ⟨3540323,3825691⟩,
  ⟨3540281,3825653⟩,
  ⟨3540239,3825615⟩,
  ⟨3540197,3825577⟩,
  ⟨3540155,3825539⟩,
  ⟨3540113,3825501⟩,
  ⟨3540070,3825463⟩,
  ⟨3540028,3825425⟩,
  ⟨3539986,3825388⟩,
  ⟨3539944,3825350⟩,
  ⟨3539902,3825312⟩,
  ⟨3539860,3825274⟩,
  ⟨3539818,3825236⟩,
  ⟨3539776,3825198⟩,
  ⟨3539734,3825160⟩,
  ⟨3539691,3825123⟩,
  ⟨3539649,3825085⟩,
  ⟨3539607,3825047⟩,
  ⟨3539565,3825009⟩,
  ⟨3539523,3824971⟩,
  ⟨3539481,3824933⟩
]

theorem screenA433200Block12992_13024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12992 screenA433200Boundary13024 screenA433200Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12992 screenA433200Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13024_13056 : List CellEndpoint := [
  ⟨3539439,3824896⟩,
  ⟨3539397,3824858⟩,
  ⟨3539355,3824820⟩,
  ⟨3539313,3824782⟩,
  ⟨3539271,3824744⟩,
  ⟨3539228,3824706⟩,
  ⟨3539186,3824669⟩,
  ⟨3539144,3824631⟩,
  ⟨3539102,3824593⟩,
  ⟨3539060,3824555⟩,
  ⟨3539018,3824517⟩,
  ⟨3538976,3824480⟩,
  ⟨3538934,3824442⟩,
  ⟨3538892,3824404⟩,
  ⟨3538850,3824366⟩,
  ⟨3538808,3824328⟩,
  ⟨3538766,3824291⟩,
  ⟨3538724,3824253⟩,
  ⟨3538682,3824215⟩,
  ⟨3538640,3824177⟩,
  ⟨3538598,3824139⟩,
  ⟨3538556,3824102⟩,
  ⟨3538514,3824064⟩,
  ⟨3538472,3824026⟩,
  ⟨3538430,3823988⟩,
  ⟨3538388,3823951⟩,
  ⟨3538345,3823913⟩,
  ⟨3538303,3823875⟩,
  ⟨3538261,3823837⟩,
  ⟨3538219,3823800⟩,
  ⟨3538177,3823762⟩,
  ⟨3538135,3823724⟩
]

theorem screenA433200Block13024_13056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13024 screenA433200Boundary13056 screenA433200Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13024 screenA433200Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13056_13088 : List CellEndpoint := [
  ⟨3538093,3823686⟩,
  ⟨3538051,3823648⟩,
  ⟨3538009,3823611⟩,
  ⟨3537967,3823573⟩,
  ⟨3537925,3823535⟩,
  ⟨3537883,3823498⟩,
  ⟨3537841,3823460⟩,
  ⟨3537799,3823422⟩,
  ⟨3537757,3823384⟩,
  ⟨3537716,3823347⟩,
  ⟨3537674,3823309⟩,
  ⟨3537632,3823271⟩,
  ⟨3537590,3823233⟩,
  ⟨3537548,3823196⟩,
  ⟨3537506,3823158⟩,
  ⟨3537464,3823120⟩,
  ⟨3537422,3823083⟩,
  ⟨3537380,3823045⟩,
  ⟨3537338,3823007⟩,
  ⟨3537296,3822969⟩,
  ⟨3537254,3822932⟩,
  ⟨3537212,3822894⟩,
  ⟨3537170,3822856⟩,
  ⟨3537128,3822819⟩,
  ⟨3537086,3822781⟩,
  ⟨3537044,3822743⟩,
  ⟨3537002,3822706⟩,
  ⟨3536960,3822668⟩,
  ⟨3536918,3822630⟩,
  ⟨3536876,3822593⟩,
  ⟨3536834,3822555⟩,
  ⟨3536793,3822517⟩
]

theorem screenA433200Block13056_13088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13056 screenA433200Boundary13088 screenA433200Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13056 screenA433200Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13088_13120 : List CellEndpoint := [
  ⟨3536751,3822480⟩,
  ⟨3536709,3822442⟩,
  ⟨3536667,3822404⟩,
  ⟨3536625,3822367⟩,
  ⟨3536583,3822329⟩,
  ⟨3536541,3822291⟩,
  ⟨3536499,3822254⟩,
  ⟨3536457,3822216⟩,
  ⟨3536415,3822178⟩,
  ⟨3536373,3822141⟩,
  ⟨3536332,3822103⟩,
  ⟨3536290,3822065⟩,
  ⟨3536248,3822028⟩,
  ⟨3536206,3821990⟩,
  ⟨3536164,3821952⟩,
  ⟨3536122,3821915⟩,
  ⟨3536080,3821877⟩,
  ⟨3536038,3821840⟩,
  ⟨3535996,3821802⟩,
  ⟨3535955,3821764⟩,
  ⟨3535913,3821727⟩,
  ⟨3535871,3821689⟩,
  ⟨3535829,3821651⟩,
  ⟨3535787,3821614⟩,
  ⟨3535745,3821576⟩,
  ⟨3535703,3821539⟩,
  ⟨3535662,3821501⟩,
  ⟨3535620,3821463⟩,
  ⟨3535578,3821426⟩,
  ⟨3535536,3821388⟩,
  ⟨3535494,3821351⟩,
  ⟨3535452,3821313⟩
]

theorem screenA433200Block13088_13120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13088 screenA433200Boundary13120 screenA433200Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13088 screenA433200Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13120_13152 : List CellEndpoint := [
  ⟨3535411,3821275⟩,
  ⟨3535369,3821238⟩,
  ⟨3535327,3821200⟩,
  ⟨3535285,3821163⟩,
  ⟨3535243,3821125⟩,
  ⟨3535201,3821087⟩,
  ⟨3535160,3821050⟩,
  ⟨3535118,3821012⟩,
  ⟨3535076,3820975⟩,
  ⟨3535034,3820937⟩,
  ⟨3534992,3820900⟩,
  ⟨3534950,3820862⟩,
  ⟨3534909,3820825⟩,
  ⟨3534867,3820787⟩,
  ⟨3534825,3820749⟩,
  ⟨3534783,3820712⟩,
  ⟨3534741,3820674⟩,
  ⟨3534700,3820637⟩,
  ⟨3534658,3820599⟩,
  ⟨3534616,3820562⟩,
  ⟨3534574,3820524⟩,
  ⟨3534532,3820487⟩,
  ⟨3534491,3820449⟩,
  ⟨3534449,3820412⟩,
  ⟨3534407,3820374⟩,
  ⟨3534365,3820336⟩,
  ⟨3534323,3820299⟩,
  ⟨3534282,3820261⟩,
  ⟨3534240,3820224⟩,
  ⟨3534198,3820186⟩,
  ⟨3534156,3820149⟩,
  ⟨3534115,3820111⟩
]

theorem screenA433200Block13120_13152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13120 screenA433200Boundary13152 screenA433200Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13120 screenA433200Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13152_13184 : List CellEndpoint := [
  ⟨3534073,3820074⟩,
  ⟨3534031,3820036⟩,
  ⟨3533989,3819999⟩,
  ⟨3533948,3819961⟩,
  ⟨3533906,3819924⟩,
  ⟨3533864,3819886⟩,
  ⟨3533822,3819849⟩,
  ⟨3533781,3819811⟩,
  ⟨3533739,3819774⟩,
  ⟨3533697,3819736⟩,
  ⟨3533655,3819699⟩,
  ⟨3533614,3819661⟩,
  ⟨3533572,3819624⟩,
  ⟨3533530,3819586⟩,
  ⟨3533488,3819549⟩,
  ⟨3533447,3819512⟩,
  ⟨3533405,3819474⟩,
  ⟨3533363,3819437⟩,
  ⟨3533321,3819399⟩,
  ⟨3533280,3819362⟩,
  ⟨3533238,3819324⟩,
  ⟨3533196,3819287⟩,
  ⟨3533155,3819249⟩,
  ⟨3533113,3819212⟩,
  ⟨3533071,3819174⟩,
  ⟨3533029,3819137⟩,
  ⟨3532988,3819100⟩,
  ⟨3532946,3819062⟩,
  ⟨3532904,3819025⟩,
  ⟨3532863,3818987⟩,
  ⟨3532821,3818950⟩,
  ⟨3532779,3818912⟩
]

theorem screenA433200Block13152_13184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13152 screenA433200Boundary13184 screenA433200Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13152 screenA433200Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13184_13216 : List CellEndpoint := [
  ⟨3532738,3818875⟩,
  ⟨3532696,3818838⟩,
  ⟨3532654,3818800⟩,
  ⟨3532612,3818763⟩,
  ⟨3532571,3818725⟩,
  ⟨3532529,3818688⟩,
  ⟨3532487,3818650⟩,
  ⟨3532446,3818613⟩,
  ⟨3532404,3818576⟩,
  ⟨3532362,3818538⟩,
  ⟨3532321,3818501⟩,
  ⟨3532279,3818463⟩,
  ⟨3532237,3818426⟩,
  ⟨3532196,3818389⟩,
  ⟨3532154,3818351⟩,
  ⟨3532112,3818314⟩,
  ⟨3532071,3818276⟩,
  ⟨3532029,3818239⟩,
  ⟨3531988,3818202⟩,
  ⟨3531946,3818164⟩,
  ⟨3531904,3818127⟩,
  ⟨3531863,3818090⟩,
  ⟨3531821,3818052⟩,
  ⟨3531779,3818015⟩,
  ⟨3531738,3817977⟩,
  ⟨3531696,3817940⟩,
  ⟨3531654,3817903⟩,
  ⟨3531613,3817865⟩,
  ⟨3531571,3817828⟩,
  ⟨3531530,3817791⟩,
  ⟨3531488,3817753⟩,
  ⟨3531446,3817716⟩
]

theorem screenA433200Block13184_13216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13184 screenA433200Boundary13216 screenA433200Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13184 screenA433200Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13216_13248 : List CellEndpoint := [
  ⟨3531405,3817679⟩,
  ⟨3531363,3817641⟩,
  ⟨3531322,3817604⟩,
  ⟨3531280,3817567⟩,
  ⟨3531238,3817529⟩,
  ⟨3531197,3817492⟩,
  ⟨3531155,3817455⟩,
  ⟨3531114,3817417⟩,
  ⟨3531072,3817380⟩,
  ⟨3531030,3817343⟩,
  ⟨3530989,3817305⟩,
  ⟨3530947,3817268⟩,
  ⟨3530906,3817231⟩,
  ⟨3530864,3817193⟩,
  ⟨3530823,3817156⟩,
  ⟨3530781,3817119⟩,
  ⟨3530739,3817081⟩,
  ⟨3530698,3817044⟩,
  ⟨3530656,3817007⟩,
  ⟨3530615,3816969⟩,
  ⟨3530573,3816932⟩,
  ⟨3530532,3816895⟩,
  ⟨3530490,3816858⟩,
  ⟨3530449,3816820⟩,
  ⟨3530407,3816783⟩,
  ⟨3530365,3816746⟩,
  ⟨3530324,3816708⟩,
  ⟨3530282,3816671⟩,
  ⟨3530241,3816634⟩,
  ⟨3530199,3816597⟩,
  ⟨3530158,3816559⟩,
  ⟨3530116,3816522⟩
]

theorem screenA433200Block13216_13248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13216 screenA433200Boundary13248 screenA433200Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13216 screenA433200Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13248_13280 : List CellEndpoint := [
  ⟨3530075,3816485⟩,
  ⟨3530033,3816447⟩,
  ⟨3529992,3816410⟩,
  ⟨3529950,3816373⟩,
  ⟨3529909,3816336⟩,
  ⟨3529867,3816298⟩,
  ⟨3529826,3816261⟩,
  ⟨3529784,3816224⟩,
  ⟨3529743,3816187⟩,
  ⟨3529701,3816149⟩,
  ⟨3529660,3816112⟩,
  ⟨3529618,3816075⟩,
  ⟨3529577,3816038⟩,
  ⟨3529535,3816000⟩,
  ⟨3529494,3815963⟩,
  ⟨3529452,3815926⟩,
  ⟨3529411,3815889⟩,
  ⟨3529369,3815852⟩,
  ⟨3529328,3815814⟩,
  ⟨3529286,3815777⟩,
  ⟨3529245,3815740⟩,
  ⟨3529203,3815703⟩,
  ⟨3529162,3815665⟩,
  ⟨3529120,3815628⟩,
  ⟨3529079,3815591⟩,
  ⟨3529037,3815554⟩,
  ⟨3528996,3815517⟩,
  ⟨3528954,3815479⟩,
  ⟨3528913,3815442⟩,
  ⟨3528872,3815405⟩,
  ⟨3528830,3815368⟩,
  ⟨3528789,3815331⟩
]

theorem screenA433200Block13248_13280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13248 screenA433200Boundary13280 screenA433200Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13248 screenA433200Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13280_13312 : List CellEndpoint := [
  ⟨3528747,3815293⟩,
  ⟨3528706,3815256⟩,
  ⟨3528664,3815219⟩,
  ⟨3528623,3815182⟩,
  ⟨3528581,3815145⟩,
  ⟨3528540,3815108⟩,
  ⟨3528499,3815070⟩,
  ⟨3528457,3815033⟩,
  ⟨3528416,3814996⟩,
  ⟨3528374,3814959⟩,
  ⟨3528333,3814922⟩,
  ⟨3528291,3814885⟩,
  ⟨3528250,3814847⟩,
  ⟨3528209,3814810⟩,
  ⟨3528167,3814773⟩,
  ⟨3528126,3814736⟩,
  ⟨3528084,3814699⟩,
  ⟨3528043,3814662⟩,
  ⟨3528001,3814625⟩,
  ⟨3527960,3814587⟩,
  ⟨3527919,3814550⟩,
  ⟨3527877,3814513⟩,
  ⟨3527836,3814476⟩,
  ⟨3527794,3814439⟩,
  ⟨3527753,3814402⟩,
  ⟨3527712,3814365⟩,
  ⟨3527670,3814327⟩,
  ⟨3527629,3814290⟩,
  ⟨3527587,3814253⟩,
  ⟨3527546,3814216⟩,
  ⟨3527505,3814179⟩,
  ⟨3527463,3814142⟩
]

theorem screenA433200Block13280_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13280 screenA433200Boundary13312 screenA433200Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13280 screenA433200Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12800_12864 : List CellEndpoint := screenA433200Rows12800_12832++screenA433200Rows12832_12864
theorem screenA433200Block12800_12864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12800 screenA433200Boundary12864 screenA433200Rows12800_12864 :=
  screenA433200Block12800_12832.append screenA433200Block12832_12864

def screenA433200Rows12864_12928 : List CellEndpoint := screenA433200Rows12864_12896++screenA433200Rows12896_12928
theorem screenA433200Block12864_12928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12864 screenA433200Boundary12928 screenA433200Rows12864_12928 :=
  screenA433200Block12864_12896.append screenA433200Block12896_12928

def screenA433200Rows12800_12928 : List CellEndpoint := screenA433200Rows12800_12864++screenA433200Rows12864_12928
theorem screenA433200Block12800_12928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12800 screenA433200Boundary12928 screenA433200Rows12800_12928 :=
  screenA433200Block12800_12864.append screenA433200Block12864_12928

def screenA433200Rows12928_12992 : List CellEndpoint := screenA433200Rows12928_12960++screenA433200Rows12960_12992
theorem screenA433200Block12928_12992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12928 screenA433200Boundary12992 screenA433200Rows12928_12992 :=
  screenA433200Block12928_12960.append screenA433200Block12960_12992

def screenA433200Rows12992_13056 : List CellEndpoint := screenA433200Rows12992_13024++screenA433200Rows13024_13056
theorem screenA433200Block12992_13056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12992 screenA433200Boundary13056 screenA433200Rows12992_13056 :=
  screenA433200Block12992_13024.append screenA433200Block13024_13056

def screenA433200Rows12928_13056 : List CellEndpoint := screenA433200Rows12928_12992++screenA433200Rows12992_13056
theorem screenA433200Block12928_13056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12928 screenA433200Boundary13056 screenA433200Rows12928_13056 :=
  screenA433200Block12928_12992.append screenA433200Block12992_13056

def screenA433200Rows12800_13056 : List CellEndpoint := screenA433200Rows12800_12928++screenA433200Rows12928_13056
theorem screenA433200Block12800_13056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12800 screenA433200Boundary13056 screenA433200Rows12800_13056 :=
  screenA433200Block12800_12928.append screenA433200Block12928_13056

def screenA433200Rows13056_13120 : List CellEndpoint := screenA433200Rows13056_13088++screenA433200Rows13088_13120
theorem screenA433200Block13056_13120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13056 screenA433200Boundary13120 screenA433200Rows13056_13120 :=
  screenA433200Block13056_13088.append screenA433200Block13088_13120

def screenA433200Rows13120_13184 : List CellEndpoint := screenA433200Rows13120_13152++screenA433200Rows13152_13184
theorem screenA433200Block13120_13184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13120 screenA433200Boundary13184 screenA433200Rows13120_13184 :=
  screenA433200Block13120_13152.append screenA433200Block13152_13184

def screenA433200Rows13056_13184 : List CellEndpoint := screenA433200Rows13056_13120++screenA433200Rows13120_13184
theorem screenA433200Block13056_13184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13056 screenA433200Boundary13184 screenA433200Rows13056_13184 :=
  screenA433200Block13056_13120.append screenA433200Block13120_13184

def screenA433200Rows13184_13248 : List CellEndpoint := screenA433200Rows13184_13216++screenA433200Rows13216_13248
theorem screenA433200Block13184_13248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13184 screenA433200Boundary13248 screenA433200Rows13184_13248 :=
  screenA433200Block13184_13216.append screenA433200Block13216_13248

def screenA433200Rows13248_13312 : List CellEndpoint := screenA433200Rows13248_13280++screenA433200Rows13280_13312
theorem screenA433200Block13248_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13248 screenA433200Boundary13312 screenA433200Rows13248_13312 :=
  screenA433200Block13248_13280.append screenA433200Block13280_13312

def screenA433200Rows13184_13312 : List CellEndpoint := screenA433200Rows13184_13248++screenA433200Rows13248_13312
theorem screenA433200Block13184_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13184 screenA433200Boundary13312 screenA433200Rows13184_13312 :=
  screenA433200Block13184_13248.append screenA433200Block13248_13312

def screenA433200Rows13056_13312 : List CellEndpoint := screenA433200Rows13056_13184++screenA433200Rows13184_13312
theorem screenA433200Block13056_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13056 screenA433200Boundary13312 screenA433200Rows13056_13312 :=
  screenA433200Block13056_13184.append screenA433200Block13184_13312

def screenA433200Rows12800_13312 : List CellEndpoint := screenA433200Rows12800_13056++screenA433200Rows13056_13312
theorem screenA433200Block12800_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12800 screenA433200Boundary13312 screenA433200Rows12800_13312 :=
  screenA433200Block12800_13056.append screenA433200Block13056_13312

end V8.RealModel.ScreenGrid
