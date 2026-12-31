import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows06656_06688 : List CellEndpoint := [
  ⟨3519087,3801044⟩,
  ⟨3519007,3800970⟩,
  ⟨3518927,3800895⟩,
  ⟨3518847,3800821⟩,
  ⟨3518767,3800746⟩,
  ⟨3518687,3800672⟩,
  ⟨3518607,3800598⟩,
  ⟨3518527,3800523⟩,
  ⟨3518447,3800449⟩,
  ⟨3518367,3800374⟩,
  ⟨3518287,3800300⟩,
  ⟨3518207,3800226⟩,
  ⟨3518127,3800151⟩,
  ⟨3518047,3800077⟩,
  ⟨3517967,3800003⟩,
  ⟨3517887,3799928⟩,
  ⟨3517807,3799854⟩,
  ⟨3517728,3799780⟩,
  ⟨3517648,3799706⟩,
  ⟨3517568,3799631⟩,
  ⟨3517488,3799557⟩,
  ⟨3517408,3799483⟩,
  ⟨3517328,3799409⟩,
  ⟨3517249,3799334⟩,
  ⟨3517169,3799260⟩,
  ⟨3517089,3799186⟩,
  ⟨3517009,3799112⟩,
  ⟨3516929,3799038⟩,
  ⟨3516850,3798963⟩,
  ⟨3516770,3798889⟩,
  ⟨3516690,3798815⟩,
  ⟨3516610,3798741⟩
]

theorem screenA111900Block06656_06688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06656 screenA111900Boundary06688 screenA111900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6656 screenA111900Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06688_06720 : List CellEndpoint := [
  ⟨3516531,3798667⟩,
  ⟨3516451,3798593⟩,
  ⟨3516371,3798519⟩,
  ⟨3516291,3798444⟩,
  ⟨3516212,3798370⟩,
  ⟨3516132,3798296⟩,
  ⟨3516052,3798222⟩,
  ⟨3515973,3798148⟩,
  ⟨3515893,3798074⟩,
  ⟨3515813,3798000⟩,
  ⟨3515734,3797926⟩,
  ⟨3515654,3797852⟩,
  ⟨3515575,3797778⟩,
  ⟨3515495,3797704⟩,
  ⟨3515415,3797630⟩,
  ⟨3515336,3797556⟩,
  ⟨3515256,3797482⟩,
  ⟨3515177,3797408⟩,
  ⟨3515097,3797334⟩,
  ⟨3515018,3797260⟩,
  ⟨3514938,3797186⟩,
  ⟨3514859,3797112⟩,
  ⟨3514779,3797038⟩,
  ⟨3514700,3796964⟩,
  ⟨3514620,3796891⟩,
  ⟨3514541,3796817⟩,
  ⟨3514461,3796743⟩,
  ⟨3514382,3796669⟩,
  ⟨3514302,3796595⟩,
  ⟨3514223,3796521⟩,
  ⟨3514143,3796447⟩,
  ⟨3514064,3796373⟩
]

theorem screenA111900Block06688_06720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06688 screenA111900Boundary06720 screenA111900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6688 screenA111900Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06720_06752 : List CellEndpoint := [
  ⟨3513985,3796300⟩,
  ⟨3513905,3796226⟩,
  ⟨3513826,3796152⟩,
  ⟨3513746,3796078⟩,
  ⟨3513667,3796004⟩,
  ⟨3513588,3795931⟩,
  ⟨3513508,3795857⟩,
  ⟨3513429,3795783⟩,
  ⟨3513350,3795709⟩,
  ⟨3513270,3795636⟩,
  ⟨3513191,3795562⟩,
  ⟨3513112,3795488⟩,
  ⟨3513032,3795415⟩,
  ⟨3512953,3795341⟩,
  ⟨3512874,3795267⟩,
  ⟨3512795,3795193⟩,
  ⟨3512715,3795120⟩,
  ⟨3512636,3795046⟩,
  ⟨3512557,3794973⟩,
  ⟨3512478,3794899⟩,
  ⟨3512398,3794825⟩,
  ⟨3512319,3794752⟩,
  ⟨3512240,3794678⟩,
  ⟨3512161,3794604⟩,
  ⟨3512082,3794531⟩,
  ⟨3512003,3794457⟩,
  ⟨3511923,3794384⟩,
  ⟨3511844,3794310⟩,
  ⟨3511765,3794237⟩,
  ⟨3511686,3794163⟩,
  ⟨3511607,3794089⟩,
  ⟨3511528,3794016⟩
]

theorem screenA111900Block06720_06752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06720 screenA111900Boundary06752 screenA111900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6720 screenA111900Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06752_06784 : List CellEndpoint := [
  ⟨3511449,3793942⟩,
  ⟨3511370,3793869⟩,
  ⟨3511291,3793795⟩,
  ⟨3511212,3793722⟩,
  ⟨3511133,3793648⟩,
  ⟨3511053,3793575⟩,
  ⟨3510974,3793502⟩,
  ⟨3510895,3793428⟩,
  ⟨3510816,3793355⟩,
  ⟨3510737,3793281⟩,
  ⟨3510658,3793208⟩,
  ⟨3510579,3793134⟩,
  ⟨3510500,3793061⟩,
  ⟨3510421,3792988⟩,
  ⟨3510343,3792914⟩,
  ⟨3510264,3792841⟩,
  ⟨3510185,3792768⟩,
  ⟨3510106,3792694⟩,
  ⟨3510027,3792621⟩,
  ⟨3509948,3792548⟩,
  ⟨3509869,3792474⟩,
  ⟨3509790,3792401⟩,
  ⟨3509711,3792328⟩,
  ⟨3509632,3792254⟩,
  ⟨3509554,3792181⟩,
  ⟨3509475,3792108⟩,
  ⟨3509396,3792034⟩,
  ⟨3509317,3791961⟩,
  ⟨3509238,3791888⟩,
  ⟨3509159,3791815⟩,
  ⟨3509081,3791741⟩,
  ⟨3509002,3791668⟩
]

theorem screenA111900Block06752_06784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06752 screenA111900Boundary06784 screenA111900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6752 screenA111900Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06784_06816 : List CellEndpoint := [
  ⟨3508923,3791595⟩,
  ⟨3508844,3791522⟩,
  ⟨3508766,3791449⟩,
  ⟨3508687,3791375⟩,
  ⟨3508608,3791302⟩,
  ⟨3508529,3791229⟩,
  ⟨3508451,3791156⟩,
  ⟨3508372,3791083⟩,
  ⟨3508293,3791010⟩,
  ⟨3508214,3790937⟩,
  ⟨3508136,3790864⟩,
  ⟨3508057,3790790⟩,
  ⟨3507978,3790717⟩,
  ⟨3507900,3790644⟩,
  ⟨3507821,3790571⟩,
  ⟨3507743,3790498⟩,
  ⟨3507664,3790425⟩,
  ⟨3507585,3790352⟩,
  ⟨3507507,3790279⟩,
  ⟨3507428,3790206⟩,
  ⟨3507350,3790133⟩,
  ⟨3507271,3790060⟩,
  ⟨3507192,3789987⟩,
  ⟨3507114,3789914⟩,
  ⟨3507035,3789841⟩,
  ⟨3506957,3789768⟩,
  ⟨3506878,3789695⟩,
  ⟨3506800,3789622⟩,
  ⟨3506721,3789549⟩,
  ⟨3506643,3789476⟩,
  ⟨3506564,3789403⟩,
  ⟨3506486,3789330⟩
]

theorem screenA111900Block06784_06816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06784 screenA111900Boundary06816 screenA111900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6784 screenA111900Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06816_06848 : List CellEndpoint := [
  ⟨3506407,3789257⟩,
  ⟨3506329,3789185⟩,
  ⟨3506250,3789112⟩,
  ⟨3506172,3789039⟩,
  ⟨3506094,3788966⟩,
  ⟨3506015,3788893⟩,
  ⟨3505937,3788820⟩,
  ⟨3505858,3788747⟩,
  ⟨3505780,3788675⟩,
  ⟨3505702,3788602⟩,
  ⟨3505623,3788529⟩,
  ⟨3505545,3788456⟩,
  ⟨3505466,3788383⟩,
  ⟨3505388,3788311⟩,
  ⟨3505310,3788238⟩,
  ⟨3505231,3788165⟩,
  ⟨3505153,3788092⟩,
  ⟨3505075,3788020⟩,
  ⟨3504997,3787947⟩,
  ⟨3504918,3787874⟩,
  ⟨3504840,3787801⟩,
  ⟨3504762,3787729⟩,
  ⟨3504684,3787656⟩,
  ⟨3504605,3787583⟩,
  ⟨3504527,3787511⟩,
  ⟨3504449,3787438⟩,
  ⟨3504371,3787365⟩,
  ⟨3504292,3787293⟩,
  ⟨3504214,3787220⟩,
  ⟨3504136,3787147⟩,
  ⟨3504058,3787075⟩,
  ⟨3503980,3787002⟩
]

theorem screenA111900Block06816_06848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06816 screenA111900Boundary06848 screenA111900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6816 screenA111900Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06848_06880 : List CellEndpoint := [
  ⟨3503902,3786929⟩,
  ⟨3503823,3786857⟩,
  ⟨3503745,3786784⟩,
  ⟨3503667,3786712⟩,
  ⟨3503589,3786639⟩,
  ⟨3503511,3786567⟩,
  ⟨3503433,3786494⟩,
  ⟨3503355,3786422⟩,
  ⟨3503277,3786349⟩,
  ⟨3503199,3786276⟩,
  ⟨3503121,3786204⟩,
  ⟨3503042,3786131⟩,
  ⟨3502964,3786059⟩,
  ⟨3502886,3785986⟩,
  ⟨3502808,3785914⟩,
  ⟨3502730,3785842⟩,
  ⟨3502652,3785769⟩,
  ⟨3502574,3785697⟩,
  ⟨3502496,3785624⟩,
  ⟨3502418,3785552⟩,
  ⟨3502340,3785479⟩,
  ⟨3502262,3785407⟩,
  ⟨3502185,3785335⟩,
  ⟨3502107,3785262⟩,
  ⟨3502029,3785190⟩,
  ⟨3501951,3785117⟩,
  ⟨3501873,3785045⟩,
  ⟨3501795,3784973⟩,
  ⟨3501717,3784900⟩,
  ⟨3501639,3784828⟩,
  ⟨3501561,3784756⟩,
  ⟨3501483,3784683⟩
]

theorem screenA111900Block06848_06880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06848 screenA111900Boundary06880 screenA111900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6848 screenA111900Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06880_06912 : List CellEndpoint := [
  ⟨3501406,3784611⟩,
  ⟨3501328,3784539⟩,
  ⟨3501250,3784467⟩,
  ⟨3501172,3784394⟩,
  ⟨3501094,3784322⟩,
  ⟨3501017,3784250⟩,
  ⟨3500939,3784177⟩,
  ⟨3500861,3784105⟩,
  ⟨3500783,3784033⟩,
  ⟨3500705,3783961⟩,
  ⟨3500628,3783889⟩,
  ⟨3500550,3783816⟩,
  ⟨3500472,3783744⟩,
  ⟨3500394,3783672⟩,
  ⟨3500317,3783600⟩,
  ⟨3500239,3783528⟩,
  ⟨3500161,3783455⟩,
  ⟨3500084,3783383⟩,
  ⟨3500006,3783311⟩,
  ⟨3499928,3783239⟩,
  ⟨3499851,3783167⟩,
  ⟨3499773,3783095⟩,
  ⟨3499695,3783023⟩,
  ⟨3499618,3782951⟩,
  ⟨3499540,3782879⟩,
  ⟨3499462,3782806⟩,
  ⟨3499385,3782734⟩,
  ⟨3499307,3782662⟩,
  ⟨3499230,3782590⟩,
  ⟨3499152,3782518⟩,
  ⟨3499074,3782446⟩,
  ⟨3498997,3782374⟩
]

theorem screenA111900Block06880_06912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06880 screenA111900Boundary06912 screenA111900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6880 screenA111900Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06912_06944 : List CellEndpoint := [
  ⟨3498919,3782302⟩,
  ⟨3498842,3782230⟩,
  ⟨3498764,3782158⟩,
  ⟨3498687,3782086⟩,
  ⟨3498609,3782014⟩,
  ⟨3498532,3781942⟩,
  ⟨3498454,3781870⟩,
  ⟨3498377,3781798⟩,
  ⟨3498299,3781726⟩,
  ⟨3498222,3781655⟩,
  ⟨3498144,3781583⟩,
  ⟨3498067,3781511⟩,
  ⟨3497989,3781439⟩,
  ⟨3497912,3781367⟩,
  ⟨3497835,3781295⟩,
  ⟨3497757,3781223⟩,
  ⟨3497680,3781151⟩,
  ⟨3497602,3781079⟩,
  ⟨3497525,3781008⟩,
  ⟨3497448,3780936⟩,
  ⟨3497370,3780864⟩,
  ⟨3497293,3780792⟩,
  ⟨3497216,3780720⟩,
  ⟨3497138,3780649⟩,
  ⟨3497061,3780577⟩,
  ⟨3496984,3780505⟩,
  ⟨3496906,3780433⟩,
  ⟨3496829,3780361⟩,
  ⟨3496752,3780290⟩,
  ⟨3496675,3780218⟩,
  ⟨3496597,3780146⟩,
  ⟨3496520,3780074⟩
]

theorem screenA111900Block06912_06944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06912 screenA111900Boundary06944 screenA111900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6912 screenA111900Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06944_06976 : List CellEndpoint := [
  ⟨3496443,3780003⟩,
  ⟨3496366,3779931⟩,
  ⟨3496288,3779859⟩,
  ⟨3496211,3779788⟩,
  ⟨3496134,3779716⟩,
  ⟨3496057,3779644⟩,
  ⟨3495979,3779573⟩,
  ⟨3495902,3779501⟩,
  ⟨3495825,3779429⟩,
  ⟨3495748,3779358⟩,
  ⟨3495671,3779286⟩,
  ⟨3495594,3779214⟩,
  ⟨3495517,3779143⟩,
  ⟨3495439,3779071⟩,
  ⟨3495362,3779000⟩,
  ⟨3495285,3778928⟩,
  ⟨3495208,3778857⟩,
  ⟨3495131,3778785⟩,
  ⟨3495054,3778713⟩,
  ⟨3494977,3778642⟩,
  ⟨3494900,3778570⟩,
  ⟨3494823,3778499⟩,
  ⟨3494746,3778427⟩,
  ⟨3494669,3778356⟩,
  ⟨3494592,3778284⟩,
  ⟨3494515,3778213⟩,
  ⟨3494438,3778141⟩,
  ⟨3494361,3778070⟩,
  ⟨3494284,3777998⟩,
  ⟨3494207,3777927⟩,
  ⟨3494130,3777856⟩,
  ⟨3494053,3777784⟩
]

theorem screenA111900Block06944_06976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06944 screenA111900Boundary06976 screenA111900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6944 screenA111900Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06976_07008 : List CellEndpoint := [
  ⟨3493976,3777713⟩,
  ⟨3493899,3777641⟩,
  ⟨3493822,3777570⟩,
  ⟨3493745,3777498⟩,
  ⟨3493668,3777427⟩,
  ⟨3493591,3777356⟩,
  ⟨3493514,3777284⟩,
  ⟨3493437,3777213⟩,
  ⟨3493361,3777142⟩,
  ⟨3493284,3777070⟩,
  ⟨3493207,3776999⟩,
  ⟨3493130,3776928⟩,
  ⟨3493053,3776856⟩,
  ⟨3492976,3776785⟩,
  ⟨3492899,3776714⟩,
  ⟨3492823,3776642⟩,
  ⟨3492746,3776571⟩,
  ⟨3492669,3776500⟩,
  ⟨3492592,3776429⟩,
  ⟨3492516,3776357⟩,
  ⟨3492439,3776286⟩,
  ⟨3492362,3776215⟩,
  ⟨3492285,3776144⟩,
  ⟨3492209,3776072⟩,
  ⟨3492132,3776001⟩,
  ⟨3492055,3775930⟩,
  ⟨3491978,3775859⟩,
  ⟨3491902,3775788⟩,
  ⟨3491825,3775716⟩,
  ⟨3491748,3775645⟩,
  ⟨3491672,3775574⟩,
  ⟨3491595,3775503⟩
]

theorem screenA111900Block06976_07008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06976 screenA111900Boundary07008 screenA111900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6976 screenA111900Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07008_07040 : List CellEndpoint := [
  ⟨3491518,3775432⟩,
  ⟨3491442,3775361⟩,
  ⟨3491365,3775290⟩,
  ⟨3491288,3775218⟩,
  ⟨3491212,3775147⟩,
  ⟨3491135,3775076⟩,
  ⟨3491058,3775005⟩,
  ⟨3490982,3774934⟩,
  ⟨3490905,3774863⟩,
  ⟨3490829,3774792⟩,
  ⟨3490752,3774721⟩,
  ⟨3490676,3774650⟩,
  ⟨3490599,3774579⟩,
  ⟨3490522,3774508⟩,
  ⟨3490446,3774437⟩,
  ⟨3490369,3774366⟩,
  ⟨3490293,3774295⟩,
  ⟨3490216,3774224⟩,
  ⟨3490140,3774153⟩,
  ⟨3490063,3774082⟩,
  ⟨3489987,3774011⟩,
  ⟨3489910,3773940⟩,
  ⟨3489834,3773869⟩,
  ⟨3489758,3773798⟩,
  ⟨3489681,3773727⟩,
  ⟨3489605,3773656⟩,
  ⟨3489528,3773585⟩,
  ⟨3489452,3773514⟩,
  ⟨3489375,3773444⟩,
  ⟨3489299,3773373⟩,
  ⟨3489223,3773302⟩,
  ⟨3489146,3773231⟩
]

theorem screenA111900Block07008_07040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07008 screenA111900Boundary07040 screenA111900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7008 screenA111900Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07040_07072 : List CellEndpoint := [
  ⟨3489070,3773160⟩,
  ⟨3488994,3773089⟩,
  ⟨3488917,3773018⟩,
  ⟨3488841,3772948⟩,
  ⟨3488765,3772877⟩,
  ⟨3488688,3772806⟩,
  ⟨3488612,3772735⟩,
  ⟨3488536,3772664⟩,
  ⟨3488459,3772594⟩,
  ⟨3488383,3772523⟩,
  ⟨3488307,3772452⟩,
  ⟨3488231,3772381⟩,
  ⟨3488154,3772311⟩,
  ⟨3488078,3772240⟩,
  ⟨3488002,3772169⟩,
  ⟨3487926,3772098⟩,
  ⟨3487849,3772028⟩,
  ⟨3487773,3771957⟩,
  ⟨3487697,3771886⟩,
  ⟨3487621,3771816⟩,
  ⟨3487545,3771745⟩,
  ⟨3487468,3771674⟩,
  ⟨3487392,3771604⟩,
  ⟨3487316,3771533⟩,
  ⟨3487240,3771462⟩,
  ⟨3487164,3771392⟩,
  ⟨3487088,3771321⟩,
  ⟨3487012,3771250⟩,
  ⟨3486935,3771180⟩,
  ⟨3486859,3771109⟩,
  ⟨3486783,3771039⟩,
  ⟨3486707,3770968⟩
]

theorem screenA111900Block07040_07072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07040 screenA111900Boundary07072 screenA111900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7040 screenA111900Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07072_07104 : List CellEndpoint := [
  ⟨3486631,3770897⟩,
  ⟨3486555,3770827⟩,
  ⟨3486479,3770756⟩,
  ⟨3486403,3770686⟩,
  ⟨3486327,3770615⟩,
  ⟨3486251,3770545⟩,
  ⟨3486175,3770474⟩,
  ⟨3486099,3770404⟩,
  ⟨3486023,3770333⟩,
  ⟨3485947,3770263⟩,
  ⟨3485871,3770192⟩,
  ⟨3485795,3770122⟩,
  ⟨3485719,3770051⟩,
  ⟨3485643,3769981⟩,
  ⟨3485567,3769910⟩,
  ⟨3485491,3769840⟩,
  ⟨3485415,3769770⟩,
  ⟨3485339,3769699⟩,
  ⟨3485263,3769629⟩,
  ⟨3485187,3769558⟩,
  ⟨3485112,3769488⟩,
  ⟨3485036,3769417⟩,
  ⟨3484960,3769347⟩,
  ⟨3484884,3769277⟩,
  ⟨3484808,3769206⟩,
  ⟨3484732,3769136⟩,
  ⟨3484656,3769066⟩,
  ⟨3484581,3768995⟩,
  ⟨3484505,3768925⟩,
  ⟨3484429,3768855⟩,
  ⟨3484353,3768784⟩,
  ⟨3484277,3768714⟩
]

theorem screenA111900Block07072_07104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07072 screenA111900Boundary07104 screenA111900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7072 screenA111900Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07104_07136 : List CellEndpoint := [
  ⟨3484202,3768644⟩,
  ⟨3484126,3768574⟩,
  ⟨3484050,3768503⟩,
  ⟨3483974,3768433⟩,
  ⟨3483898,3768363⟩,
  ⟨3483823,3768293⟩,
  ⟨3483747,3768222⟩,
  ⟨3483671,3768152⟩,
  ⟨3483596,3768082⟩,
  ⟨3483520,3768012⟩,
  ⟨3483444,3767941⟩,
  ⟨3483368,3767871⟩,
  ⟨3483293,3767801⟩,
  ⟨3483217,3767731⟩,
  ⟨3483141,3767661⟩,
  ⟨3483066,3767591⟩,
  ⟨3482990,3767520⟩,
  ⟨3482914,3767450⟩,
  ⟨3482839,3767380⟩,
  ⟨3482763,3767310⟩,
  ⟨3482688,3767240⟩,
  ⟨3482612,3767170⟩,
  ⟨3482536,3767100⟩,
  ⟨3482461,3767030⟩,
  ⟨3482385,3766959⟩,
  ⟨3482310,3766889⟩,
  ⟨3482234,3766819⟩,
  ⟨3482159,3766749⟩,
  ⟨3482083,3766679⟩,
  ⟨3482007,3766609⟩,
  ⟨3481932,3766539⟩,
  ⟨3481856,3766469⟩
]

theorem screenA111900Block07104_07136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07104 screenA111900Boundary07136 screenA111900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7104 screenA111900Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07136_07168 : List CellEndpoint := [
  ⟨3481781,3766399⟩,
  ⟨3481705,3766329⟩,
  ⟨3481630,3766259⟩,
  ⟨3481554,3766189⟩,
  ⟨3481479,3766119⟩,
  ⟨3481404,3766049⟩,
  ⟨3481328,3765979⟩,
  ⟨3481253,3765909⟩,
  ⟨3481177,3765839⟩,
  ⟨3481102,3765769⟩,
  ⟨3481026,3765699⟩,
  ⟨3480951,3765630⟩,
  ⟨3480876,3765560⟩,
  ⟨3480800,3765490⟩,
  ⟨3480725,3765420⟩,
  ⟨3480649,3765350⟩,
  ⟨3480574,3765280⟩,
  ⟨3480499,3765210⟩,
  ⟨3480423,3765140⟩,
  ⟨3480348,3765071⟩,
  ⟨3480273,3765001⟩,
  ⟨3480197,3764931⟩,
  ⟨3480122,3764861⟩,
  ⟨3480047,3764791⟩,
  ⟨3479971,3764721⟩,
  ⟨3479896,3764652⟩,
  ⟨3479821,3764582⟩,
  ⟨3479746,3764512⟩,
  ⟨3479670,3764442⟩,
  ⟨3479595,3764373⟩,
  ⟨3479520,3764303⟩,
  ⟨3479445,3764233⟩
]

theorem screenA111900Block07136_07168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07136 screenA111900Boundary07168 screenA111900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7136 screenA111900Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06656_06720 : List CellEndpoint := screenA111900Rows06656_06688++screenA111900Rows06688_06720
theorem screenA111900Block06656_06720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06656 screenA111900Boundary06720 screenA111900Rows06656_06720 :=
  screenA111900Block06656_06688.append screenA111900Block06688_06720

def screenA111900Rows06720_06784 : List CellEndpoint := screenA111900Rows06720_06752++screenA111900Rows06752_06784
theorem screenA111900Block06720_06784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06720 screenA111900Boundary06784 screenA111900Rows06720_06784 :=
  screenA111900Block06720_06752.append screenA111900Block06752_06784

def screenA111900Rows06656_06784 : List CellEndpoint := screenA111900Rows06656_06720++screenA111900Rows06720_06784
theorem screenA111900Block06656_06784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06656 screenA111900Boundary06784 screenA111900Rows06656_06784 :=
  screenA111900Block06656_06720.append screenA111900Block06720_06784

def screenA111900Rows06784_06848 : List CellEndpoint := screenA111900Rows06784_06816++screenA111900Rows06816_06848
theorem screenA111900Block06784_06848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06784 screenA111900Boundary06848 screenA111900Rows06784_06848 :=
  screenA111900Block06784_06816.append screenA111900Block06816_06848

def screenA111900Rows06848_06912 : List CellEndpoint := screenA111900Rows06848_06880++screenA111900Rows06880_06912
theorem screenA111900Block06848_06912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06848 screenA111900Boundary06912 screenA111900Rows06848_06912 :=
  screenA111900Block06848_06880.append screenA111900Block06880_06912

def screenA111900Rows06784_06912 : List CellEndpoint := screenA111900Rows06784_06848++screenA111900Rows06848_06912
theorem screenA111900Block06784_06912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06784 screenA111900Boundary06912 screenA111900Rows06784_06912 :=
  screenA111900Block06784_06848.append screenA111900Block06848_06912

def screenA111900Rows06656_06912 : List CellEndpoint := screenA111900Rows06656_06784++screenA111900Rows06784_06912
theorem screenA111900Block06656_06912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06656 screenA111900Boundary06912 screenA111900Rows06656_06912 :=
  screenA111900Block06656_06784.append screenA111900Block06784_06912

def screenA111900Rows06912_06976 : List CellEndpoint := screenA111900Rows06912_06944++screenA111900Rows06944_06976
theorem screenA111900Block06912_06976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06912 screenA111900Boundary06976 screenA111900Rows06912_06976 :=
  screenA111900Block06912_06944.append screenA111900Block06944_06976

def screenA111900Rows06976_07040 : List CellEndpoint := screenA111900Rows06976_07008++screenA111900Rows07008_07040
theorem screenA111900Block06976_07040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06976 screenA111900Boundary07040 screenA111900Rows06976_07040 :=
  screenA111900Block06976_07008.append screenA111900Block07008_07040

def screenA111900Rows06912_07040 : List CellEndpoint := screenA111900Rows06912_06976++screenA111900Rows06976_07040
theorem screenA111900Block06912_07040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06912 screenA111900Boundary07040 screenA111900Rows06912_07040 :=
  screenA111900Block06912_06976.append screenA111900Block06976_07040

def screenA111900Rows07040_07104 : List CellEndpoint := screenA111900Rows07040_07072++screenA111900Rows07072_07104
theorem screenA111900Block07040_07104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07040 screenA111900Boundary07104 screenA111900Rows07040_07104 :=
  screenA111900Block07040_07072.append screenA111900Block07072_07104

def screenA111900Rows07104_07168 : List CellEndpoint := screenA111900Rows07104_07136++screenA111900Rows07136_07168
theorem screenA111900Block07104_07168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07104 screenA111900Boundary07168 screenA111900Rows07104_07168 :=
  screenA111900Block07104_07136.append screenA111900Block07136_07168

def screenA111900Rows07040_07168 : List CellEndpoint := screenA111900Rows07040_07104++screenA111900Rows07104_07168
theorem screenA111900Block07040_07168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07040 screenA111900Boundary07168 screenA111900Rows07040_07168 :=
  screenA111900Block07040_07104.append screenA111900Block07104_07168

def screenA111900Rows06912_07168 : List CellEndpoint := screenA111900Rows06912_07040++screenA111900Rows07040_07168
theorem screenA111900Block06912_07168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06912 screenA111900Boundary07168 screenA111900Rows06912_07168 :=
  screenA111900Block06912_07040.append screenA111900Block07040_07168

def screenA111900Rows06656_07168 : List CellEndpoint := screenA111900Rows06656_06912++screenA111900Rows06912_07168
theorem screenA111900Block06656_07168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06656 screenA111900Boundary07168 screenA111900Rows06656_07168 :=
  screenA111900Block06656_06912.append screenA111900Block06912_07168

end V8.RealModel.ScreenGrid
