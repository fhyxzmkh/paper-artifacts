import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows06656_06688 : List CellEndpoint := [
  ⟨3505901,3788789⟩,
  ⟨3505821,3788715⟩,
  ⟨3505741,3788640⟩,
  ⟨3505660,3788565⟩,
  ⟨3505580,3788491⟩,
  ⟨3505500,3788416⟩,
  ⟨3505419,3788341⟩,
  ⟨3505339,3788267⟩,
  ⟨3505259,3788192⟩,
  ⟨3505179,3788118⟩,
  ⟨3505098,3788043⟩,
  ⟨3505018,3787969⟩,
  ⟨3504938,3787894⟩,
  ⟨3504858,3787819⟩,
  ⟨3504777,3787745⟩,
  ⟨3504697,3787670⟩,
  ⟨3504617,3787596⟩,
  ⟨3504537,3787521⟩,
  ⟨3504457,3787447⟩,
  ⟨3504376,3787372⟩,
  ⟨3504296,3787298⟩,
  ⟨3504216,3787224⟩,
  ⟨3504136,3787149⟩,
  ⟨3504056,3787075⟩,
  ⟨3503976,3787000⟩,
  ⟨3503896,3786926⟩,
  ⟨3503816,3786851⟩,
  ⟨3503735,3786777⟩,
  ⟨3503655,3786703⟩,
  ⟨3503575,3786628⟩,
  ⟨3503495,3786554⟩,
  ⟨3503415,3786479⟩
]

theorem screenA106600Block06656_06688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06656 screenA106600Boundary06688 screenA106600Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6656 screenA106600Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06688_06720 : List CellEndpoint := [
  ⟨3503335,3786405⟩,
  ⟨3503255,3786331⟩,
  ⟨3503175,3786256⟩,
  ⟨3503095,3786182⟩,
  ⟨3503015,3786108⟩,
  ⟨3502935,3786034⟩,
  ⟨3502855,3785959⟩,
  ⟨3502775,3785885⟩,
  ⟨3502695,3785811⟩,
  ⟨3502615,3785736⟩,
  ⟨3502535,3785662⟩,
  ⟨3502455,3785588⟩,
  ⟨3502375,3785514⟩,
  ⟨3502296,3785439⟩,
  ⟨3502216,3785365⟩,
  ⟨3502136,3785291⟩,
  ⟨3502056,3785217⟩,
  ⟨3501976,3785143⟩,
  ⟨3501896,3785069⟩,
  ⟨3501816,3784994⟩,
  ⟨3501736,3784920⟩,
  ⟨3501657,3784846⟩,
  ⟨3501577,3784772⟩,
  ⟨3501497,3784698⟩,
  ⟨3501417,3784624⟩,
  ⟨3501337,3784550⟩,
  ⟨3501258,3784476⟩,
  ⟨3501178,3784401⟩,
  ⟨3501098,3784327⟩,
  ⟨3501018,3784253⟩,
  ⟨3500939,3784179⟩,
  ⟨3500859,3784105⟩
]

theorem screenA106600Block06688_06720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06688 screenA106600Boundary06720 screenA106600Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6688 screenA106600Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06720_06752 : List CellEndpoint := [
  ⟨3500779,3784031⟩,
  ⟨3500699,3783957⟩,
  ⟨3500620,3783883⟩,
  ⟨3500540,3783809⟩,
  ⟨3500460,3783735⟩,
  ⟨3500381,3783661⟩,
  ⟨3500301,3783587⟩,
  ⟨3500221,3783513⟩,
  ⟨3500142,3783439⟩,
  ⟨3500062,3783365⟩,
  ⟨3499983,3783291⟩,
  ⟨3499903,3783217⟩,
  ⟨3499823,3783143⟩,
  ⟨3499744,3783070⟩,
  ⟨3499664,3782996⟩,
  ⟨3499585,3782922⟩,
  ⟨3499505,3782848⟩,
  ⟨3499425,3782774⟩,
  ⟨3499346,3782700⟩,
  ⟨3499266,3782626⟩,
  ⟨3499187,3782552⟩,
  ⟨3499107,3782479⟩,
  ⟨3499028,3782405⟩,
  ⟨3498948,3782331⟩,
  ⟨3498869,3782257⟩,
  ⟨3498789,3782183⟩,
  ⟨3498710,3782110⟩,
  ⟨3498630,3782036⟩,
  ⟨3498551,3781962⟩,
  ⟨3498472,3781888⟩,
  ⟨3498392,3781815⟩,
  ⟨3498313,3781741⟩
]

theorem screenA106600Block06720_06752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06720 screenA106600Boundary06752 screenA106600Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6720 screenA106600Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06752_06784 : List CellEndpoint := [
  ⟨3498233,3781667⟩,
  ⟨3498154,3781593⟩,
  ⟨3498075,3781520⟩,
  ⟨3497995,3781446⟩,
  ⟨3497916,3781372⟩,
  ⟨3497836,3781299⟩,
  ⟨3497757,3781225⟩,
  ⟨3497678,3781151⟩,
  ⟨3497598,3781078⟩,
  ⟨3497519,3781004⟩,
  ⟨3497440,3780930⟩,
  ⟨3497361,3780857⟩,
  ⟨3497281,3780783⟩,
  ⟨3497202,3780710⟩,
  ⟨3497123,3780636⟩,
  ⟨3497043,3780562⟩,
  ⟨3496964,3780489⟩,
  ⟨3496885,3780415⟩,
  ⟨3496806,3780342⟩,
  ⟨3496727,3780268⟩,
  ⟨3496647,3780195⟩,
  ⟨3496568,3780121⟩,
  ⟨3496489,3780048⟩,
  ⟨3496410,3779974⟩,
  ⟨3496331,3779901⟩,
  ⟨3496252,3779827⟩,
  ⟨3496172,3779754⟩,
  ⟨3496093,3779680⟩,
  ⟨3496014,3779607⟩,
  ⟨3495935,3779533⟩,
  ⟨3495856,3779460⟩,
  ⟨3495777,3779386⟩
]

theorem screenA106600Block06752_06784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06752 screenA106600Boundary06784 screenA106600Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6752 screenA106600Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06784_06816 : List CellEndpoint := [
  ⟨3495698,3779313⟩,
  ⟨3495619,3779239⟩,
  ⟨3495540,3779166⟩,
  ⟨3495461,3779093⟩,
  ⟨3495381,3779019⟩,
  ⟨3495302,3778946⟩,
  ⟨3495223,3778873⟩,
  ⟨3495144,3778799⟩,
  ⟨3495065,3778726⟩,
  ⟨3494986,3778653⟩,
  ⟨3494907,3778579⟩,
  ⟨3494828,3778506⟩,
  ⟨3494749,3778433⟩,
  ⟨3494670,3778359⟩,
  ⟨3494592,3778286⟩,
  ⟨3494513,3778213⟩,
  ⟨3494434,3778139⟩,
  ⟨3494355,3778066⟩,
  ⟨3494276,3777993⟩,
  ⟨3494197,3777920⟩,
  ⟨3494118,3777846⟩,
  ⟨3494039,3777773⟩,
  ⟨3493960,3777700⟩,
  ⟨3493881,3777627⟩,
  ⟨3493803,3777554⟩,
  ⟨3493724,3777480⟩,
  ⟨3493645,3777407⟩,
  ⟨3493566,3777334⟩,
  ⟨3493487,3777261⟩,
  ⟨3493408,3777188⟩,
  ⟨3493330,3777115⟩,
  ⟨3493251,3777042⟩
]

theorem screenA106600Block06784_06816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06784 screenA106600Boundary06816 screenA106600Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6784 screenA106600Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06816_06848 : List CellEndpoint := [
  ⟨3493172,3776968⟩,
  ⟨3493093,3776895⟩,
  ⟨3493015,3776822⟩,
  ⟨3492936,3776749⟩,
  ⟨3492857,3776676⟩,
  ⟨3492778,3776603⟩,
  ⟨3492700,3776530⟩,
  ⟨3492621,3776457⟩,
  ⟨3492542,3776384⟩,
  ⟨3492464,3776311⟩,
  ⟨3492385,3776238⟩,
  ⟨3492306,3776165⟩,
  ⟨3492228,3776092⟩,
  ⟨3492149,3776019⟩,
  ⟨3492070,3775946⟩,
  ⟨3491992,3775873⟩,
  ⟨3491913,3775800⟩,
  ⟨3491834,3775727⟩,
  ⟨3491756,3775654⟩,
  ⟨3491677,3775581⟩,
  ⟨3491599,3775508⟩,
  ⟨3491520,3775435⟩,
  ⟨3491441,3775362⟩,
  ⟨3491363,3775289⟩,
  ⟨3491284,3775217⟩,
  ⟨3491206,3775144⟩,
  ⟨3491127,3775071⟩,
  ⟨3491049,3774998⟩,
  ⟨3490970,3774925⟩,
  ⟨3490892,3774852⟩,
  ⟨3490813,3774779⟩,
  ⟨3490735,3774707⟩
]

theorem screenA106600Block06816_06848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06816 screenA106600Boundary06848 screenA106600Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6816 screenA106600Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06848_06880 : List CellEndpoint := [
  ⟨3490656,3774634⟩,
  ⟨3490578,3774561⟩,
  ⟨3490499,3774488⟩,
  ⟨3490421,3774415⟩,
  ⟨3490343,3774343⟩,
  ⟨3490264,3774270⟩,
  ⟨3490186,3774197⟩,
  ⟨3490107,3774124⟩,
  ⟨3490029,3774052⟩,
  ⟨3489951,3773979⟩,
  ⟨3489872,3773906⟩,
  ⟨3489794,3773833⟩,
  ⟨3489715,3773761⟩,
  ⟨3489637,3773688⟩,
  ⟨3489559,3773615⟩,
  ⟨3489480,3773543⟩,
  ⟨3489402,3773470⟩,
  ⟨3489324,3773397⟩,
  ⟨3489246,3773325⟩,
  ⟨3489167,3773252⟩,
  ⟨3489089,3773179⟩,
  ⟨3489011,3773107⟩,
  ⟨3488932,3773034⟩,
  ⟨3488854,3772962⟩,
  ⟨3488776,3772889⟩,
  ⟨3488698,3772816⟩,
  ⟨3488619,3772744⟩,
  ⟨3488541,3772671⟩,
  ⟨3488463,3772599⟩,
  ⟨3488385,3772526⟩,
  ⟨3488307,3772454⟩,
  ⟨3488229,3772381⟩
]

theorem screenA106600Block06848_06880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06848 screenA106600Boundary06880 screenA106600Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6848 screenA106600Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06880_06912 : List CellEndpoint := [
  ⟨3488150,3772309⟩,
  ⟨3488072,3772236⟩,
  ⟨3487994,3772164⟩,
  ⟨3487916,3772091⟩,
  ⟨3487838,3772019⟩,
  ⟨3487760,3771946⟩,
  ⟨3487682,3771874⟩,
  ⟨3487604,3771801⟩,
  ⟨3487525,3771729⟩,
  ⟨3487447,3771656⟩,
  ⟨3487369,3771584⟩,
  ⟨3487291,3771512⟩,
  ⟨3487213,3771439⟩,
  ⟨3487135,3771367⟩,
  ⟨3487057,3771294⟩,
  ⟨3486979,3771222⟩,
  ⟨3486901,3771150⟩,
  ⟨3486823,3771077⟩,
  ⟨3486745,3771005⟩,
  ⟨3486667,3770933⟩,
  ⟨3486589,3770860⟩,
  ⟨3486511,3770788⟩,
  ⟨3486433,3770716⟩,
  ⟨3486355,3770643⟩,
  ⟨3486277,3770571⟩,
  ⟨3486199,3770499⟩,
  ⟨3486122,3770426⟩,
  ⟨3486044,3770354⟩,
  ⟨3485966,3770282⟩,
  ⟨3485888,3770210⟩,
  ⟨3485810,3770137⟩,
  ⟨3485732,3770065⟩
]

theorem screenA106600Block06880_06912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06880 screenA106600Boundary06912 screenA106600Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6880 screenA106600Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06912_06944 : List CellEndpoint := [
  ⟨3485654,3769993⟩,
  ⟨3485576,3769921⟩,
  ⟨3485499,3769849⟩,
  ⟨3485421,3769776⟩,
  ⟨3485343,3769704⟩,
  ⟨3485265,3769632⟩,
  ⟨3485187,3769560⟩,
  ⟨3485110,3769488⟩,
  ⟨3485032,3769416⟩,
  ⟨3484954,3769343⟩,
  ⟨3484876,3769271⟩,
  ⟨3484798,3769199⟩,
  ⟨3484721,3769127⟩,
  ⟨3484643,3769055⟩,
  ⟨3484565,3768983⟩,
  ⟨3484488,3768911⟩,
  ⟨3484410,3768839⟩,
  ⟨3484332,3768767⟩,
  ⟨3484254,3768695⟩,
  ⟨3484177,3768623⟩,
  ⟨3484099,3768551⟩,
  ⟨3484021,3768479⟩,
  ⟨3483944,3768407⟩,
  ⟨3483866,3768335⟩,
  ⟨3483788,3768263⟩,
  ⟨3483711,3768191⟩,
  ⟨3483633,3768119⟩,
  ⟨3483556,3768047⟩,
  ⟨3483478,3767975⟩,
  ⟨3483400,3767903⟩,
  ⟨3483323,3767831⟩,
  ⟨3483245,3767759⟩
]

theorem screenA106600Block06912_06944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06912 screenA106600Boundary06944 screenA106600Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6912 screenA106600Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06944_06976 : List CellEndpoint := [
  ⟨3483168,3767687⟩,
  ⟨3483090,3767615⟩,
  ⟨3483013,3767543⟩,
  ⟨3482935,3767471⟩,
  ⟨3482858,3767399⟩,
  ⟨3482780,3767327⟩,
  ⟨3482703,3767255⟩,
  ⟨3482625,3767184⟩,
  ⟨3482548,3767112⟩,
  ⟨3482470,3767040⟩,
  ⟨3482393,3766968⟩,
  ⟨3482315,3766896⟩,
  ⟨3482238,3766824⟩,
  ⟨3482160,3766753⟩,
  ⟨3482083,3766681⟩,
  ⟨3482005,3766609⟩,
  ⟨3481928,3766537⟩,
  ⟨3481851,3766466⟩,
  ⟨3481773,3766394⟩,
  ⟨3481696,3766322⟩,
  ⟨3481618,3766250⟩,
  ⟨3481541,3766179⟩,
  ⟨3481464,3766107⟩,
  ⟨3481386,3766035⟩,
  ⟨3481309,3765963⟩,
  ⟨3481232,3765892⟩,
  ⟨3481154,3765820⟩,
  ⟨3481077,3765748⟩,
  ⟨3481000,3765677⟩,
  ⟨3480923,3765605⟩,
  ⟨3480845,3765533⟩,
  ⟨3480768,3765462⟩
]

theorem screenA106600Block06944_06976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06944 screenA106600Boundary06976 screenA106600Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6944 screenA106600Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06976_07008 : List CellEndpoint := [
  ⟨3480691,3765390⟩,
  ⟨3480613,3765318⟩,
  ⟨3480536,3765247⟩,
  ⟨3480459,3765175⟩,
  ⟨3480382,3765104⟩,
  ⟨3480305,3765032⟩,
  ⟨3480227,3764960⟩,
  ⟨3480150,3764889⟩,
  ⟨3480073,3764817⟩,
  ⟨3479996,3764746⟩,
  ⟨3479919,3764674⟩,
  ⟨3479841,3764603⟩,
  ⟨3479764,3764531⟩,
  ⟨3479687,3764460⟩,
  ⟨3479610,3764388⟩,
  ⟨3479533,3764317⟩,
  ⟨3479456,3764245⟩,
  ⟨3479379,3764174⟩,
  ⟨3479302,3764102⟩,
  ⟨3479224,3764031⟩,
  ⟨3479147,3763959⟩,
  ⟨3479070,3763888⟩,
  ⟨3478993,3763816⟩,
  ⟨3478916,3763745⟩,
  ⟨3478839,3763674⟩,
  ⟨3478762,3763602⟩,
  ⟨3478685,3763531⟩,
  ⟨3478608,3763459⟩,
  ⟨3478531,3763388⟩,
  ⟨3478454,3763317⟩,
  ⟨3478377,3763245⟩,
  ⟨3478300,3763174⟩
]

theorem screenA106600Block06976_07008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06976 screenA106600Boundary07008 screenA106600Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6976 screenA106600Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07008_07040 : List CellEndpoint := [
  ⟨3478223,3763102⟩,
  ⟨3478146,3763031⟩,
  ⟨3478069,3762960⟩,
  ⟨3477992,3762889⟩,
  ⟨3477915,3762817⟩,
  ⟨3477838,3762746⟩,
  ⟨3477762,3762675⟩,
  ⟨3477685,3762603⟩,
  ⟨3477608,3762532⟩,
  ⟨3477531,3762461⟩,
  ⟨3477454,3762390⟩,
  ⟨3477377,3762318⟩,
  ⟨3477300,3762247⟩,
  ⟨3477223,3762176⟩,
  ⟨3477147,3762105⟩,
  ⟨3477070,3762033⟩,
  ⟨3476993,3761962⟩,
  ⟨3476916,3761891⟩,
  ⟨3476839,3761820⟩,
  ⟨3476763,3761749⟩,
  ⟨3476686,3761677⟩,
  ⟨3476609,3761606⟩,
  ⟨3476532,3761535⟩,
  ⟨3476455,3761464⟩,
  ⟨3476379,3761393⟩,
  ⟨3476302,3761322⟩,
  ⟨3476225,3761251⟩,
  ⟨3476149,3761180⟩,
  ⟨3476072,3761108⟩,
  ⟨3475995,3761037⟩,
  ⟨3475918,3760966⟩,
  ⟨3475842,3760895⟩
]

theorem screenA106600Block07008_07040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07008 screenA106600Boundary07040 screenA106600Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7008 screenA106600Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07040_07072 : List CellEndpoint := [
  ⟨3475765,3760824⟩,
  ⟨3475688,3760753⟩,
  ⟨3475612,3760682⟩,
  ⟨3475535,3760611⟩,
  ⟨3475458,3760540⟩,
  ⟨3475382,3760469⟩,
  ⟨3475305,3760398⟩,
  ⟨3475229,3760327⟩,
  ⟨3475152,3760256⟩,
  ⟨3475075,3760185⟩,
  ⟨3474999,3760114⟩,
  ⟨3474922,3760043⟩,
  ⟨3474846,3759972⟩,
  ⟨3474769,3759901⟩,
  ⟨3474693,3759830⟩,
  ⟨3474616,3759759⟩,
  ⟨3474539,3759688⟩,
  ⟨3474463,3759617⟩,
  ⟨3474386,3759547⟩,
  ⟨3474310,3759476⟩,
  ⟨3474233,3759405⟩,
  ⟨3474157,3759334⟩,
  ⟨3474080,3759263⟩,
  ⟨3474004,3759192⟩,
  ⟨3473928,3759121⟩,
  ⟨3473851,3759051⟩,
  ⟨3473775,3758980⟩,
  ⟨3473698,3758909⟩,
  ⟨3473622,3758838⟩,
  ⟨3473545,3758767⟩,
  ⟨3473469,3758696⟩,
  ⟨3473393,3758626⟩
]

theorem screenA106600Block07040_07072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07040 screenA106600Boundary07072 screenA106600Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7040 screenA106600Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07072_07104 : List CellEndpoint := [
  ⟨3473316,3758555⟩,
  ⟨3473240,3758484⟩,
  ⟨3473164,3758413⟩,
  ⟨3473087,3758343⟩,
  ⟨3473011,3758272⟩,
  ⟨3472934,3758201⟩,
  ⟨3472858,3758130⟩,
  ⟨3472782,3758060⟩,
  ⟨3472705,3757989⟩,
  ⟨3472629,3757918⟩,
  ⟨3472553,3757848⟩,
  ⟨3472477,3757777⟩,
  ⟨3472400,3757706⟩,
  ⟨3472324,3757636⟩,
  ⟨3472248,3757565⟩,
  ⟨3472172,3757494⟩,
  ⟨3472095,3757424⟩,
  ⟨3472019,3757353⟩,
  ⟨3471943,3757282⟩,
  ⟨3471867,3757212⟩,
  ⟨3471790,3757141⟩,
  ⟨3471714,3757071⟩,
  ⟨3471638,3757000⟩,
  ⟨3471562,3756929⟩,
  ⟨3471486,3756859⟩,
  ⟨3471409,3756788⟩,
  ⟨3471333,3756718⟩,
  ⟨3471257,3756647⟩,
  ⟨3471181,3756577⟩,
  ⟨3471105,3756506⟩,
  ⟨3471029,3756436⟩,
  ⟨3470953,3756365⟩
]

theorem screenA106600Block07072_07104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07072 screenA106600Boundary07104 screenA106600Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7072 screenA106600Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07104_07136 : List CellEndpoint := [
  ⟨3470877,3756295⟩,
  ⟨3470800,3756224⟩,
  ⟨3470724,3756154⟩,
  ⟨3470648,3756083⟩,
  ⟨3470572,3756013⟩,
  ⟨3470496,3755942⟩,
  ⟨3470420,3755872⟩,
  ⟨3470344,3755801⟩,
  ⟨3470268,3755731⟩,
  ⟨3470192,3755661⟩,
  ⟨3470116,3755590⟩,
  ⟨3470040,3755520⟩,
  ⟨3469964,3755449⟩,
  ⟨3469888,3755379⟩,
  ⟨3469812,3755309⟩,
  ⟨3469736,3755238⟩,
  ⟨3469660,3755168⟩,
  ⟨3469584,3755098⟩,
  ⟨3469508,3755027⟩,
  ⟨3469432,3754957⟩,
  ⟨3469356,3754887⟩,
  ⟨3469280,3754816⟩,
  ⟨3469205,3754746⟩,
  ⟨3469129,3754676⟩,
  ⟨3469053,3754605⟩,
  ⟨3468977,3754535⟩,
  ⟨3468901,3754465⟩,
  ⟨3468825,3754395⟩,
  ⟨3468749,3754324⟩,
  ⟨3468673,3754254⟩,
  ⟨3468598,3754184⟩,
  ⟨3468522,3754114⟩
]

theorem screenA106600Block07104_07136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07104 screenA106600Boundary07136 screenA106600Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7104 screenA106600Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07136_07168 : List CellEndpoint := [
  ⟨3468446,3754043⟩,
  ⟨3468370,3753973⟩,
  ⟨3468294,3753903⟩,
  ⟨3468219,3753833⟩,
  ⟨3468143,3753763⟩,
  ⟨3468067,3753692⟩,
  ⟨3467991,3753622⟩,
  ⟨3467916,3753552⟩,
  ⟨3467840,3753482⟩,
  ⟨3467764,3753412⟩,
  ⟨3467688,3753342⟩,
  ⟨3467613,3753272⟩,
  ⟨3467537,3753201⟩,
  ⟨3467461,3753131⟩,
  ⟨3467385,3753061⟩,
  ⟨3467310,3752991⟩,
  ⟨3467234,3752921⟩,
  ⟨3467158,3752851⟩,
  ⟨3467083,3752781⟩,
  ⟨3467007,3752711⟩,
  ⟨3466932,3752641⟩,
  ⟨3466856,3752571⟩,
  ⟨3466780,3752501⟩,
  ⟨3466705,3752431⟩,
  ⟨3466629,3752361⟩,
  ⟨3466553,3752291⟩,
  ⟨3466478,3752221⟩,
  ⟨3466402,3752151⟩,
  ⟨3466327,3752081⟩,
  ⟨3466251,3752011⟩,
  ⟨3466176,3751941⟩,
  ⟨3466100,3751871⟩
]

theorem screenA106600Block07136_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07136 screenA106600Boundary07168 screenA106600Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7136 screenA106600Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06656_06720 : List CellEndpoint := screenA106600Rows06656_06688++screenA106600Rows06688_06720
theorem screenA106600Block06656_06720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06656 screenA106600Boundary06720 screenA106600Rows06656_06720 :=
  screenA106600Block06656_06688.append screenA106600Block06688_06720

def screenA106600Rows06720_06784 : List CellEndpoint := screenA106600Rows06720_06752++screenA106600Rows06752_06784
theorem screenA106600Block06720_06784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06720 screenA106600Boundary06784 screenA106600Rows06720_06784 :=
  screenA106600Block06720_06752.append screenA106600Block06752_06784

def screenA106600Rows06656_06784 : List CellEndpoint := screenA106600Rows06656_06720++screenA106600Rows06720_06784
theorem screenA106600Block06656_06784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06656 screenA106600Boundary06784 screenA106600Rows06656_06784 :=
  screenA106600Block06656_06720.append screenA106600Block06720_06784

def screenA106600Rows06784_06848 : List CellEndpoint := screenA106600Rows06784_06816++screenA106600Rows06816_06848
theorem screenA106600Block06784_06848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06784 screenA106600Boundary06848 screenA106600Rows06784_06848 :=
  screenA106600Block06784_06816.append screenA106600Block06816_06848

def screenA106600Rows06848_06912 : List CellEndpoint := screenA106600Rows06848_06880++screenA106600Rows06880_06912
theorem screenA106600Block06848_06912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06848 screenA106600Boundary06912 screenA106600Rows06848_06912 :=
  screenA106600Block06848_06880.append screenA106600Block06880_06912

def screenA106600Rows06784_06912 : List CellEndpoint := screenA106600Rows06784_06848++screenA106600Rows06848_06912
theorem screenA106600Block06784_06912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06784 screenA106600Boundary06912 screenA106600Rows06784_06912 :=
  screenA106600Block06784_06848.append screenA106600Block06848_06912

def screenA106600Rows06656_06912 : List CellEndpoint := screenA106600Rows06656_06784++screenA106600Rows06784_06912
theorem screenA106600Block06656_06912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06656 screenA106600Boundary06912 screenA106600Rows06656_06912 :=
  screenA106600Block06656_06784.append screenA106600Block06784_06912

def screenA106600Rows06912_06976 : List CellEndpoint := screenA106600Rows06912_06944++screenA106600Rows06944_06976
theorem screenA106600Block06912_06976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06912 screenA106600Boundary06976 screenA106600Rows06912_06976 :=
  screenA106600Block06912_06944.append screenA106600Block06944_06976

def screenA106600Rows06976_07040 : List CellEndpoint := screenA106600Rows06976_07008++screenA106600Rows07008_07040
theorem screenA106600Block06976_07040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06976 screenA106600Boundary07040 screenA106600Rows06976_07040 :=
  screenA106600Block06976_07008.append screenA106600Block07008_07040

def screenA106600Rows06912_07040 : List CellEndpoint := screenA106600Rows06912_06976++screenA106600Rows06976_07040
theorem screenA106600Block06912_07040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06912 screenA106600Boundary07040 screenA106600Rows06912_07040 :=
  screenA106600Block06912_06976.append screenA106600Block06976_07040

def screenA106600Rows07040_07104 : List CellEndpoint := screenA106600Rows07040_07072++screenA106600Rows07072_07104
theorem screenA106600Block07040_07104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07040 screenA106600Boundary07104 screenA106600Rows07040_07104 :=
  screenA106600Block07040_07072.append screenA106600Block07072_07104

def screenA106600Rows07104_07168 : List CellEndpoint := screenA106600Rows07104_07136++screenA106600Rows07136_07168
theorem screenA106600Block07104_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07104 screenA106600Boundary07168 screenA106600Rows07104_07168 :=
  screenA106600Block07104_07136.append screenA106600Block07136_07168

def screenA106600Rows07040_07168 : List CellEndpoint := screenA106600Rows07040_07104++screenA106600Rows07104_07168
theorem screenA106600Block07040_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07040 screenA106600Boundary07168 screenA106600Rows07040_07168 :=
  screenA106600Block07040_07104.append screenA106600Block07104_07168

def screenA106600Rows06912_07168 : List CellEndpoint := screenA106600Rows06912_07040++screenA106600Rows07040_07168
theorem screenA106600Block06912_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06912 screenA106600Boundary07168 screenA106600Rows06912_07168 :=
  screenA106600Block06912_07040.append screenA106600Block07040_07168

def screenA106600Rows06656_07168 : List CellEndpoint := screenA106600Rows06656_06912++screenA106600Rows06912_07168
theorem screenA106600Block06656_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06656 screenA106600Boundary07168 screenA106600Rows06656_07168 :=
  screenA106600Block06656_06912.append screenA106600Block06912_07168

end V8.RealModel.ScreenGrid
