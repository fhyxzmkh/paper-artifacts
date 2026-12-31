import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows07168_07200 : List CellEndpoint := [
  ⟨3503768,3787098⟩,
  ⟨3503693,3787029⟩,
  ⟨3503618,3786960⟩,
  ⟨3503544,3786890⟩,
  ⟨3503469,3786821⟩,
  ⟨3503394,3786752⟩,
  ⟨3503319,3786682⟩,
  ⟨3503244,3786613⟩,
  ⟨3503170,3786544⟩,
  ⟨3503095,3786474⟩,
  ⟨3503020,3786405⟩,
  ⟨3502945,3786336⟩,
  ⟨3502870,3786267⟩,
  ⟨3502796,3786197⟩,
  ⟨3502721,3786128⟩,
  ⟨3502646,3786059⟩,
  ⟨3502571,3785990⟩,
  ⟨3502497,3785920⟩,
  ⟨3502422,3785851⟩,
  ⟨3502347,3785782⟩,
  ⟨3502273,3785713⟩,
  ⟨3502198,3785644⟩,
  ⟨3502123,3785574⟩,
  ⟨3502049,3785505⟩,
  ⟨3501974,3785436⟩,
  ⟨3501899,3785367⟩,
  ⟨3501825,3785298⟩,
  ⟨3501750,3785229⟩,
  ⟨3501675,3785160⟩,
  ⟨3501601,3785091⟩,
  ⟨3501526,3785021⟩,
  ⟨3501452,3784952⟩
]

theorem screenA121100Block07168_07200 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary07200 screenA121100Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7168 screenA121100Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07200_07232 : List CellEndpoint := [
  ⟨3501377,3784883⟩,
  ⟨3501302,3784814⟩,
  ⟨3501228,3784745⟩,
  ⟨3501153,3784676⟩,
  ⟨3501079,3784607⟩,
  ⟨3501004,3784538⟩,
  ⟨3500929,3784469⟩,
  ⟨3500855,3784400⟩,
  ⟨3500780,3784331⟩,
  ⟨3500706,3784262⟩,
  ⟨3500631,3784193⟩,
  ⟨3500557,3784124⟩,
  ⟨3500482,3784055⟩,
  ⟨3500408,3783986⟩,
  ⟨3500333,3783917⟩,
  ⟨3500259,3783848⟩,
  ⟨3500184,3783779⟩,
  ⟨3500110,3783710⟩,
  ⟨3500036,3783641⟩,
  ⟨3499961,3783572⟩,
  ⟨3499887,3783503⟩,
  ⟨3499812,3783434⟩,
  ⟨3499738,3783365⟩,
  ⟨3499663,3783297⟩,
  ⟨3499589,3783228⟩,
  ⟨3499515,3783159⟩,
  ⟨3499440,3783090⟩,
  ⟨3499366,3783021⟩,
  ⟨3499292,3782952⟩,
  ⟨3499217,3782883⟩,
  ⟨3499143,3782815⟩,
  ⟨3499069,3782746⟩
]

theorem screenA121100Block07200_07232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07200 screenA121100Boundary07232 screenA121100Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7200 screenA121100Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07232_07264 : List CellEndpoint := [
  ⟨3498994,3782677⟩,
  ⟨3498920,3782608⟩,
  ⟨3498846,3782539⟩,
  ⟨3498771,3782471⟩,
  ⟨3498697,3782402⟩,
  ⟨3498623,3782333⟩,
  ⟨3498548,3782264⟩,
  ⟨3498474,3782195⟩,
  ⟨3498400,3782127⟩,
  ⟨3498326,3782058⟩,
  ⟨3498251,3781989⟩,
  ⟨3498177,3781920⟩,
  ⟨3498103,3781852⟩,
  ⟨3498029,3781783⟩,
  ⟨3497955,3781714⟩,
  ⟨3497880,3781646⟩,
  ⟨3497806,3781577⟩,
  ⟨3497732,3781508⟩,
  ⟨3497658,3781440⟩,
  ⟨3497584,3781371⟩,
  ⟨3497510,3781302⟩,
  ⟨3497435,3781234⟩,
  ⟨3497361,3781165⟩,
  ⟨3497287,3781096⟩,
  ⟨3497213,3781028⟩,
  ⟨3497139,3780959⟩,
  ⟨3497065,3780891⟩,
  ⟨3496991,3780822⟩,
  ⟨3496917,3780753⟩,
  ⟨3496843,3780685⟩,
  ⟨3496768,3780616⟩,
  ⟨3496694,3780548⟩
]

theorem screenA121100Block07232_07264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07232 screenA121100Boundary07264 screenA121100Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7232 screenA121100Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07264_07296 : List CellEndpoint := [
  ⟨3496620,3780479⟩,
  ⟨3496546,3780411⟩,
  ⟨3496472,3780342⟩,
  ⟨3496398,3780274⟩,
  ⟨3496324,3780205⟩,
  ⟨3496250,3780137⟩,
  ⟨3496176,3780068⟩,
  ⟨3496102,3780000⟩,
  ⟨3496028,3779931⟩,
  ⟨3495954,3779863⟩,
  ⟨3495880,3779794⟩,
  ⟨3495806,3779726⟩,
  ⟨3495732,3779657⟩,
  ⟨3495659,3779589⟩,
  ⟨3495585,3779520⟩,
  ⟨3495511,3779452⟩,
  ⟨3495437,3779384⟩,
  ⟨3495363,3779315⟩,
  ⟨3495289,3779247⟩,
  ⟨3495215,3779178⟩,
  ⟨3495141,3779110⟩,
  ⟨3495067,3779042⟩,
  ⟨3494993,3778973⟩,
  ⟨3494920,3778905⟩,
  ⟨3494846,3778837⟩,
  ⟨3494772,3778768⟩,
  ⟨3494698,3778700⟩,
  ⟨3494624,3778632⟩,
  ⟨3494550,3778563⟩,
  ⟨3494477,3778495⟩,
  ⟨3494403,3778427⟩,
  ⟨3494329,3778358⟩
]

theorem screenA121100Block07264_07296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07264 screenA121100Boundary07296 screenA121100Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7264 screenA121100Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07296_07328 : List CellEndpoint := [
  ⟨3494255,3778290⟩,
  ⟨3494181,3778222⟩,
  ⟨3494108,3778153⟩,
  ⟨3494034,3778085⟩,
  ⟨3493960,3778017⟩,
  ⟨3493886,3777949⟩,
  ⟨3493813,3777880⟩,
  ⟨3493739,3777812⟩,
  ⟨3493665,3777744⟩,
  ⟨3493591,3777676⟩,
  ⟨3493518,3777608⟩,
  ⟨3493444,3777539⟩,
  ⟨3493370,3777471⟩,
  ⟨3493297,3777403⟩,
  ⟨3493223,3777335⟩,
  ⟨3493149,3777267⟩,
  ⟨3493076,3777199⟩,
  ⟨3493002,3777130⟩,
  ⟨3492928,3777062⟩,
  ⟨3492855,3776994⟩,
  ⟨3492781,3776926⟩,
  ⟨3492708,3776858⟩,
  ⟨3492634,3776790⟩,
  ⟨3492560,3776722⟩,
  ⟨3492487,3776654⟩,
  ⟨3492413,3776586⟩,
  ⟨3492340,3776518⟩,
  ⟨3492266,3776449⟩,
  ⟨3492193,3776381⟩,
  ⟨3492119,3776313⟩,
  ⟨3492046,3776245⟩,
  ⟨3491972,3776177⟩
]

theorem screenA121100Block07296_07328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07296 screenA121100Boundary07328 screenA121100Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7296 screenA121100Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07328_07360 : List CellEndpoint := [
  ⟨3491898,3776109⟩,
  ⟨3491825,3776041⟩,
  ⟨3491751,3775973⟩,
  ⟨3491678,3775905⟩,
  ⟨3491604,3775837⟩,
  ⟨3491531,3775769⟩,
  ⟨3491458,3775701⟩,
  ⟨3491384,3775633⟩,
  ⟨3491311,3775565⟩,
  ⟨3491237,3775497⟩,
  ⟨3491164,3775430⟩,
  ⟨3491090,3775362⟩,
  ⟨3491017,3775294⟩,
  ⟨3490944,3775226⟩,
  ⟨3490870,3775158⟩,
  ⟨3490797,3775090⟩,
  ⟨3490723,3775022⟩,
  ⟨3490650,3774954⟩,
  ⟨3490577,3774886⟩,
  ⟨3490503,3774818⟩,
  ⟨3490430,3774751⟩,
  ⟨3490357,3774683⟩,
  ⟨3490283,3774615⟩,
  ⟨3490210,3774547⟩,
  ⟨3490137,3774479⟩,
  ⟨3490063,3774411⟩,
  ⟨3489990,3774344⟩,
  ⟨3489917,3774276⟩,
  ⟨3489843,3774208⟩,
  ⟨3489770,3774140⟩,
  ⟨3489697,3774072⟩,
  ⟨3489624,3774005⟩
]

theorem screenA121100Block07328_07360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07328 screenA121100Boundary07360 screenA121100Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7328 screenA121100Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07360_07392 : List CellEndpoint := [
  ⟨3489550,3773937⟩,
  ⟨3489477,3773869⟩,
  ⟨3489404,3773801⟩,
  ⟨3489331,3773734⟩,
  ⟨3489258,3773666⟩,
  ⟨3489184,3773598⟩,
  ⟨3489111,3773531⟩,
  ⟨3489038,3773463⟩,
  ⟨3488965,3773395⟩,
  ⟨3488892,3773327⟩,
  ⟨3488818,3773260⟩,
  ⟨3488745,3773192⟩,
  ⟨3488672,3773124⟩,
  ⟨3488599,3773057⟩,
  ⟨3488526,3772989⟩,
  ⟨3488453,3772921⟩,
  ⟨3488380,3772854⟩,
  ⟨3488307,3772786⟩,
  ⟨3488233,3772719⟩,
  ⟨3488160,3772651⟩,
  ⟨3488087,3772583⟩,
  ⟨3488014,3772516⟩,
  ⟨3487941,3772448⟩,
  ⟨3487868,3772381⟩,
  ⟨3487795,3772313⟩,
  ⟨3487722,3772246⟩,
  ⟨3487649,3772178⟩,
  ⟨3487576,3772110⟩,
  ⟨3487503,3772043⟩,
  ⟨3487430,3771975⟩,
  ⟨3487357,3771908⟩,
  ⟨3487284,3771840⟩
]

theorem screenA121100Block07360_07392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07360 screenA121100Boundary07392 screenA121100Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7360 screenA121100Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07392_07424 : List CellEndpoint := [
  ⟨3487211,3771773⟩,
  ⟨3487138,3771705⟩,
  ⟨3487065,3771638⟩,
  ⟨3486992,3771570⟩,
  ⟨3486919,3771503⟩,
  ⟨3486846,3771435⟩,
  ⟨3486773,3771368⟩,
  ⟨3486700,3771301⟩,
  ⟨3486627,3771233⟩,
  ⟨3486554,3771166⟩,
  ⟨3486481,3771098⟩,
  ⟨3486408,3771031⟩,
  ⟨3486335,3770963⟩,
  ⟨3486263,3770896⟩,
  ⟨3486190,3770829⟩,
  ⟨3486117,3770761⟩,
  ⟨3486044,3770694⟩,
  ⟨3485971,3770627⟩,
  ⟨3485898,3770559⟩,
  ⟨3485825,3770492⟩,
  ⟨3485753,3770425⟩,
  ⟨3485680,3770357⟩,
  ⟨3485607,3770290⟩,
  ⟨3485534,3770223⟩,
  ⟨3485461,3770155⟩,
  ⟨3485388,3770088⟩,
  ⟨3485316,3770021⟩,
  ⟨3485243,3769953⟩,
  ⟨3485170,3769886⟩,
  ⟨3485097,3769819⟩,
  ⟨3485025,3769752⟩,
  ⟨3484952,3769684⟩
]

theorem screenA121100Block07392_07424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07392 screenA121100Boundary07424 screenA121100Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7392 screenA121100Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07424_07456 : List CellEndpoint := [
  ⟨3484879,3769617⟩,
  ⟨3484806,3769550⟩,
  ⟨3484734,3769483⟩,
  ⟨3484661,3769415⟩,
  ⟨3484588,3769348⟩,
  ⟨3484516,3769281⟩,
  ⟨3484443,3769214⟩,
  ⟨3484370,3769147⟩,
  ⟨3484298,3769079⟩,
  ⟨3484225,3769012⟩,
  ⟨3484152,3768945⟩,
  ⟨3484080,3768878⟩,
  ⟨3484007,3768811⟩,
  ⟨3483934,3768744⟩,
  ⟨3483862,3768677⟩,
  ⟨3483789,3768609⟩,
  ⟨3483717,3768542⟩,
  ⟨3483644,3768475⟩,
  ⟨3483571,3768408⟩,
  ⟨3483499,3768341⟩,
  ⟨3483426,3768274⟩,
  ⟨3483354,3768207⟩,
  ⟨3483281,3768140⟩,
  ⟨3483209,3768073⟩,
  ⟨3483136,3768006⟩,
  ⟨3483064,3767939⟩,
  ⟨3482991,3767872⟩,
  ⟨3482919,3767805⟩,
  ⟨3482846,3767737⟩,
  ⟨3482774,3767670⟩,
  ⟨3482701,3767603⟩,
  ⟨3482629,3767536⟩
]

theorem screenA121100Block07424_07456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07424 screenA121100Boundary07456 screenA121100Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7424 screenA121100Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07456_07488 : List CellEndpoint := [
  ⟨3482556,3767469⟩,
  ⟨3482484,3767402⟩,
  ⟨3482411,3767336⟩,
  ⟨3482339,3767269⟩,
  ⟨3482266,3767202⟩,
  ⟨3482194,3767135⟩,
  ⟨3482122,3767068⟩,
  ⟨3482049,3767001⟩,
  ⟨3481977,3766934⟩,
  ⟨3481904,3766867⟩,
  ⟨3481832,3766800⟩,
  ⟨3481760,3766733⟩,
  ⟨3481687,3766666⟩,
  ⟨3481615,3766599⟩,
  ⟨3481543,3766532⟩,
  ⟨3481470,3766466⟩,
  ⟨3481398,3766399⟩,
  ⟨3481326,3766332⟩,
  ⟨3481253,3766265⟩,
  ⟨3481181,3766198⟩,
  ⟨3481109,3766131⟩,
  ⟨3481036,3766065⟩,
  ⟨3480964,3765998⟩,
  ⟨3480892,3765931⟩,
  ⟨3480819,3765864⟩,
  ⟨3480747,3765797⟩,
  ⟨3480675,3765731⟩,
  ⟨3480603,3765664⟩,
  ⟨3480530,3765597⟩,
  ⟨3480458,3765530⟩,
  ⟨3480386,3765463⟩,
  ⟨3480314,3765397⟩
]

theorem screenA121100Block07456_07488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07456 screenA121100Boundary07488 screenA121100Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7456 screenA121100Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07488_07520 : List CellEndpoint := [
  ⟨3480241,3765330⟩,
  ⟨3480169,3765263⟩,
  ⟨3480097,3765197⟩,
  ⟨3480025,3765130⟩,
  ⟨3479953,3765063⟩,
  ⟨3479880,3764996⟩,
  ⟨3479808,3764930⟩,
  ⟨3479736,3764863⟩,
  ⟨3479664,3764796⟩,
  ⟨3479592,3764730⟩,
  ⟨3479520,3764663⟩,
  ⟨3479448,3764596⟩,
  ⟨3479375,3764530⟩,
  ⟨3479303,3764463⟩,
  ⟨3479231,3764396⟩,
  ⟨3479159,3764330⟩,
  ⟨3479087,3764263⟩,
  ⟨3479015,3764197⟩,
  ⟨3478943,3764130⟩,
  ⟨3478871,3764063⟩,
  ⟨3478799,3763997⟩,
  ⟨3478727,3763930⟩,
  ⟨3478655,3763864⟩,
  ⟨3478583,3763797⟩,
  ⟨3478510,3763731⟩,
  ⟨3478438,3763664⟩,
  ⟨3478366,3763598⟩,
  ⟨3478294,3763531⟩,
  ⟨3478222,3763465⟩,
  ⟨3478150,3763398⟩,
  ⟨3478078,3763331⟩,
  ⟨3478006,3763265⟩
]

theorem screenA121100Block07488_07520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07488 screenA121100Boundary07520 screenA121100Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7488 screenA121100Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07520_07552 : List CellEndpoint := [
  ⟨3477935,3763199⟩,
  ⟨3477863,3763132⟩,
  ⟨3477791,3763066⟩,
  ⟨3477719,3762999⟩,
  ⟨3477647,3762933⟩,
  ⟨3477575,3762866⟩,
  ⟨3477503,3762800⟩,
  ⟨3477431,3762733⟩,
  ⟨3477359,3762667⟩,
  ⟨3477287,3762600⟩,
  ⟨3477215,3762534⟩,
  ⟨3477143,3762468⟩,
  ⟨3477072,3762401⟩,
  ⟨3477000,3762335⟩,
  ⟨3476928,3762269⟩,
  ⟨3476856,3762202⟩,
  ⟨3476784,3762136⟩,
  ⟨3476712,3762069⟩,
  ⟨3476641,3762003⟩,
  ⟨3476569,3761937⟩,
  ⟨3476497,3761870⟩,
  ⟨3476425,3761804⟩,
  ⟨3476353,3761738⟩,
  ⟨3476282,3761671⟩,
  ⟨3476210,3761605⟩,
  ⟨3476138,3761539⟩,
  ⟨3476066,3761473⟩,
  ⟨3475995,3761406⟩,
  ⟨3475923,3761340⟩,
  ⟨3475851,3761274⟩,
  ⟨3475779,3761208⟩,
  ⟨3475708,3761141⟩
]

theorem screenA121100Block07520_07552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07520 screenA121100Boundary07552 screenA121100Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7520 screenA121100Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07552_07584 : List CellEndpoint := [
  ⟨3475636,3761075⟩,
  ⟨3475564,3761009⟩,
  ⟨3475493,3760943⟩,
  ⟨3475421,3760876⟩,
  ⟨3475349,3760810⟩,
  ⟨3475277,3760744⟩,
  ⟨3475206,3760678⟩,
  ⟨3475134,3760612⟩,
  ⟨3475063,3760545⟩,
  ⟨3474991,3760479⟩,
  ⟨3474919,3760413⟩,
  ⟨3474848,3760347⟩,
  ⟨3474776,3760281⟩,
  ⟨3474704,3760215⟩,
  ⟨3474633,3760149⟩,
  ⟨3474561,3760082⟩,
  ⟨3474490,3760016⟩,
  ⟨3474418,3759950⟩,
  ⟨3474346,3759884⟩,
  ⟨3474275,3759818⟩,
  ⟨3474203,3759752⟩,
  ⟨3474132,3759686⟩,
  ⟨3474060,3759620⟩,
  ⟨3473989,3759554⟩,
  ⟨3473917,3759488⟩,
  ⟨3473846,3759422⟩,
  ⟨3473774,3759356⟩,
  ⟨3473703,3759290⟩,
  ⟨3473631,3759223⟩,
  ⟨3473560,3759157⟩,
  ⟨3473488,3759091⟩,
  ⟨3473417,3759025⟩
]

theorem screenA121100Block07552_07584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07552 screenA121100Boundary07584 screenA121100Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7552 screenA121100Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07584_07616 : List CellEndpoint := [
  ⟨3473345,3758959⟩,
  ⟨3473274,3758893⟩,
  ⟨3473202,3758828⟩,
  ⟨3473131,3758762⟩,
  ⟨3473060,3758696⟩,
  ⟨3472988,3758630⟩,
  ⟨3472917,3758564⟩,
  ⟨3472845,3758498⟩,
  ⟨3472774,3758432⟩,
  ⟨3472702,3758366⟩,
  ⟨3472631,3758300⟩,
  ⟨3472560,3758234⟩,
  ⟨3472488,3758168⟩,
  ⟨3472417,3758102⟩,
  ⟨3472346,3758036⟩,
  ⟨3472274,3757971⟩,
  ⟨3472203,3757905⟩,
  ⟨3472132,3757839⟩,
  ⟨3472060,3757773⟩,
  ⟨3471989,3757707⟩,
  ⟨3471918,3757641⟩,
  ⟨3471846,3757575⟩,
  ⟨3471775,3757510⟩,
  ⟨3471704,3757444⟩,
  ⟨3471632,3757378⟩,
  ⟨3471561,3757312⟩,
  ⟨3471490,3757246⟩,
  ⟨3471419,3757181⟩,
  ⟨3471347,3757115⟩,
  ⟨3471276,3757049⟩,
  ⟨3471205,3756983⟩,
  ⟨3471134,3756918⟩
]

theorem screenA121100Block07584_07616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07584 screenA121100Boundary07616 screenA121100Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7584 screenA121100Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07616_07648 : List CellEndpoint := [
  ⟨3471062,3756852⟩,
  ⟨3470991,3756786⟩,
  ⟨3470920,3756720⟩,
  ⟨3470849,3756655⟩,
  ⟨3470778,3756589⟩,
  ⟨3470707,3756523⟩,
  ⟨3470635,3756457⟩,
  ⟨3470564,3756392⟩,
  ⟨3470493,3756326⟩,
  ⟨3470422,3756260⟩,
  ⟨3470351,3756195⟩,
  ⟨3470280,3756129⟩,
  ⟨3470208,3756063⟩,
  ⟨3470137,3755998⟩,
  ⟨3470066,3755932⟩,
  ⟨3469995,3755866⟩,
  ⟨3469924,3755801⟩,
  ⟨3469853,3755735⟩,
  ⟨3469782,3755670⟩,
  ⟨3469711,3755604⟩,
  ⟨3469640,3755538⟩,
  ⟨3469569,3755473⟩,
  ⟨3469498,3755407⟩,
  ⟨3469427,3755342⟩,
  ⟨3469356,3755276⟩,
  ⟨3469285,3755211⟩,
  ⟨3469214,3755145⟩,
  ⟨3469143,3755079⟩,
  ⟨3469072,3755014⟩,
  ⟨3469001,3754948⟩,
  ⟨3468930,3754883⟩,
  ⟨3468859,3754817⟩
]

theorem screenA121100Block07616_07648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07616 screenA121100Boundary07648 screenA121100Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7616 screenA121100Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07648_07680 : List CellEndpoint := [
  ⟨3468788,3754752⟩,
  ⟨3468717,3754686⟩,
  ⟨3468646,3754621⟩,
  ⟨3468575,3754555⟩,
  ⟨3468504,3754490⟩,
  ⟨3468433,3754424⟩,
  ⟨3468362,3754359⟩,
  ⟨3468291,3754294⟩,
  ⟨3468220,3754228⟩,
  ⟨3468149,3754163⟩,
  ⟨3468078,3754097⟩,
  ⟨3468007,3754032⟩,
  ⟨3467937,3753966⟩,
  ⟨3467866,3753901⟩,
  ⟨3467795,3753836⟩,
  ⟨3467724,3753770⟩,
  ⟨3467653,3753705⟩,
  ⟨3467582,3753639⟩,
  ⟨3467511,3753574⟩,
  ⟨3467441,3753509⟩,
  ⟨3467370,3753443⟩,
  ⟨3467299,3753378⟩,
  ⟨3467228,3753313⟩,
  ⟨3467157,3753247⟩,
  ⟨3467087,3753182⟩,
  ⟨3467016,3753117⟩,
  ⟨3466945,3753051⟩,
  ⟨3466874,3752986⟩,
  ⟨3466803,3752921⟩,
  ⟨3466733,3752855⟩,
  ⟨3466662,3752790⟩,
  ⟨3466591,3752725⟩
]

theorem screenA121100Block07648_07680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07648 screenA121100Boundary07680 screenA121100Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7648 screenA121100Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07168_07232 : List CellEndpoint := screenA121100Rows07168_07200++screenA121100Rows07200_07232
theorem screenA121100Block07168_07232 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary07232 screenA121100Rows07168_07232 :=
  screenA121100Block07168_07200.append screenA121100Block07200_07232

def screenA121100Rows07232_07296 : List CellEndpoint := screenA121100Rows07232_07264++screenA121100Rows07264_07296
theorem screenA121100Block07232_07296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07232 screenA121100Boundary07296 screenA121100Rows07232_07296 :=
  screenA121100Block07232_07264.append screenA121100Block07264_07296

def screenA121100Rows07168_07296 : List CellEndpoint := screenA121100Rows07168_07232++screenA121100Rows07232_07296
theorem screenA121100Block07168_07296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary07296 screenA121100Rows07168_07296 :=
  screenA121100Block07168_07232.append screenA121100Block07232_07296

def screenA121100Rows07296_07360 : List CellEndpoint := screenA121100Rows07296_07328++screenA121100Rows07328_07360
theorem screenA121100Block07296_07360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07296 screenA121100Boundary07360 screenA121100Rows07296_07360 :=
  screenA121100Block07296_07328.append screenA121100Block07328_07360

def screenA121100Rows07360_07424 : List CellEndpoint := screenA121100Rows07360_07392++screenA121100Rows07392_07424
theorem screenA121100Block07360_07424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07360 screenA121100Boundary07424 screenA121100Rows07360_07424 :=
  screenA121100Block07360_07392.append screenA121100Block07392_07424

def screenA121100Rows07296_07424 : List CellEndpoint := screenA121100Rows07296_07360++screenA121100Rows07360_07424
theorem screenA121100Block07296_07424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07296 screenA121100Boundary07424 screenA121100Rows07296_07424 :=
  screenA121100Block07296_07360.append screenA121100Block07360_07424

def screenA121100Rows07168_07424 : List CellEndpoint := screenA121100Rows07168_07296++screenA121100Rows07296_07424
theorem screenA121100Block07168_07424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary07424 screenA121100Rows07168_07424 :=
  screenA121100Block07168_07296.append screenA121100Block07296_07424

def screenA121100Rows07424_07488 : List CellEndpoint := screenA121100Rows07424_07456++screenA121100Rows07456_07488
theorem screenA121100Block07424_07488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07424 screenA121100Boundary07488 screenA121100Rows07424_07488 :=
  screenA121100Block07424_07456.append screenA121100Block07456_07488

def screenA121100Rows07488_07552 : List CellEndpoint := screenA121100Rows07488_07520++screenA121100Rows07520_07552
theorem screenA121100Block07488_07552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07488 screenA121100Boundary07552 screenA121100Rows07488_07552 :=
  screenA121100Block07488_07520.append screenA121100Block07520_07552

def screenA121100Rows07424_07552 : List CellEndpoint := screenA121100Rows07424_07488++screenA121100Rows07488_07552
theorem screenA121100Block07424_07552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07424 screenA121100Boundary07552 screenA121100Rows07424_07552 :=
  screenA121100Block07424_07488.append screenA121100Block07488_07552

def screenA121100Rows07552_07616 : List CellEndpoint := screenA121100Rows07552_07584++screenA121100Rows07584_07616
theorem screenA121100Block07552_07616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07552 screenA121100Boundary07616 screenA121100Rows07552_07616 :=
  screenA121100Block07552_07584.append screenA121100Block07584_07616

def screenA121100Rows07616_07680 : List CellEndpoint := screenA121100Rows07616_07648++screenA121100Rows07648_07680
theorem screenA121100Block07616_07680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07616 screenA121100Boundary07680 screenA121100Rows07616_07680 :=
  screenA121100Block07616_07648.append screenA121100Block07648_07680

def screenA121100Rows07552_07680 : List CellEndpoint := screenA121100Rows07552_07616++screenA121100Rows07616_07680
theorem screenA121100Block07552_07680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07552 screenA121100Boundary07680 screenA121100Rows07552_07680 :=
  screenA121100Block07552_07616.append screenA121100Block07616_07680

def screenA121100Rows07424_07680 : List CellEndpoint := screenA121100Rows07424_07552++screenA121100Rows07552_07680
theorem screenA121100Block07424_07680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07424 screenA121100Boundary07680 screenA121100Rows07424_07680 :=
  screenA121100Block07424_07552.append screenA121100Block07552_07680

def screenA121100Rows07168_07680 : List CellEndpoint := screenA121100Rows07168_07424++screenA121100Rows07424_07680
theorem screenA121100Block07168_07680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary07680 screenA121100Rows07168_07680 :=
  screenA121100Block07168_07424.append screenA121100Block07424_07680

end V8.RealModel.ScreenGrid
