import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows06656_06688 : List CellEndpoint := [
  ⟨3499036,3782413⟩,
  ⟨3498955,3782338⟩,
  ⟨3498875,3782264⟩,
  ⟨3498794,3782189⟩,
  ⟨3498714,3782114⟩,
  ⟨3498633,3782039⟩,
  ⟨3498553,3781965⟩,
  ⟨3498472,3781890⟩,
  ⟨3498392,3781815⟩,
  ⟨3498311,3781741⟩,
  ⟨3498231,3781666⟩,
  ⟨3498151,3781591⟩,
  ⟨3498070,3781517⟩,
  ⟨3497990,3781442⟩,
  ⟨3497909,3781367⟩,
  ⟨3497829,3781293⟩,
  ⟨3497749,3781218⟩,
  ⟨3497668,3781143⟩,
  ⟨3497588,3781069⟩,
  ⟨3497508,3780994⟩,
  ⟨3497427,3780920⟩,
  ⟨3497347,3780845⟩,
  ⟨3497267,3780770⟩,
  ⟨3497186,3780696⟩,
  ⟨3497106,3780621⟩,
  ⟨3497026,3780547⟩,
  ⟨3496946,3780472⟩,
  ⟨3496865,3780398⟩,
  ⟨3496785,3780323⟩,
  ⟨3496705,3780249⟩,
  ⟨3496625,3780174⟩,
  ⟨3496544,3780100⟩
]

theorem screenA104000Block06656_06688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06656 screenA104000Boundary06688 screenA104000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6656 screenA104000Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06688_06720 : List CellEndpoint := [
  ⟨3496464,3780025⟩,
  ⟨3496384,3779951⟩,
  ⟨3496304,3779877⟩,
  ⟨3496224,3779802⟩,
  ⟨3496143,3779728⟩,
  ⟨3496063,3779653⟩,
  ⟨3495983,3779579⟩,
  ⟨3495903,3779504⟩,
  ⟨3495823,3779430⟩,
  ⟨3495743,3779356⟩,
  ⟨3495663,3779281⟩,
  ⟨3495583,3779207⟩,
  ⟨3495503,3779133⟩,
  ⟨3495423,3779058⟩,
  ⟨3495342,3778984⟩,
  ⟨3495262,3778910⟩,
  ⟨3495182,3778835⟩,
  ⟨3495102,3778761⟩,
  ⟨3495022,3778687⟩,
  ⟨3494942,3778613⟩,
  ⟨3494862,3778538⟩,
  ⟨3494782,3778464⟩,
  ⟨3494702,3778390⟩,
  ⟨3494622,3778316⟩,
  ⟨3494542,3778241⟩,
  ⟨3494462,3778167⟩,
  ⟨3494382,3778093⟩,
  ⟨3494303,3778019⟩,
  ⟨3494223,3777944⟩,
  ⟨3494143,3777870⟩,
  ⟨3494063,3777796⟩,
  ⟨3493983,3777722⟩
]

theorem screenA104000Block06688_06720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06688 screenA104000Boundary06720 screenA104000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6688 screenA104000Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06720_06752 : List CellEndpoint := [
  ⟨3493903,3777648⟩,
  ⟨3493823,3777574⟩,
  ⟨3493743,3777500⟩,
  ⟨3493663,3777425⟩,
  ⟨3493584,3777351⟩,
  ⟨3493504,3777277⟩,
  ⟨3493424,3777203⟩,
  ⟨3493344,3777129⟩,
  ⟨3493264,3777055⟩,
  ⟨3493185,3776981⟩,
  ⟨3493105,3776907⟩,
  ⟨3493025,3776833⟩,
  ⟨3492945,3776759⟩,
  ⟨3492865,3776685⟩,
  ⟨3492786,3776611⟩,
  ⟨3492706,3776537⟩,
  ⟨3492626,3776463⟩,
  ⟨3492547,3776389⟩,
  ⟨3492467,3776315⟩,
  ⟨3492387,3776241⟩,
  ⟨3492308,3776167⟩,
  ⟨3492228,3776093⟩,
  ⟨3492148,3776019⟩,
  ⟨3492069,3775945⟩,
  ⟨3491989,3775871⟩,
  ⟨3491909,3775797⟩,
  ⟨3491830,3775723⟩,
  ⟨3491750,3775650⟩,
  ⟨3491670,3775576⟩,
  ⟨3491591,3775502⟩,
  ⟨3491511,3775428⟩,
  ⟨3491432,3775354⟩
]

theorem screenA104000Block06720_06752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06720 screenA104000Boundary06752 screenA104000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6720 screenA104000Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06752_06784 : List CellEndpoint := [
  ⟨3491352,3775280⟩,
  ⟨3491272,3775206⟩,
  ⟨3491193,3775133⟩,
  ⟨3491113,3775059⟩,
  ⟨3491034,3774985⟩,
  ⟨3490954,3774911⟩,
  ⟨3490875,3774837⟩,
  ⟨3490795,3774764⟩,
  ⟨3490716,3774690⟩,
  ⟨3490636,3774616⟩,
  ⟨3490557,3774542⟩,
  ⟨3490477,3774469⟩,
  ⟨3490398,3774395⟩,
  ⟨3490318,3774321⟩,
  ⟨3490239,3774247⟩,
  ⟨3490160,3774174⟩,
  ⟨3490080,3774100⟩,
  ⟨3490001,3774026⟩,
  ⟨3489921,3773953⟩,
  ⟨3489842,3773879⟩,
  ⟨3489763,3773805⟩,
  ⟨3489683,3773732⟩,
  ⟨3489604,3773658⟩,
  ⟨3489525,3773585⟩,
  ⟨3489445,3773511⟩,
  ⟨3489366,3773437⟩,
  ⟨3489287,3773364⟩,
  ⟨3489207,3773290⟩,
  ⟨3489128,3773217⟩,
  ⟨3489049,3773143⟩,
  ⟨3488969,3773070⟩,
  ⟨3488890,3772996⟩
]

theorem screenA104000Block06752_06784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06752 screenA104000Boundary06784 screenA104000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6752 screenA104000Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06784_06816 : List CellEndpoint := [
  ⟨3488811,3772922⟩,
  ⟨3488732,3772849⟩,
  ⟨3488653,3772775⟩,
  ⟨3488573,3772702⟩,
  ⟨3488494,3772628⟩,
  ⟨3488415,3772555⟩,
  ⟨3488336,3772481⟩,
  ⟨3488257,3772408⟩,
  ⟨3488177,3772335⟩,
  ⟨3488098,3772261⟩,
  ⟨3488019,3772188⟩,
  ⟨3487940,3772114⟩,
  ⟨3487861,3772041⟩,
  ⟨3487782,3771967⟩,
  ⟨3487703,3771894⟩,
  ⟨3487623,3771821⟩,
  ⟨3487544,3771747⟩,
  ⟨3487465,3771674⟩,
  ⟨3487386,3771601⟩,
  ⟨3487307,3771527⟩,
  ⟨3487228,3771454⟩,
  ⟨3487149,3771381⟩,
  ⟨3487070,3771307⟩,
  ⟨3486991,3771234⟩,
  ⟨3486912,3771161⟩,
  ⟨3486833,3771087⟩,
  ⟨3486754,3771014⟩,
  ⟨3486675,3770941⟩,
  ⟨3486596,3770867⟩,
  ⟨3486517,3770794⟩,
  ⟨3486438,3770721⟩,
  ⟨3486359,3770648⟩
]

theorem screenA104000Block06784_06816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06784 screenA104000Boundary06816 screenA104000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6784 screenA104000Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06816_06848 : List CellEndpoint := [
  ⟨3486280,3770575⟩,
  ⟨3486201,3770501⟩,
  ⟨3486122,3770428⟩,
  ⟨3486043,3770355⟩,
  ⟨3485964,3770282⟩,
  ⟨3485886,3770209⟩,
  ⟨3485807,3770135⟩,
  ⟨3485728,3770062⟩,
  ⟨3485649,3769989⟩,
  ⟨3485570,3769916⟩,
  ⟨3485491,3769843⟩,
  ⟨3485412,3769770⟩,
  ⟨3485334,3769697⟩,
  ⟨3485255,3769623⟩,
  ⟨3485176,3769550⟩,
  ⟨3485097,3769477⟩,
  ⟨3485018,3769404⟩,
  ⟨3484940,3769331⟩,
  ⟨3484861,3769258⟩,
  ⟨3484782,3769185⟩,
  ⟨3484703,3769112⟩,
  ⟨3484625,3769039⟩,
  ⟨3484546,3768966⟩,
  ⟨3484467,3768893⟩,
  ⟨3484389,3768820⟩,
  ⟨3484310,3768747⟩,
  ⟨3484231,3768674⟩,
  ⟨3484152,3768601⟩,
  ⟨3484074,3768528⟩,
  ⟨3483995,3768455⟩,
  ⟨3483916,3768382⟩,
  ⟨3483838,3768309⟩
]

theorem screenA104000Block06816_06848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06816 screenA104000Boundary06848 screenA104000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6816 screenA104000Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06848_06880 : List CellEndpoint := [
  ⟨3483759,3768236⟩,
  ⟨3483681,3768163⟩,
  ⟨3483602,3768090⟩,
  ⟨3483523,3768018⟩,
  ⟨3483445,3767945⟩,
  ⟨3483366,3767872⟩,
  ⟨3483288,3767799⟩,
  ⟨3483209,3767726⟩,
  ⟨3483130,3767653⟩,
  ⟨3483052,3767580⟩,
  ⟨3482973,3767508⟩,
  ⟨3482895,3767435⟩,
  ⟨3482816,3767362⟩,
  ⟨3482738,3767289⟩,
  ⟨3482659,3767216⟩,
  ⟨3482581,3767144⟩,
  ⟨3482502,3767071⟩,
  ⟨3482424,3766998⟩,
  ⟨3482345,3766925⟩,
  ⟨3482267,3766852⟩,
  ⟨3482188,3766780⟩,
  ⟨3482110,3766707⟩,
  ⟨3482032,3766634⟩,
  ⟨3481953,3766562⟩,
  ⟨3481875,3766489⟩,
  ⟨3481796,3766416⟩,
  ⟨3481718,3766343⟩,
  ⟨3481640,3766271⟩,
  ⟨3481561,3766198⟩,
  ⟨3481483,3766126⟩,
  ⟨3481405,3766053⟩,
  ⟨3481326,3765980⟩
]

theorem screenA104000Block06848_06880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06848 screenA104000Boundary06880 screenA104000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6848 screenA104000Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06880_06912 : List CellEndpoint := [
  ⟨3481248,3765908⟩,
  ⟨3481170,3765835⟩,
  ⟨3481091,3765762⟩,
  ⟨3481013,3765690⟩,
  ⟨3480935,3765617⟩,
  ⟨3480856,3765545⟩,
  ⟨3480778,3765472⟩,
  ⟨3480700,3765399⟩,
  ⟨3480622,3765327⟩,
  ⟨3480543,3765254⟩,
  ⟨3480465,3765182⟩,
  ⟨3480387,3765109⟩,
  ⟨3480309,3765037⟩,
  ⟨3480231,3764964⟩,
  ⟨3480152,3764892⟩,
  ⟨3480074,3764819⟩,
  ⟨3479996,3764747⟩,
  ⟨3479918,3764674⟩,
  ⟨3479840,3764602⟩,
  ⟨3479761,3764529⟩,
  ⟨3479683,3764457⟩,
  ⟨3479605,3764385⟩,
  ⟨3479527,3764312⟩,
  ⟨3479449,3764240⟩,
  ⟨3479371,3764167⟩,
  ⟨3479293,3764095⟩,
  ⟨3479215,3764023⟩,
  ⟨3479137,3763950⟩,
  ⟨3479059,3763878⟩,
  ⟨3478981,3763806⟩,
  ⟨3478902,3763733⟩,
  ⟨3478824,3763661⟩
]

theorem screenA104000Block06880_06912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06880 screenA104000Boundary06912 screenA104000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6880 screenA104000Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06912_06944 : List CellEndpoint := [
  ⟨3478746,3763588⟩,
  ⟨3478668,3763516⟩,
  ⟨3478590,3763444⟩,
  ⟨3478512,3763372⟩,
  ⟨3478434,3763299⟩,
  ⟨3478356,3763227⟩,
  ⟨3478279,3763155⟩,
  ⟨3478201,3763082⟩,
  ⟨3478123,3763010⟩,
  ⟨3478045,3762938⟩,
  ⟨3477967,3762866⟩,
  ⟨3477889,3762793⟩,
  ⟨3477811,3762721⟩,
  ⟨3477733,3762649⟩,
  ⟨3477655,3762577⟩,
  ⟨3477577,3762505⟩,
  ⟨3477499,3762432⟩,
  ⟨3477421,3762360⟩,
  ⟨3477344,3762288⟩,
  ⟨3477266,3762216⟩,
  ⟨3477188,3762144⟩,
  ⟨3477110,3762072⟩,
  ⟨3477032,3762000⟩,
  ⟨3476955,3761927⟩,
  ⟨3476877,3761855⟩,
  ⟨3476799,3761783⟩,
  ⟨3476721,3761711⟩,
  ⟨3476643,3761639⟩,
  ⟨3476566,3761567⟩,
  ⟨3476488,3761495⟩,
  ⟨3476410,3761423⟩,
  ⟨3476332,3761351⟩
]

theorem screenA104000Block06912_06944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06912 screenA104000Boundary06944 screenA104000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6912 screenA104000Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06944_06976 : List CellEndpoint := [
  ⟨3476255,3761279⟩,
  ⟨3476177,3761207⟩,
  ⟨3476099,3761135⟩,
  ⟨3476022,3761063⟩,
  ⟨3475944,3760991⟩,
  ⟨3475866,3760919⟩,
  ⟨3475788,3760847⟩,
  ⟨3475711,3760775⟩,
  ⟨3475633,3760703⟩,
  ⟨3475556,3760631⟩,
  ⟨3475478,3760559⟩,
  ⟨3475400,3760487⟩,
  ⟨3475323,3760415⟩,
  ⟨3475245,3760343⟩,
  ⟨3475167,3760271⟩,
  ⟨3475090,3760199⟩,
  ⟨3475012,3760127⟩,
  ⟨3474935,3760056⟩,
  ⟨3474857,3759984⟩,
  ⟨3474780,3759912⟩,
  ⟨3474702,3759840⟩,
  ⟨3474625,3759768⟩,
  ⟨3474547,3759696⟩,
  ⟨3474470,3759625⟩,
  ⟨3474392,3759553⟩,
  ⟨3474315,3759481⟩,
  ⟨3474237,3759409⟩,
  ⟨3474160,3759337⟩,
  ⟨3474082,3759266⟩,
  ⟨3474005,3759194⟩,
  ⟨3473927,3759122⟩,
  ⟨3473850,3759050⟩
]

theorem screenA104000Block06944_06976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06944 screenA104000Boundary06976 screenA104000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6944 screenA104000Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06976_07008 : List CellEndpoint := [
  ⟨3473772,3758979⟩,
  ⟨3473695,3758907⟩,
  ⟨3473618,3758835⟩,
  ⟨3473540,3758763⟩,
  ⟨3473463,3758692⟩,
  ⟨3473385,3758620⟩,
  ⟨3473308,3758548⟩,
  ⟨3473231,3758477⟩,
  ⟨3473153,3758405⟩,
  ⟨3473076,3758333⟩,
  ⟨3472999,3758262⟩,
  ⟨3472921,3758190⟩,
  ⟨3472844,3758118⟩,
  ⟨3472767,3758047⟩,
  ⟨3472689,3757975⟩,
  ⟨3472612,3757903⟩,
  ⟨3472535,3757832⟩,
  ⟨3472458,3757760⟩,
  ⟨3472380,3757689⟩,
  ⟨3472303,3757617⟩,
  ⟨3472226,3757546⟩,
  ⟨3472149,3757474⟩,
  ⟨3472071,3757402⟩,
  ⟨3471994,3757331⟩,
  ⟨3471917,3757259⟩,
  ⟨3471840,3757188⟩,
  ⟨3471763,3757116⟩,
  ⟨3471685,3757045⟩,
  ⟨3471608,3756973⟩,
  ⟨3471531,3756902⟩,
  ⟨3471454,3756830⟩,
  ⟨3471377,3756759⟩
]

theorem screenA104000Block06976_07008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06976 screenA104000Boundary07008 screenA104000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6976 screenA104000Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07008_07040 : List CellEndpoint := [
  ⟨3471300,3756687⟩,
  ⟨3471222,3756616⟩,
  ⟨3471145,3756545⟩,
  ⟨3471068,3756473⟩,
  ⟨3470991,3756402⟩,
  ⟨3470914,3756330⟩,
  ⟨3470837,3756259⟩,
  ⟨3470760,3756188⟩,
  ⟨3470683,3756116⟩,
  ⟨3470606,3756045⟩,
  ⟨3470529,3755973⟩,
  ⟨3470452,3755902⟩,
  ⟨3470375,3755831⟩,
  ⟨3470298,3755759⟩,
  ⟨3470221,3755688⟩,
  ⟨3470144,3755617⟩,
  ⟨3470067,3755545⟩,
  ⟨3469990,3755474⟩,
  ⟨3469913,3755403⟩,
  ⟨3469836,3755332⟩,
  ⟨3469759,3755260⟩,
  ⟨3469682,3755189⟩,
  ⟨3469605,3755118⟩,
  ⟨3469528,3755046⟩,
  ⟨3469451,3754975⟩,
  ⟨3469374,3754904⟩,
  ⟨3469297,3754833⟩,
  ⟨3469220,3754762⟩,
  ⟨3469144,3754690⟩,
  ⟨3469067,3754619⟩,
  ⟨3468990,3754548⟩,
  ⟨3468913,3754477⟩
]

theorem screenA104000Block07008_07040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07008 screenA104000Boundary07040 screenA104000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7008 screenA104000Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07040_07072 : List CellEndpoint := [
  ⟨3468836,3754406⟩,
  ⟨3468759,3754334⟩,
  ⟨3468682,3754263⟩,
  ⟨3468606,3754192⟩,
  ⟨3468529,3754121⟩,
  ⟨3468452,3754050⟩,
  ⟨3468375,3753979⟩,
  ⟨3468299,3753908⟩,
  ⟨3468222,3753837⟩,
  ⟨3468145,3753766⟩,
  ⟨3468068,3753694⟩,
  ⟨3467991,3753623⟩,
  ⟨3467915,3753552⟩,
  ⟨3467838,3753481⟩,
  ⟨3467761,3753410⟩,
  ⟨3467685,3753339⟩,
  ⟨3467608,3753268⟩,
  ⟨3467531,3753197⟩,
  ⟨3467455,3753126⟩,
  ⟨3467378,3753055⟩,
  ⟨3467301,3752984⟩,
  ⟨3467225,3752913⟩,
  ⟨3467148,3752842⟩,
  ⟨3467071,3752771⟩,
  ⟨3466995,3752700⟩,
  ⟨3466918,3752629⟩,
  ⟨3466841,3752558⟩,
  ⟨3466765,3752487⟩,
  ⟨3466688,3752417⟩,
  ⟨3466612,3752346⟩,
  ⟨3466535,3752275⟩,
  ⟨3466459,3752204⟩
]

theorem screenA104000Block07040_07072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07040 screenA104000Boundary07072 screenA104000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7040 screenA104000Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07072_07104 : List CellEndpoint := [
  ⟨3466382,3752133⟩,
  ⟨3466306,3752062⟩,
  ⟨3466229,3751991⟩,
  ⟨3466152,3751920⟩,
  ⟨3466076,3751849⟩,
  ⟨3465999,3751779⟩,
  ⟨3465923,3751708⟩,
  ⟨3465846,3751637⟩,
  ⟨3465770,3751566⟩,
  ⟨3465694,3751495⟩,
  ⟨3465617,3751425⟩,
  ⟨3465541,3751354⟩,
  ⟨3465464,3751283⟩,
  ⟨3465388,3751212⟩,
  ⟨3465311,3751141⟩,
  ⟨3465235,3751071⟩,
  ⟨3465158,3751000⟩,
  ⟨3465082,3750929⟩,
  ⟨3465006,3750858⟩,
  ⟨3464929,3750788⟩,
  ⟨3464853,3750717⟩,
  ⟨3464777,3750646⟩,
  ⟨3464700,3750576⟩,
  ⟨3464624,3750505⟩,
  ⟨3464548,3750434⟩,
  ⟨3464471,3750364⟩,
  ⟨3464395,3750293⟩,
  ⟨3464319,3750222⟩,
  ⟨3464242,3750152⟩,
  ⟨3464166,3750081⟩,
  ⟨3464090,3750010⟩,
  ⟨3464013,3749940⟩
]

theorem screenA104000Block07072_07104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07072 screenA104000Boundary07104 screenA104000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7072 screenA104000Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07104_07136 : List CellEndpoint := [
  ⟨3463937,3749869⟩,
  ⟨3463861,3749799⟩,
  ⟨3463785,3749728⟩,
  ⟨3463708,3749657⟩,
  ⟨3463632,3749587⟩,
  ⟨3463556,3749516⟩,
  ⟨3463480,3749446⟩,
  ⟨3463403,3749375⟩,
  ⟨3463327,3749305⟩,
  ⟨3463251,3749234⟩,
  ⟨3463175,3749164⟩,
  ⟨3463099,3749093⟩,
  ⟨3463023,3749023⟩,
  ⟨3462946,3748952⟩,
  ⟨3462870,3748882⟩,
  ⟨3462794,3748811⟩,
  ⟨3462718,3748741⟩,
  ⟨3462642,3748670⟩,
  ⟨3462566,3748600⟩,
  ⟨3462490,3748529⟩,
  ⟨3462414,3748459⟩,
  ⟨3462338,3748389⟩,
  ⟨3462261,3748318⟩,
  ⟨3462185,3748248⟩,
  ⟨3462109,3748177⟩,
  ⟨3462033,3748107⟩,
  ⟨3461957,3748037⟩,
  ⟨3461881,3747966⟩,
  ⟨3461805,3747896⟩,
  ⟨3461729,3747826⟩,
  ⟨3461653,3747755⟩,
  ⟨3461577,3747685⟩
]

theorem screenA104000Block07104_07136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07104 screenA104000Boundary07136 screenA104000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7104 screenA104000Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07136_07168 : List CellEndpoint := [
  ⟨3461501,3747615⟩,
  ⟨3461425,3747544⟩,
  ⟨3461349,3747474⟩,
  ⟨3461273,3747404⟩,
  ⟨3461197,3747333⟩,
  ⟨3461122,3747263⟩,
  ⟨3461046,3747193⟩,
  ⟨3460970,3747123⟩,
  ⟨3460894,3747052⟩,
  ⟨3460818,3746982⟩,
  ⟨3460742,3746912⟩,
  ⟨3460666,3746842⟩,
  ⟨3460590,3746771⟩,
  ⟨3460514,3746701⟩,
  ⟨3460438,3746631⟩,
  ⟨3460363,3746561⟩,
  ⟨3460287,3746491⟩,
  ⟨3460211,3746420⟩,
  ⟨3460135,3746350⟩,
  ⟨3460059,3746280⟩,
  ⟨3459984,3746210⟩,
  ⟨3459908,3746140⟩,
  ⟨3459832,3746070⟩,
  ⟨3459756,3745999⟩,
  ⟨3459680,3745929⟩,
  ⟨3459605,3745859⟩,
  ⟨3459529,3745789⟩,
  ⟨3459453,3745719⟩,
  ⟨3459377,3745649⟩,
  ⟨3459302,3745579⟩,
  ⟨3459226,3745509⟩,
  ⟨3459150,3745439⟩
]

theorem screenA104000Block07136_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07136 screenA104000Boundary07168 screenA104000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7136 screenA104000Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06656_06720 : List CellEndpoint := screenA104000Rows06656_06688++screenA104000Rows06688_06720
theorem screenA104000Block06656_06720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06656 screenA104000Boundary06720 screenA104000Rows06656_06720 :=
  screenA104000Block06656_06688.append screenA104000Block06688_06720

def screenA104000Rows06720_06784 : List CellEndpoint := screenA104000Rows06720_06752++screenA104000Rows06752_06784
theorem screenA104000Block06720_06784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06720 screenA104000Boundary06784 screenA104000Rows06720_06784 :=
  screenA104000Block06720_06752.append screenA104000Block06752_06784

def screenA104000Rows06656_06784 : List CellEndpoint := screenA104000Rows06656_06720++screenA104000Rows06720_06784
theorem screenA104000Block06656_06784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06656 screenA104000Boundary06784 screenA104000Rows06656_06784 :=
  screenA104000Block06656_06720.append screenA104000Block06720_06784

def screenA104000Rows06784_06848 : List CellEndpoint := screenA104000Rows06784_06816++screenA104000Rows06816_06848
theorem screenA104000Block06784_06848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06784 screenA104000Boundary06848 screenA104000Rows06784_06848 :=
  screenA104000Block06784_06816.append screenA104000Block06816_06848

def screenA104000Rows06848_06912 : List CellEndpoint := screenA104000Rows06848_06880++screenA104000Rows06880_06912
theorem screenA104000Block06848_06912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06848 screenA104000Boundary06912 screenA104000Rows06848_06912 :=
  screenA104000Block06848_06880.append screenA104000Block06880_06912

def screenA104000Rows06784_06912 : List CellEndpoint := screenA104000Rows06784_06848++screenA104000Rows06848_06912
theorem screenA104000Block06784_06912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06784 screenA104000Boundary06912 screenA104000Rows06784_06912 :=
  screenA104000Block06784_06848.append screenA104000Block06848_06912

def screenA104000Rows06656_06912 : List CellEndpoint := screenA104000Rows06656_06784++screenA104000Rows06784_06912
theorem screenA104000Block06656_06912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06656 screenA104000Boundary06912 screenA104000Rows06656_06912 :=
  screenA104000Block06656_06784.append screenA104000Block06784_06912

def screenA104000Rows06912_06976 : List CellEndpoint := screenA104000Rows06912_06944++screenA104000Rows06944_06976
theorem screenA104000Block06912_06976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06912 screenA104000Boundary06976 screenA104000Rows06912_06976 :=
  screenA104000Block06912_06944.append screenA104000Block06944_06976

def screenA104000Rows06976_07040 : List CellEndpoint := screenA104000Rows06976_07008++screenA104000Rows07008_07040
theorem screenA104000Block06976_07040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06976 screenA104000Boundary07040 screenA104000Rows06976_07040 :=
  screenA104000Block06976_07008.append screenA104000Block07008_07040

def screenA104000Rows06912_07040 : List CellEndpoint := screenA104000Rows06912_06976++screenA104000Rows06976_07040
theorem screenA104000Block06912_07040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06912 screenA104000Boundary07040 screenA104000Rows06912_07040 :=
  screenA104000Block06912_06976.append screenA104000Block06976_07040

def screenA104000Rows07040_07104 : List CellEndpoint := screenA104000Rows07040_07072++screenA104000Rows07072_07104
theorem screenA104000Block07040_07104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07040 screenA104000Boundary07104 screenA104000Rows07040_07104 :=
  screenA104000Block07040_07072.append screenA104000Block07072_07104

def screenA104000Rows07104_07168 : List CellEndpoint := screenA104000Rows07104_07136++screenA104000Rows07136_07168
theorem screenA104000Block07104_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07104 screenA104000Boundary07168 screenA104000Rows07104_07168 :=
  screenA104000Block07104_07136.append screenA104000Block07136_07168

def screenA104000Rows07040_07168 : List CellEndpoint := screenA104000Rows07040_07104++screenA104000Rows07104_07168
theorem screenA104000Block07040_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07040 screenA104000Boundary07168 screenA104000Rows07040_07168 :=
  screenA104000Block07040_07104.append screenA104000Block07104_07168

def screenA104000Rows06912_07168 : List CellEndpoint := screenA104000Rows06912_07040++screenA104000Rows07040_07168
theorem screenA104000Block06912_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06912 screenA104000Boundary07168 screenA104000Rows06912_07168 :=
  screenA104000Block06912_07040.append screenA104000Block07040_07168

def screenA104000Rows06656_07168 : List CellEndpoint := screenA104000Rows06656_06912++screenA104000Rows06912_07168
theorem screenA104000Block06656_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06656 screenA104000Boundary07168 screenA104000Rows06656_07168 :=
  screenA104000Block06656_06912.append screenA104000Block06912_07168

end V8.RealModel.ScreenGrid
