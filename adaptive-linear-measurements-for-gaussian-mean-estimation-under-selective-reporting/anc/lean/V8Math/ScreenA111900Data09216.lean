import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows09216_09248 : List CellEndpoint := [
  ⟨3340765,3636620⟩,
  ⟨3340704,3636564⟩,
  ⟨3340642,3636508⟩,
  ⟨3340581,3636452⟩,
  ⟨3340520,3636396⟩,
  ⟨3340459,3636340⟩,
  ⟨3340397,3636284⟩,
  ⟨3340336,3636228⟩,
  ⟨3340275,3636173⟩,
  ⟨3340213,3636117⟩,
  ⟨3340152,3636061⟩,
  ⟨3340091,3636005⟩,
  ⟨3340030,3635949⟩,
  ⟨3339968,3635893⟩,
  ⟨3339907,3635837⟩,
  ⟨3339846,3635781⟩,
  ⟨3339785,3635726⟩,
  ⟨3339723,3635670⟩,
  ⟨3339662,3635614⟩,
  ⟨3339601,3635558⟩,
  ⟨3339540,3635502⟩,
  ⟨3339479,3635447⟩,
  ⟨3339417,3635391⟩,
  ⟨3339356,3635335⟩,
  ⟨3339295,3635279⟩,
  ⟨3339234,3635223⟩,
  ⟨3339173,3635168⟩,
  ⟨3339112,3635112⟩,
  ⟨3339050,3635056⟩,
  ⟨3338989,3635000⟩,
  ⟨3338928,3634944⟩,
  ⟨3338867,3634889⟩
]

theorem screenA111900Block09216_09248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09216 screenA111900Boundary09248 screenA111900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9216 screenA111900Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09248_09280 : List CellEndpoint := [
  ⟨3338806,3634833⟩,
  ⟨3338745,3634777⟩,
  ⟨3338683,3634721⟩,
  ⟨3338622,3634666⟩,
  ⟨3338561,3634610⟩,
  ⟨3338500,3634554⟩,
  ⟨3338439,3634498⟩,
  ⟨3338378,3634443⟩,
  ⟨3338317,3634387⟩,
  ⟨3338256,3634331⟩,
  ⟨3338195,3634276⟩,
  ⟨3338133,3634220⟩,
  ⟨3338072,3634164⟩,
  ⟨3338011,3634109⟩,
  ⟨3337950,3634053⟩,
  ⟨3337889,3633997⟩,
  ⟨3337828,3633941⟩,
  ⟨3337767,3633886⟩,
  ⟨3337706,3633830⟩,
  ⟨3337645,3633774⟩,
  ⟨3337584,3633719⟩,
  ⟨3337523,3633663⟩,
  ⟨3337462,3633608⟩,
  ⟨3337401,3633552⟩,
  ⟨3337340,3633496⟩,
  ⟨3337279,3633441⟩,
  ⟨3337218,3633385⟩,
  ⟨3337157,3633329⟩,
  ⟨3337096,3633274⟩,
  ⟨3337035,3633218⟩,
  ⟨3336974,3633163⟩,
  ⟨3336913,3633107⟩
]

theorem screenA111900Block09248_09280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09248 screenA111900Boundary09280 screenA111900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9248 screenA111900Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09280_09312 : List CellEndpoint := [
  ⟨3336852,3633051⟩,
  ⟨3336791,3632996⟩,
  ⟨3336730,3632940⟩,
  ⟨3336669,3632885⟩,
  ⟨3336608,3632829⟩,
  ⟨3336547,3632774⟩,
  ⟨3336486,3632718⟩,
  ⟨3336425,3632662⟩,
  ⟨3336364,3632607⟩,
  ⟨3336303,3632551⟩,
  ⟨3336242,3632496⟩,
  ⟨3336181,3632440⟩,
  ⟨3336120,3632385⟩,
  ⟨3336059,3632329⟩,
  ⟨3335998,3632274⟩,
  ⟨3335937,3632218⟩,
  ⟨3335877,3632163⟩,
  ⟨3335816,3632107⟩,
  ⟨3335755,3632052⟩,
  ⟨3335694,3631996⟩,
  ⟨3335633,3631941⟩,
  ⟨3335572,3631885⟩,
  ⟨3335511,3631830⟩,
  ⟨3335450,3631774⟩,
  ⟨3335390,3631719⟩,
  ⟨3335329,3631663⟩,
  ⟨3335268,3631608⟩,
  ⟨3335207,3631552⟩,
  ⟨3335146,3631497⟩,
  ⟨3335085,3631442⟩,
  ⟨3335024,3631386⟩,
  ⟨3334964,3631331⟩
]

theorem screenA111900Block09280_09312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09280 screenA111900Boundary09312 screenA111900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9280 screenA111900Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09312_09344 : List CellEndpoint := [
  ⟨3334903,3631275⟩,
  ⟨3334842,3631220⟩,
  ⟨3334781,3631164⟩,
  ⟨3334720,3631109⟩,
  ⟨3334660,3631054⟩,
  ⟨3334599,3630998⟩,
  ⟨3334538,3630943⟩,
  ⟨3334477,3630887⟩,
  ⟨3334416,3630832⟩,
  ⟨3334356,3630777⟩,
  ⟨3334295,3630721⟩,
  ⟨3334234,3630666⟩,
  ⟨3334173,3630611⟩,
  ⟨3334113,3630555⟩,
  ⟨3334052,3630500⟩,
  ⟨3333991,3630445⟩,
  ⟨3333930,3630389⟩,
  ⟨3333870,3630334⟩,
  ⟨3333809,3630279⟩,
  ⟨3333748,3630223⟩,
  ⟨3333688,3630168⟩,
  ⟨3333627,3630113⟩,
  ⟨3333566,3630057⟩,
  ⟨3333505,3630002⟩,
  ⟨3333445,3629947⟩,
  ⟨3333384,3629891⟩,
  ⟨3333323,3629836⟩,
  ⟨3333263,3629781⟩,
  ⟨3333202,3629726⟩,
  ⟨3333141,3629670⟩,
  ⟨3333081,3629615⟩,
  ⟨3333020,3629560⟩
]

theorem screenA111900Block09312_09344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09312 screenA111900Boundary09344 screenA111900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9312 screenA111900Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09344_09376 : List CellEndpoint := [
  ⟨3332959,3629504⟩,
  ⟨3332899,3629449⟩,
  ⟨3332838,3629394⟩,
  ⟨3332777,3629339⟩,
  ⟨3332717,3629283⟩,
  ⟨3332656,3629228⟩,
  ⟨3332596,3629173⟩,
  ⟨3332535,3629118⟩,
  ⟨3332474,3629063⟩,
  ⟨3332414,3629007⟩,
  ⟨3332353,3628952⟩,
  ⟨3332293,3628897⟩,
  ⟨3332232,3628842⟩,
  ⟨3332171,3628787⟩,
  ⟨3332111,3628731⟩,
  ⟨3332050,3628676⟩,
  ⟨3331990,3628621⟩,
  ⟨3331929,3628566⟩,
  ⟨3331869,3628511⟩,
  ⟨3331808,3628456⟩,
  ⟨3331747,3628400⟩,
  ⟨3331687,3628345⟩,
  ⟨3331626,3628290⟩,
  ⟨3331566,3628235⟩,
  ⟨3331505,3628180⟩,
  ⟨3331445,3628125⟩,
  ⟨3331384,3628070⟩,
  ⟨3331324,3628014⟩,
  ⟨3331263,3627959⟩,
  ⟨3331203,3627904⟩,
  ⟨3331142,3627849⟩,
  ⟨3331082,3627794⟩
]

theorem screenA111900Block09344_09376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09344 screenA111900Boundary09376 screenA111900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9344 screenA111900Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09376_09408 : List CellEndpoint := [
  ⟨3331021,3627739⟩,
  ⟨3330961,3627684⟩,
  ⟨3330900,3627629⟩,
  ⟨3330840,3627574⟩,
  ⟨3330779,3627519⟩,
  ⟨3330719,3627464⟩,
  ⟨3330658,3627408⟩,
  ⟨3330598,3627353⟩,
  ⟨3330537,3627298⟩,
  ⟨3330477,3627243⟩,
  ⟨3330417,3627188⟩,
  ⟨3330356,3627133⟩,
  ⟨3330296,3627078⟩,
  ⟨3330235,3627023⟩,
  ⟨3330175,3626968⟩,
  ⟨3330114,3626913⟩,
  ⟨3330054,3626858⟩,
  ⟨3329994,3626803⟩,
  ⟨3329933,3626748⟩,
  ⟨3329873,3626693⟩,
  ⟨3329812,3626638⟩,
  ⟨3329752,3626583⟩,
  ⟨3329692,3626528⟩,
  ⟨3329631,3626473⟩,
  ⟨3329571,3626418⟩,
  ⟨3329511,3626363⟩,
  ⟨3329450,3626308⟩,
  ⟨3329390,3626253⟩,
  ⟨3329329,3626198⟩,
  ⟨3329269,3626143⟩,
  ⟨3329209,3626089⟩,
  ⟨3329148,3626034⟩
]

theorem screenA111900Block09376_09408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09376 screenA111900Boundary09408 screenA111900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9376 screenA111900Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09408_09440 : List CellEndpoint := [
  ⟨3329088,3625979⟩,
  ⟨3329028,3625924⟩,
  ⟨3328967,3625869⟩,
  ⟨3328907,3625814⟩,
  ⟨3328847,3625759⟩,
  ⟨3328786,3625704⟩,
  ⟨3328726,3625649⟩,
  ⟨3328666,3625594⟩,
  ⟨3328606,3625539⟩,
  ⟨3328545,3625485⟩,
  ⟨3328485,3625430⟩,
  ⟨3328425,3625375⟩,
  ⟨3328364,3625320⟩,
  ⟨3328304,3625265⟩,
  ⟨3328244,3625210⟩,
  ⟨3328184,3625155⟩,
  ⟨3328123,3625101⟩,
  ⟨3328063,3625046⟩,
  ⟨3328003,3624991⟩,
  ⟨3327943,3624936⟩,
  ⟨3327883,3624881⟩,
  ⟨3327822,3624826⟩,
  ⟨3327762,3624772⟩,
  ⟨3327702,3624717⟩,
  ⟨3327642,3624662⟩,
  ⟨3327581,3624607⟩,
  ⟨3327521,3624552⟩,
  ⟨3327461,3624498⟩,
  ⟨3327401,3624443⟩,
  ⟨3327341,3624388⟩,
  ⟨3327281,3624333⟩,
  ⟨3327220,3624278⟩
]

theorem screenA111900Block09408_09440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09408 screenA111900Boundary09440 screenA111900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9408 screenA111900Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09440_09472 : List CellEndpoint := [
  ⟨3327160,3624224⟩,
  ⟨3327100,3624169⟩,
  ⟨3327040,3624114⟩,
  ⟨3326980,3624059⟩,
  ⟨3326920,3624005⟩,
  ⟨3326859,3623950⟩,
  ⟨3326799,3623895⟩,
  ⟨3326739,3623840⟩,
  ⟨3326679,3623786⟩,
  ⟨3326619,3623731⟩,
  ⟨3326559,3623676⟩,
  ⟨3326499,3623622⟩,
  ⟨3326439,3623567⟩,
  ⟨3326378,3623512⟩,
  ⟨3326318,3623457⟩,
  ⟨3326258,3623403⟩,
  ⟨3326198,3623348⟩,
  ⟨3326138,3623293⟩,
  ⟨3326078,3623239⟩,
  ⟨3326018,3623184⟩,
  ⟨3325958,3623129⟩,
  ⟨3325898,3623075⟩,
  ⟨3325838,3623020⟩,
  ⟨3325778,3622965⟩,
  ⟨3325718,3622911⟩,
  ⟨3325658,3622856⟩,
  ⟨3325598,3622802⟩,
  ⟨3325538,3622747⟩,
  ⟨3325478,3622692⟩,
  ⟨3325418,3622638⟩,
  ⟨3325358,3622583⟩,
  ⟨3325298,3622528⟩
]

theorem screenA111900Block09440_09472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09440 screenA111900Boundary09472 screenA111900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9440 screenA111900Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09472_09504 : List CellEndpoint := [
  ⟨3325238,3622474⟩,
  ⟨3325178,3622419⟩,
  ⟨3325118,3622365⟩,
  ⟨3325058,3622310⟩,
  ⟨3324998,3622255⟩,
  ⟨3324938,3622201⟩,
  ⟨3324878,3622146⟩,
  ⟨3324818,3622092⟩,
  ⟨3324758,3622037⟩,
  ⟨3324698,3621983⟩,
  ⟨3324638,3621928⟩,
  ⟨3324578,3621874⟩,
  ⟨3324518,3621819⟩,
  ⟨3324458,3621764⟩,
  ⟨3324398,3621710⟩,
  ⟨3324338,3621655⟩,
  ⟨3324278,3621601⟩,
  ⟨3324218,3621546⟩,
  ⟨3324158,3621492⟩,
  ⟨3324098,3621437⟩,
  ⟨3324038,3621383⟩,
  ⟨3323978,3621328⟩,
  ⟨3323919,3621274⟩,
  ⟨3323859,3621219⟩,
  ⟨3323799,3621165⟩,
  ⟨3323739,3621110⟩,
  ⟨3323679,3621056⟩,
  ⟨3323619,3621001⟩,
  ⟨3323559,3620947⟩,
  ⟨3323499,3620892⟩,
  ⟨3323440,3620838⟩,
  ⟨3323380,3620784⟩
]

theorem screenA111900Block09472_09504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09472 screenA111900Boundary09504 screenA111900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9472 screenA111900Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09504_09536 : List CellEndpoint := [
  ⟨3323320,3620729⟩,
  ⟨3323260,3620675⟩,
  ⟨3323200,3620620⟩,
  ⟨3323140,3620566⟩,
  ⟨3323081,3620511⟩,
  ⟨3323021,3620457⟩,
  ⟨3322961,3620403⟩,
  ⟨3322901,3620348⟩,
  ⟨3322841,3620294⟩,
  ⟨3322781,3620239⟩,
  ⟨3322722,3620185⟩,
  ⟨3322662,3620131⟩,
  ⟨3322602,3620076⟩,
  ⟨3322542,3620022⟩,
  ⟨3322483,3619967⟩,
  ⟨3322423,3619913⟩,
  ⟨3322363,3619859⟩,
  ⟨3322303,3619804⟩,
  ⟨3322243,3619750⟩,
  ⟨3322184,3619696⟩,
  ⟨3322124,3619641⟩,
  ⟨3322064,3619587⟩,
  ⟨3322004,3619533⟩,
  ⟨3321945,3619478⟩,
  ⟨3321885,3619424⟩,
  ⟨3321825,3619370⟩,
  ⟨3321765,3619315⟩,
  ⟨3321706,3619261⟩,
  ⟨3321646,3619207⟩,
  ⟨3321586,3619152⟩,
  ⟨3321527,3619098⟩,
  ⟨3321467,3619044⟩
]

theorem screenA111900Block09504_09536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09504 screenA111900Boundary09536 screenA111900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9504 screenA111900Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09536_09568 : List CellEndpoint := [
  ⟨3321407,3618990⟩,
  ⟨3321348,3618935⟩,
  ⟨3321288,3618881⟩,
  ⟨3321228,3618827⟩,
  ⟨3321168,3618772⟩,
  ⟨3321109,3618718⟩,
  ⟨3321049,3618664⟩,
  ⟨3320989,3618610⟩,
  ⟨3320930,3618555⟩,
  ⟨3320870,3618501⟩,
  ⟨3320811,3618447⟩,
  ⟨3320751,3618393⟩,
  ⟨3320691,3618339⟩,
  ⟨3320632,3618284⟩,
  ⟨3320572,3618230⟩,
  ⟨3320512,3618176⟩,
  ⟨3320453,3618122⟩,
  ⟨3320393,3618068⟩,
  ⟨3320334,3618013⟩,
  ⟨3320274,3617959⟩,
  ⟨3320214,3617905⟩,
  ⟨3320155,3617851⟩,
  ⟨3320095,3617797⟩,
  ⟨3320036,3617742⟩,
  ⟨3319976,3617688⟩,
  ⟨3319916,3617634⟩,
  ⟨3319857,3617580⟩,
  ⟨3319797,3617526⟩,
  ⟨3319738,3617472⟩,
  ⟨3319678,3617417⟩,
  ⟨3319619,3617363⟩,
  ⟨3319559,3617309⟩
]

theorem screenA111900Block09536_09568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09536 screenA111900Boundary09568 screenA111900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9536 screenA111900Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09568_09600 : List CellEndpoint := [
  ⟨3319500,3617255⟩,
  ⟨3319440,3617201⟩,
  ⟨3319381,3617147⟩,
  ⟨3319321,3617093⟩,
  ⟨3319262,3617039⟩,
  ⟨3319202,3616985⟩,
  ⟨3319143,3616930⟩,
  ⟨3319083,3616876⟩,
  ⟨3319024,3616822⟩,
  ⟨3318964,3616768⟩,
  ⟨3318905,3616714⟩,
  ⟨3318845,3616660⟩,
  ⟨3318786,3616606⟩,
  ⟨3318726,3616552⟩,
  ⟨3318667,3616498⟩,
  ⟨3318607,3616444⟩,
  ⟨3318548,3616390⟩,
  ⟨3318488,3616336⟩,
  ⟨3318429,3616282⟩,
  ⟨3318369,3616228⟩,
  ⟨3318310,3616174⟩,
  ⟨3318251,3616120⟩,
  ⟨3318191,3616066⟩,
  ⟨3318132,3616012⟩,
  ⟨3318072,3615958⟩,
  ⟨3318013,3615904⟩,
  ⟨3317953,3615850⟩,
  ⟨3317894,3615796⟩,
  ⟨3317835,3615742⟩,
  ⟨3317775,3615688⟩,
  ⟨3317716,3615634⟩,
  ⟨3317657,3615580⟩
]

theorem screenA111900Block09568_09600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09568 screenA111900Boundary09600 screenA111900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9568 screenA111900Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09600_09632 : List CellEndpoint := [
  ⟨3317597,3615526⟩,
  ⟨3317538,3615472⟩,
  ⟨3317478,3615418⟩,
  ⟨3317419,3615364⟩,
  ⟨3317360,3615310⟩,
  ⟨3317300,3615256⟩,
  ⟨3317241,3615202⟩,
  ⟨3317182,3615148⟩,
  ⟨3317122,3615094⟩,
  ⟨3317063,3615040⟩,
  ⟨3317004,3614986⟩,
  ⟨3316944,3614932⟩,
  ⟨3316885,3614878⟩,
  ⟨3316826,3614825⟩,
  ⟨3316766,3614771⟩,
  ⟨3316707,3614717⟩,
  ⟨3316648,3614663⟩,
  ⟨3316588,3614609⟩,
  ⟨3316529,3614555⟩,
  ⟨3316470,3614501⟩,
  ⟨3316411,3614447⟩,
  ⟨3316351,3614393⟩,
  ⟨3316292,3614340⟩,
  ⟨3316233,3614286⟩,
  ⟨3316173,3614232⟩,
  ⟨3316114,3614178⟩,
  ⟨3316055,3614124⟩,
  ⟨3315996,3614070⟩,
  ⟨3315936,3614017⟩,
  ⟨3315877,3613963⟩,
  ⟨3315818,3613909⟩,
  ⟨3315759,3613855⟩
]

theorem screenA111900Block09600_09632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09600 screenA111900Boundary09632 screenA111900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9600 screenA111900Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09632_09664 : List CellEndpoint := [
  ⟨3315699,3613801⟩,
  ⟨3315640,3613747⟩,
  ⟨3315581,3613694⟩,
  ⟨3315522,3613640⟩,
  ⟨3315463,3613586⟩,
  ⟨3315403,3613532⟩,
  ⟨3315344,3613479⟩,
  ⟨3315285,3613425⟩,
  ⟨3315226,3613371⟩,
  ⟨3315167,3613317⟩,
  ⟨3315108,3613263⟩,
  ⟨3315048,3613210⟩,
  ⟨3314989,3613156⟩,
  ⟨3314930,3613102⟩,
  ⟨3314871,3613048⟩,
  ⟨3314812,3612995⟩,
  ⟨3314753,3612941⟩,
  ⟨3314693,3612887⟩,
  ⟨3314634,3612834⟩,
  ⟨3314575,3612780⟩,
  ⟨3314516,3612726⟩,
  ⟨3314457,3612672⟩,
  ⟨3314398,3612619⟩,
  ⟨3314339,3612565⟩,
  ⟨3314280,3612511⟩,
  ⟨3314220,3612458⟩,
  ⟨3314161,3612404⟩,
  ⟨3314102,3612350⟩,
  ⟨3314043,3612297⟩,
  ⟨3313984,3612243⟩,
  ⟨3313925,3612189⟩,
  ⟨3313866,3612136⟩
]

theorem screenA111900Block09632_09664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09632 screenA111900Boundary09664 screenA111900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9632 screenA111900Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09664_09696 : List CellEndpoint := [
  ⟨3313807,3612082⟩,
  ⟨3313748,3612028⟩,
  ⟨3313689,3611975⟩,
  ⟨3313630,3611921⟩,
  ⟨3313571,3611867⟩,
  ⟨3313511,3611814⟩,
  ⟨3313452,3611760⟩,
  ⟨3313393,3611706⟩,
  ⟨3313334,3611653⟩,
  ⟨3313275,3611599⟩,
  ⟨3313216,3611546⟩,
  ⟨3313157,3611492⟩,
  ⟨3313098,3611438⟩,
  ⟨3313039,3611385⟩,
  ⟨3312980,3611331⟩,
  ⟨3312921,3611278⟩,
  ⟨3312862,3611224⟩,
  ⟨3312803,3611170⟩,
  ⟨3312744,3611117⟩,
  ⟨3312685,3611063⟩,
  ⟨3312626,3611010⟩,
  ⟨3312567,3610956⟩,
  ⟨3312508,3610903⟩,
  ⟨3312449,3610849⟩,
  ⟨3312390,3610796⟩,
  ⟨3312332,3610742⟩,
  ⟨3312273,3610689⟩,
  ⟨3312214,3610635⟩,
  ⟨3312155,3610582⟩,
  ⟨3312096,3610528⟩,
  ⟨3312037,3610474⟩,
  ⟨3311978,3610421⟩
]

theorem screenA111900Block09664_09696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09664 screenA111900Boundary09696 screenA111900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9664 screenA111900Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09696_09728 : List CellEndpoint := [
  ⟨3311919,3610367⟩,
  ⟨3311860,3610314⟩,
  ⟨3311801,3610260⟩,
  ⟨3311742,3610207⟩,
  ⟨3311683,3610154⟩,
  ⟨3311625,3610100⟩,
  ⟨3311566,3610047⟩,
  ⟨3311507,3609993⟩,
  ⟨3311448,3609940⟩,
  ⟨3311389,3609886⟩,
  ⟨3311330,3609833⟩,
  ⟨3311271,3609779⟩,
  ⟨3311212,3609726⟩,
  ⟨3311154,3609672⟩,
  ⟨3311095,3609619⟩,
  ⟨3311036,3609566⟩,
  ⟨3310977,3609512⟩,
  ⟨3310918,3609459⟩,
  ⟨3310859,3609405⟩,
  ⟨3310800,3609352⟩,
  ⟨3310742,3609298⟩,
  ⟨3310683,3609245⟩,
  ⟨3310624,3609192⟩,
  ⟨3310565,3609138⟩,
  ⟨3310506,3609085⟩,
  ⟨3310448,3609032⟩,
  ⟨3310389,3608978⟩,
  ⟨3310330,3608925⟩,
  ⟨3310271,3608871⟩,
  ⟨3310212,3608818⟩,
  ⟨3310154,3608765⟩,
  ⟨3310095,3608711⟩
]

theorem screenA111900Block09696_09728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09696 screenA111900Boundary09728 screenA111900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9696 screenA111900Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09216_09280 : List CellEndpoint := screenA111900Rows09216_09248++screenA111900Rows09248_09280
theorem screenA111900Block09216_09280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09216 screenA111900Boundary09280 screenA111900Rows09216_09280 :=
  screenA111900Block09216_09248.append screenA111900Block09248_09280

def screenA111900Rows09280_09344 : List CellEndpoint := screenA111900Rows09280_09312++screenA111900Rows09312_09344
theorem screenA111900Block09280_09344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09280 screenA111900Boundary09344 screenA111900Rows09280_09344 :=
  screenA111900Block09280_09312.append screenA111900Block09312_09344

def screenA111900Rows09216_09344 : List CellEndpoint := screenA111900Rows09216_09280++screenA111900Rows09280_09344
theorem screenA111900Block09216_09344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09216 screenA111900Boundary09344 screenA111900Rows09216_09344 :=
  screenA111900Block09216_09280.append screenA111900Block09280_09344

def screenA111900Rows09344_09408 : List CellEndpoint := screenA111900Rows09344_09376++screenA111900Rows09376_09408
theorem screenA111900Block09344_09408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09344 screenA111900Boundary09408 screenA111900Rows09344_09408 :=
  screenA111900Block09344_09376.append screenA111900Block09376_09408

def screenA111900Rows09408_09472 : List CellEndpoint := screenA111900Rows09408_09440++screenA111900Rows09440_09472
theorem screenA111900Block09408_09472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09408 screenA111900Boundary09472 screenA111900Rows09408_09472 :=
  screenA111900Block09408_09440.append screenA111900Block09440_09472

def screenA111900Rows09344_09472 : List CellEndpoint := screenA111900Rows09344_09408++screenA111900Rows09408_09472
theorem screenA111900Block09344_09472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09344 screenA111900Boundary09472 screenA111900Rows09344_09472 :=
  screenA111900Block09344_09408.append screenA111900Block09408_09472

def screenA111900Rows09216_09472 : List CellEndpoint := screenA111900Rows09216_09344++screenA111900Rows09344_09472
theorem screenA111900Block09216_09472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09216 screenA111900Boundary09472 screenA111900Rows09216_09472 :=
  screenA111900Block09216_09344.append screenA111900Block09344_09472

def screenA111900Rows09472_09536 : List CellEndpoint := screenA111900Rows09472_09504++screenA111900Rows09504_09536
theorem screenA111900Block09472_09536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09472 screenA111900Boundary09536 screenA111900Rows09472_09536 :=
  screenA111900Block09472_09504.append screenA111900Block09504_09536

def screenA111900Rows09536_09600 : List CellEndpoint := screenA111900Rows09536_09568++screenA111900Rows09568_09600
theorem screenA111900Block09536_09600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09536 screenA111900Boundary09600 screenA111900Rows09536_09600 :=
  screenA111900Block09536_09568.append screenA111900Block09568_09600

def screenA111900Rows09472_09600 : List CellEndpoint := screenA111900Rows09472_09536++screenA111900Rows09536_09600
theorem screenA111900Block09472_09600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09472 screenA111900Boundary09600 screenA111900Rows09472_09600 :=
  screenA111900Block09472_09536.append screenA111900Block09536_09600

def screenA111900Rows09600_09664 : List CellEndpoint := screenA111900Rows09600_09632++screenA111900Rows09632_09664
theorem screenA111900Block09600_09664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09600 screenA111900Boundary09664 screenA111900Rows09600_09664 :=
  screenA111900Block09600_09632.append screenA111900Block09632_09664

def screenA111900Rows09664_09728 : List CellEndpoint := screenA111900Rows09664_09696++screenA111900Rows09696_09728
theorem screenA111900Block09664_09728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09664 screenA111900Boundary09728 screenA111900Rows09664_09728 :=
  screenA111900Block09664_09696.append screenA111900Block09696_09728

def screenA111900Rows09600_09728 : List CellEndpoint := screenA111900Rows09600_09664++screenA111900Rows09664_09728
theorem screenA111900Block09600_09728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09600 screenA111900Boundary09728 screenA111900Rows09600_09728 :=
  screenA111900Block09600_09664.append screenA111900Block09664_09728

def screenA111900Rows09472_09728 : List CellEndpoint := screenA111900Rows09472_09600++screenA111900Rows09600_09728
theorem screenA111900Block09472_09728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09472 screenA111900Boundary09728 screenA111900Rows09472_09728 :=
  screenA111900Block09472_09600.append screenA111900Block09600_09728

def screenA111900Rows09216_09728 : List CellEndpoint := screenA111900Rows09216_09472++screenA111900Rows09472_09728
theorem screenA111900Block09216_09728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09216 screenA111900Boundary09728 screenA111900Rows09216_09728 :=
  screenA111900Block09216_09472.append screenA111900Block09472_09728

end V8.RealModel.ScreenGrid
