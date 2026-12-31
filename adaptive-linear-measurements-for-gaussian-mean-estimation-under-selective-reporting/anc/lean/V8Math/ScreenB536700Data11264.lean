import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows11264_11296 : List CellEndpoint := [
  ⟨3676198,3950406⟩,
  ⟨3676152,3950363⟩,
  ⟨3676105,3950321⟩,
  ⟨3676059,3950278⟩,
  ⟨3676012,3950236⟩,
  ⟨3675966,3950193⟩,
  ⟨3675919,3950151⟩,
  ⟨3675873,3950109⟩,
  ⟨3675827,3950066⟩,
  ⟨3675780,3950024⟩,
  ⟨3675734,3949981⟩,
  ⟨3675687,3949939⟩,
  ⟨3675641,3949896⟩,
  ⟨3675595,3949854⟩,
  ⟨3675548,3949811⟩,
  ⟨3675502,3949769⟩,
  ⟨3675455,3949726⟩,
  ⟨3675409,3949684⟩,
  ⟨3675363,3949642⟩,
  ⟨3675316,3949599⟩,
  ⟨3675270,3949557⟩,
  ⟨3675223,3949514⟩,
  ⟨3675177,3949472⟩,
  ⟨3675131,3949429⟩,
  ⟨3675084,3949387⟩,
  ⟨3675038,3949345⟩,
  ⟨3674992,3949302⟩,
  ⟨3674945,3949260⟩,
  ⟨3674899,3949217⟩,
  ⟨3674853,3949175⟩,
  ⟨3674806,3949133⟩,
  ⟨3674760,3949090⟩
]

theorem screenB536700Block11264_11296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary11296 screenB536700Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11264 screenB536700Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11296_11328 : List CellEndpoint := [
  ⟨3674713,3949048⟩,
  ⟨3674667,3949005⟩,
  ⟨3674621,3948963⟩,
  ⟨3674574,3948921⟩,
  ⟨3674528,3948878⟩,
  ⟨3674482,3948836⟩,
  ⟨3674436,3948794⟩,
  ⟨3674389,3948751⟩,
  ⟨3674343,3948709⟩,
  ⟨3674297,3948666⟩,
  ⟨3674250,3948624⟩,
  ⟨3674204,3948582⟩,
  ⟨3674158,3948539⟩,
  ⟨3674111,3948497⟩,
  ⟨3674065,3948455⟩,
  ⟨3674019,3948412⟩,
  ⟨3673973,3948370⟩,
  ⟨3673926,3948328⟩,
  ⟨3673880,3948285⟩,
  ⟨3673834,3948243⟩,
  ⟨3673787,3948201⟩,
  ⟨3673741,3948158⟩,
  ⟨3673695,3948116⟩,
  ⟨3673649,3948074⟩,
  ⟨3673602,3948031⟩,
  ⟨3673556,3947989⟩,
  ⟨3673510,3947947⟩,
  ⟨3673464,3947905⟩,
  ⟨3673417,3947862⟩,
  ⟨3673371,3947820⟩,
  ⟨3673325,3947778⟩,
  ⟨3673279,3947735⟩
]

theorem screenB536700Block11296_11328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11296 screenB536700Boundary11328 screenB536700Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11296 screenB536700Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11328_11360 : List CellEndpoint := [
  ⟨3673232,3947693⟩,
  ⟨3673186,3947651⟩,
  ⟨3673140,3947609⟩,
  ⟨3673094,3947566⟩,
  ⟨3673048,3947524⟩,
  ⟨3673001,3947482⟩,
  ⟨3672955,3947439⟩,
  ⟨3672909,3947397⟩,
  ⟨3672863,3947355⟩,
  ⟨3672817,3947313⟩,
  ⟨3672770,3947270⟩,
  ⟨3672724,3947228⟩,
  ⟨3672678,3947186⟩,
  ⟨3672632,3947144⟩,
  ⟨3672586,3947102⟩,
  ⟨3672539,3947059⟩,
  ⟨3672493,3947017⟩,
  ⟨3672447,3946975⟩,
  ⟨3672401,3946933⟩,
  ⟨3672355,3946890⟩,
  ⟨3672309,3946848⟩,
  ⟨3672262,3946806⟩,
  ⟨3672216,3946764⟩,
  ⟨3672170,3946722⟩,
  ⟨3672124,3946679⟩,
  ⟨3672078,3946637⟩,
  ⟨3672032,3946595⟩,
  ⟨3671986,3946553⟩,
  ⟨3671939,3946511⟩,
  ⟨3671893,3946468⟩,
  ⟨3671847,3946426⟩,
  ⟨3671801,3946384⟩
]

theorem screenB536700Block11328_11360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11328 screenB536700Boundary11360 screenB536700Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11328 screenB536700Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11360_11392 : List CellEndpoint := [
  ⟨3671755,3946342⟩,
  ⟨3671709,3946300⟩,
  ⟨3671663,3946257⟩,
  ⟨3671616,3946215⟩,
  ⟨3671570,3946173⟩,
  ⟨3671524,3946131⟩,
  ⟨3671478,3946089⟩,
  ⟨3671432,3946047⟩,
  ⟨3671386,3946005⟩,
  ⟨3671340,3945962⟩,
  ⟨3671294,3945920⟩,
  ⟨3671248,3945878⟩,
  ⟨3671202,3945836⟩,
  ⟨3671155,3945794⟩,
  ⟨3671109,3945752⟩,
  ⟨3671063,3945710⟩,
  ⟨3671017,3945667⟩,
  ⟨3670971,3945625⟩,
  ⟨3670925,3945583⟩,
  ⟨3670879,3945541⟩,
  ⟨3670833,3945499⟩,
  ⟨3670787,3945457⟩,
  ⟨3670741,3945415⟩,
  ⟨3670695,3945373⟩,
  ⟨3670649,3945331⟩,
  ⟨3670603,3945289⟩,
  ⟨3670557,3945246⟩,
  ⟨3670511,3945204⟩,
  ⟨3670465,3945162⟩,
  ⟨3670419,3945120⟩,
  ⟨3670373,3945078⟩,
  ⟨3670326,3945036⟩
]

theorem screenB536700Block11360_11392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11360 screenB536700Boundary11392 screenB536700Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11360 screenB536700Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11392_11424 : List CellEndpoint := [
  ⟨3670280,3944994⟩,
  ⟨3670234,3944952⟩,
  ⟨3670188,3944910⟩,
  ⟨3670142,3944868⟩,
  ⟨3670096,3944826⟩,
  ⟨3670050,3944784⟩,
  ⟨3670004,3944742⟩,
  ⟨3669958,3944700⟩,
  ⟨3669912,3944657⟩,
  ⟨3669866,3944615⟩,
  ⟨3669820,3944573⟩,
  ⟨3669774,3944531⟩,
  ⟨3669728,3944489⟩,
  ⟨3669682,3944447⟩,
  ⟨3669636,3944405⟩,
  ⟨3669590,3944363⟩,
  ⟨3669544,3944321⟩,
  ⟨3669498,3944279⟩,
  ⟨3669452,3944237⟩,
  ⟨3669406,3944195⟩,
  ⟨3669361,3944153⟩,
  ⟨3669315,3944111⟩,
  ⟨3669269,3944069⟩,
  ⟨3669223,3944027⟩,
  ⟨3669177,3943985⟩,
  ⟨3669131,3943943⟩,
  ⟨3669085,3943901⟩,
  ⟨3669039,3943859⟩,
  ⟨3668993,3943817⟩,
  ⟨3668947,3943775⟩,
  ⟨3668901,3943733⟩,
  ⟨3668855,3943691⟩
]

theorem screenB536700Block11392_11424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11392 screenB536700Boundary11424 screenB536700Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11392 screenB536700Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11424_11456 : List CellEndpoint := [
  ⟨3668809,3943649⟩,
  ⟨3668763,3943607⟩,
  ⟨3668717,3943565⟩,
  ⟨3668672,3943524⟩,
  ⟨3668626,3943482⟩,
  ⟨3668580,3943440⟩,
  ⟨3668534,3943398⟩,
  ⟨3668488,3943356⟩,
  ⟨3668442,3943314⟩,
  ⟨3668396,3943272⟩,
  ⟨3668350,3943230⟩,
  ⟨3668304,3943188⟩,
  ⟨3668258,3943146⟩,
  ⟨3668213,3943104⟩,
  ⟨3668167,3943062⟩,
  ⟨3668121,3943020⟩,
  ⟨3668075,3942978⟩,
  ⟨3668029,3942937⟩,
  ⟨3667983,3942895⟩,
  ⟨3667937,3942853⟩,
  ⟨3667892,3942811⟩,
  ⟨3667846,3942769⟩,
  ⟨3667800,3942727⟩,
  ⟨3667754,3942685⟩,
  ⟨3667708,3942643⟩,
  ⟨3667662,3942601⟩,
  ⟨3667616,3942559⟩,
  ⟨3667571,3942518⟩,
  ⟨3667525,3942476⟩,
  ⟨3667479,3942434⟩,
  ⟨3667433,3942392⟩,
  ⟨3667387,3942350⟩
]

theorem screenB536700Block11424_11456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11424 screenB536700Boundary11456 screenB536700Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11424 screenB536700Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11456_11488 : List CellEndpoint := [
  ⟨3667342,3942308⟩,
  ⟨3667296,3942266⟩,
  ⟨3667250,3942225⟩,
  ⟨3667204,3942183⟩,
  ⟨3667158,3942141⟩,
  ⟨3667112,3942099⟩,
  ⟨3667067,3942057⟩,
  ⟨3667021,3942015⟩,
  ⟨3666975,3941973⟩,
  ⟨3666929,3941932⟩,
  ⟨3666884,3941890⟩,
  ⟨3666838,3941848⟩,
  ⟨3666792,3941806⟩,
  ⟨3666746,3941764⟩,
  ⟨3666700,3941723⟩,
  ⟨3666655,3941681⟩,
  ⟨3666609,3941639⟩,
  ⟨3666563,3941597⟩,
  ⟨3666517,3941555⟩,
  ⟨3666472,3941514⟩,
  ⟨3666426,3941472⟩,
  ⟨3666380,3941430⟩,
  ⟨3666334,3941388⟩,
  ⟨3666289,3941346⟩,
  ⟨3666243,3941305⟩,
  ⟨3666197,3941263⟩,
  ⟨3666151,3941221⟩,
  ⟨3666106,3941179⟩,
  ⟨3666060,3941137⟩,
  ⟨3666014,3941096⟩,
  ⟨3665969,3941054⟩,
  ⟨3665923,3941012⟩
]

theorem screenB536700Block11456_11488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11456 screenB536700Boundary11488 screenB536700Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11456 screenB536700Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11488_11520 : List CellEndpoint := [
  ⟨3665877,3940970⟩,
  ⟨3665831,3940929⟩,
  ⟨3665786,3940887⟩,
  ⟨3665740,3940845⟩,
  ⟨3665694,3940803⟩,
  ⟨3665649,3940762⟩,
  ⟨3665603,3940720⟩,
  ⟨3665557,3940678⟩,
  ⟨3665511,3940636⟩,
  ⟨3665466,3940595⟩,
  ⟨3665420,3940553⟩,
  ⟨3665374,3940511⟩,
  ⟨3665329,3940470⟩,
  ⟨3665283,3940428⟩,
  ⟨3665237,3940386⟩,
  ⟨3665192,3940344⟩,
  ⟨3665146,3940303⟩,
  ⟨3665100,3940261⟩,
  ⟨3665055,3940219⟩,
  ⟨3665009,3940178⟩,
  ⟨3664963,3940136⟩,
  ⟨3664918,3940094⟩,
  ⟨3664872,3940053⟩,
  ⟨3664826,3940011⟩,
  ⟨3664781,3939969⟩,
  ⟨3664735,3939928⟩,
  ⟨3664689,3939886⟩,
  ⟨3664644,3939844⟩,
  ⟨3664598,3939803⟩,
  ⟨3664553,3939761⟩,
  ⟨3664507,3939719⟩,
  ⟨3664461,3939678⟩
]

theorem screenB536700Block11488_11520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11488 screenB536700Boundary11520 screenB536700Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11488 screenB536700Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11520_11552 : List CellEndpoint := [
  ⟨3664416,3939636⟩,
  ⟨3664370,3939594⟩,
  ⟨3664324,3939553⟩,
  ⟨3664279,3939511⟩,
  ⟨3664233,3939469⟩,
  ⟨3664188,3939428⟩,
  ⟨3664142,3939386⟩,
  ⟨3664096,3939344⟩,
  ⟨3664051,3939303⟩,
  ⟨3664005,3939261⟩,
  ⟨3663960,3939220⟩,
  ⟨3663914,3939178⟩,
  ⟨3663868,3939136⟩,
  ⟨3663823,3939095⟩,
  ⟨3663777,3939053⟩,
  ⟨3663732,3939011⟩,
  ⟨3663686,3938970⟩,
  ⟨3663641,3938928⟩,
  ⟨3663595,3938887⟩,
  ⟨3663549,3938845⟩,
  ⟨3663504,3938803⟩,
  ⟨3663458,3938762⟩,
  ⟨3663413,3938720⟩,
  ⟨3663367,3938679⟩,
  ⟨3663322,3938637⟩,
  ⟨3663276,3938596⟩,
  ⟨3663231,3938554⟩,
  ⟨3663185,3938512⟩,
  ⟨3663140,3938471⟩,
  ⟨3663094,3938429⟩,
  ⟨3663049,3938388⟩,
  ⟨3663003,3938346⟩
]

theorem screenB536700Block11520_11552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11520 screenB536700Boundary11552 screenB536700Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11520 screenB536700Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11552_11584 : List CellEndpoint := [
  ⟨3662958,3938305⟩,
  ⟨3662912,3938263⟩,
  ⟨3662866,3938222⟩,
  ⟨3662821,3938180⟩,
  ⟨3662775,3938138⟩,
  ⟨3662730,3938097⟩,
  ⟨3662684,3938055⟩,
  ⟨3662639,3938014⟩,
  ⟨3662594,3937972⟩,
  ⟨3662548,3937931⟩,
  ⟨3662503,3937889⟩,
  ⟨3662457,3937848⟩,
  ⟨3662412,3937806⟩,
  ⟨3662366,3937765⟩,
  ⟨3662321,3937723⟩,
  ⟨3662275,3937682⟩,
  ⟨3662230,3937640⟩,
  ⟨3662184,3937599⟩,
  ⟨3662139,3937557⟩,
  ⟨3662093,3937516⟩,
  ⟨3662048,3937474⟩,
  ⟨3662002,3937433⟩,
  ⟨3661957,3937391⟩,
  ⟨3661912,3937350⟩,
  ⟨3661866,3937308⟩,
  ⟨3661821,3937267⟩,
  ⟨3661775,3937225⟩,
  ⟨3661730,3937184⟩,
  ⟨3661684,3937143⟩,
  ⟨3661639,3937101⟩,
  ⟨3661594,3937060⟩,
  ⟨3661548,3937018⟩
]

theorem screenB536700Block11552_11584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11552 screenB536700Boundary11584 screenB536700Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11552 screenB536700Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11584_11616 : List CellEndpoint := [
  ⟨3661503,3936977⟩,
  ⟨3661457,3936935⟩,
  ⟨3661412,3936894⟩,
  ⟨3661367,3936852⟩,
  ⟨3661321,3936811⟩,
  ⟨3661276,3936769⟩,
  ⟨3661230,3936728⟩,
  ⟨3661185,3936687⟩,
  ⟨3661140,3936645⟩,
  ⟨3661094,3936604⟩,
  ⟨3661049,3936562⟩,
  ⟨3661004,3936521⟩,
  ⟨3660958,3936480⟩,
  ⟨3660913,3936438⟩,
  ⟨3660867,3936397⟩,
  ⟨3660822,3936355⟩,
  ⟨3660777,3936314⟩,
  ⟨3660731,3936273⟩,
  ⟨3660686,3936231⟩,
  ⟨3660641,3936190⟩,
  ⟨3660595,3936148⟩,
  ⟨3660550,3936107⟩,
  ⟨3660505,3936066⟩,
  ⟨3660459,3936024⟩,
  ⟨3660414,3935983⟩,
  ⟨3660369,3935941⟩,
  ⟨3660323,3935900⟩,
  ⟨3660278,3935859⟩,
  ⟨3660233,3935817⟩,
  ⟨3660187,3935776⟩,
  ⟨3660142,3935735⟩,
  ⟨3660097,3935693⟩
]

theorem screenB536700Block11584_11616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11584 screenB536700Boundary11616 screenB536700Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11584 screenB536700Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11616_11648 : List CellEndpoint := [
  ⟨3660051,3935652⟩,
  ⟨3660006,3935611⟩,
  ⟨3659961,3935569⟩,
  ⟨3659915,3935528⟩,
  ⟨3659870,3935487⟩,
  ⟨3659825,3935445⟩,
  ⟨3659779,3935404⟩,
  ⟨3659734,3935363⟩,
  ⟨3659689,3935321⟩,
  ⟨3659644,3935280⟩,
  ⟨3659598,3935239⟩,
  ⟨3659553,3935197⟩,
  ⟨3659508,3935156⟩,
  ⟨3659462,3935115⟩,
  ⟨3659417,3935073⟩,
  ⟨3659372,3935032⟩,
  ⟨3659327,3934991⟩,
  ⟨3659281,3934950⟩,
  ⟨3659236,3934908⟩,
  ⟨3659191,3934867⟩,
  ⟨3659146,3934826⟩,
  ⟨3659100,3934784⟩,
  ⟨3659055,3934743⟩,
  ⟨3659010,3934702⟩,
  ⟨3658965,3934661⟩,
  ⟨3658919,3934619⟩,
  ⟨3658874,3934578⟩,
  ⟨3658829,3934537⟩,
  ⟨3658784,3934496⟩,
  ⟨3658738,3934454⟩,
  ⟨3658693,3934413⟩,
  ⟨3658648,3934372⟩
]

theorem screenB536700Block11616_11648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11616 screenB536700Boundary11648 screenB536700Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11616 screenB536700Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11648_11680 : List CellEndpoint := [
  ⟨3658603,3934331⟩,
  ⟨3658557,3934289⟩,
  ⟨3658512,3934248⟩,
  ⟨3658467,3934207⟩,
  ⟨3658422,3934166⟩,
  ⟨3658377,3934124⟩,
  ⟨3658331,3934083⟩,
  ⟨3658286,3934042⟩,
  ⟨3658241,3934001⟩,
  ⟨3658196,3933959⟩,
  ⟨3658151,3933918⟩,
  ⟨3658105,3933877⟩,
  ⟨3658060,3933836⟩,
  ⟨3658015,3933795⟩,
  ⟨3657970,3933753⟩,
  ⟨3657925,3933712⟩,
  ⟨3657880,3933671⟩,
  ⟨3657834,3933630⟩,
  ⟨3657789,3933589⟩,
  ⟨3657744,3933547⟩,
  ⟨3657699,3933506⟩,
  ⟨3657654,3933465⟩,
  ⟨3657609,3933424⟩,
  ⟨3657563,3933383⟩,
  ⟨3657518,3933342⟩,
  ⟨3657473,3933300⟩,
  ⟨3657428,3933259⟩,
  ⟨3657383,3933218⟩,
  ⟨3657338,3933177⟩,
  ⟨3657293,3933136⟩,
  ⟨3657247,3933095⟩,
  ⟨3657202,3933053⟩
]

theorem screenB536700Block11648_11680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11648 screenB536700Boundary11680 screenB536700Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11648 screenB536700Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11680_11712 : List CellEndpoint := [
  ⟨3657157,3933012⟩,
  ⟨3657112,3932971⟩,
  ⟨3657067,3932930⟩,
  ⟨3657022,3932889⟩,
  ⟨3656977,3932848⟩,
  ⟨3656932,3932807⟩,
  ⟨3656887,3932766⟩,
  ⟨3656842,3932724⟩,
  ⟨3656796,3932683⟩,
  ⟨3656751,3932642⟩,
  ⟨3656706,3932601⟩,
  ⟨3656661,3932560⟩,
  ⟨3656616,3932519⟩,
  ⟨3656571,3932478⟩,
  ⟨3656526,3932437⟩,
  ⟨3656481,3932396⟩,
  ⟨3656436,3932354⟩,
  ⟨3656391,3932313⟩,
  ⟨3656346,3932272⟩,
  ⟨3656301,3932231⟩,
  ⟨3656256,3932190⟩,
  ⟨3656211,3932149⟩,
  ⟨3656165,3932108⟩,
  ⟨3656120,3932067⟩,
  ⟨3656075,3932026⟩,
  ⟨3656030,3931985⟩,
  ⟨3655985,3931944⟩,
  ⟨3655940,3931903⟩,
  ⟨3655895,3931862⟩,
  ⟨3655850,3931820⟩,
  ⟨3655805,3931779⟩,
  ⟨3655760,3931738⟩
]

theorem screenB536700Block11680_11712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11680 screenB536700Boundary11712 screenB536700Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11680 screenB536700Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11712_11744 : List CellEndpoint := [
  ⟨3655715,3931697⟩,
  ⟨3655670,3931656⟩,
  ⟨3655625,3931615⟩,
  ⟨3655580,3931574⟩,
  ⟨3655535,3931533⟩,
  ⟨3655490,3931492⟩,
  ⟨3655445,3931451⟩,
  ⟨3655400,3931410⟩,
  ⟨3655355,3931369⟩,
  ⟨3655310,3931328⟩,
  ⟨3655265,3931287⟩,
  ⟨3655220,3931246⟩,
  ⟨3655175,3931205⟩,
  ⟨3655130,3931164⟩,
  ⟨3655085,3931123⟩,
  ⟨3655040,3931082⟩,
  ⟨3654995,3931041⟩,
  ⟨3654950,3931000⟩,
  ⟨3654905,3930959⟩,
  ⟨3654860,3930918⟩,
  ⟨3654815,3930877⟩,
  ⟨3654770,3930836⟩,
  ⟨3654726,3930795⟩,
  ⟨3654681,3930754⟩,
  ⟨3654636,3930713⟩,
  ⟨3654591,3930672⟩,
  ⟨3654546,3930631⟩,
  ⟨3654501,3930590⟩,
  ⟨3654456,3930549⟩,
  ⟨3654411,3930508⟩,
  ⟨3654366,3930467⟩,
  ⟨3654321,3930426⟩
]

theorem screenB536700Block11712_11744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11712 screenB536700Boundary11744 screenB536700Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11712 screenB536700Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11744_11776 : List CellEndpoint := [
  ⟨3654276,3930386⟩,
  ⟨3654231,3930345⟩,
  ⟨3654186,3930304⟩,
  ⟨3654141,3930263⟩,
  ⟨3654097,3930222⟩,
  ⟨3654052,3930181⟩,
  ⟨3654007,3930140⟩,
  ⟨3653962,3930099⟩,
  ⟨3653917,3930058⟩,
  ⟨3653872,3930017⟩,
  ⟨3653827,3929976⟩,
  ⟨3653782,3929935⟩,
  ⟨3653737,3929894⟩,
  ⟨3653693,3929853⟩,
  ⟨3653648,3929813⟩,
  ⟨3653603,3929772⟩,
  ⟨3653558,3929731⟩,
  ⟨3653513,3929690⟩,
  ⟨3653468,3929649⟩,
  ⟨3653423,3929608⟩,
  ⟨3653379,3929567⟩,
  ⟨3653334,3929526⟩,
  ⟨3653289,3929485⟩,
  ⟨3653244,3929445⟩,
  ⟨3653199,3929404⟩,
  ⟨3653154,3929363⟩,
  ⟨3653109,3929322⟩,
  ⟨3653065,3929281⟩,
  ⟨3653020,3929240⟩,
  ⟨3652975,3929199⟩,
  ⟨3652930,3929159⟩,
  ⟨3652885,3929118⟩
]

theorem screenB536700Block11744_11776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11744 screenB536700Boundary11776 screenB536700Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11744 screenB536700Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11776_11808 : List CellEndpoint := [
  ⟨3652840,3929077⟩,
  ⟨3652796,3929036⟩,
  ⟨3652751,3928995⟩,
  ⟨3652706,3928954⟩,
  ⟨3652661,3928914⟩,
  ⟨3652616,3928873⟩,
  ⟨3652571,3928832⟩,
  ⟨3652527,3928791⟩,
  ⟨3652482,3928750⟩,
  ⟨3652437,3928709⟩,
  ⟨3652392,3928669⟩,
  ⟨3652347,3928628⟩,
  ⟨3652303,3928587⟩,
  ⟨3652258,3928546⟩,
  ⟨3652213,3928505⟩,
  ⟨3652168,3928465⟩,
  ⟨3652123,3928424⟩,
  ⟨3652079,3928383⟩,
  ⟨3652034,3928342⟩,
  ⟨3651989,3928301⟩,
  ⟨3651944,3928261⟩,
  ⟨3651900,3928220⟩,
  ⟨3651855,3928179⟩,
  ⟨3651810,3928138⟩,
  ⟨3651765,3928097⟩,
  ⟨3651721,3928057⟩,
  ⟨3651676,3928016⟩,
  ⟨3651631,3927975⟩,
  ⟨3651586,3927934⟩,
  ⟨3651542,3927894⟩,
  ⟨3651497,3927853⟩,
  ⟨3651452,3927812⟩
]

theorem screenB536700Block11776_11808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11776 screenB536700Boundary11808 screenB536700Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11776 screenB536700Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11808_11840 : List CellEndpoint := [
  ⟨3651407,3927771⟩,
  ⟨3651363,3927731⟩,
  ⟨3651318,3927690⟩,
  ⟨3651273,3927649⟩,
  ⟨3651228,3927608⟩,
  ⟨3651184,3927568⟩,
  ⟨3651139,3927527⟩,
  ⟨3651094,3927486⟩,
  ⟨3651050,3927446⟩,
  ⟨3651005,3927405⟩,
  ⟨3650960,3927364⟩,
  ⟨3650916,3927323⟩,
  ⟨3650871,3927283⟩,
  ⟨3650826,3927242⟩,
  ⟨3650781,3927201⟩,
  ⟨3650737,3927161⟩,
  ⟨3650692,3927120⟩,
  ⟨3650647,3927079⟩,
  ⟨3650603,3927038⟩,
  ⟨3650558,3926998⟩,
  ⟨3650513,3926957⟩,
  ⟨3650469,3926916⟩,
  ⟨3650424,3926876⟩,
  ⟨3650379,3926835⟩,
  ⟨3650335,3926794⟩,
  ⟨3650290,3926754⟩,
  ⟨3650245,3926713⟩,
  ⟨3650201,3926672⟩,
  ⟨3650156,3926632⟩,
  ⟨3650111,3926591⟩,
  ⟨3650067,3926550⟩,
  ⟨3650022,3926510⟩
]

theorem screenB536700Block11808_11840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11808 screenB536700Boundary11840 screenB536700Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11808 screenB536700Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11840_11872 : List CellEndpoint := [
  ⟨3649978,3926469⟩,
  ⟨3649933,3926428⟩,
  ⟨3649888,3926388⟩,
  ⟨3649844,3926347⟩,
  ⟨3649799,3926306⟩,
  ⟨3649754,3926266⟩,
  ⟨3649710,3926225⟩,
  ⟨3649665,3926185⟩,
  ⟨3649621,3926144⟩,
  ⟨3649576,3926103⟩,
  ⟨3649531,3926063⟩,
  ⟨3649487,3926022⟩,
  ⟨3649442,3925981⟩,
  ⟨3649398,3925941⟩,
  ⟨3649353,3925900⟩,
  ⟨3649308,3925860⟩,
  ⟨3649264,3925819⟩,
  ⟨3649219,3925778⟩,
  ⟨3649175,3925738⟩,
  ⟨3649130,3925697⟩,
  ⟨3649086,3925657⟩,
  ⟨3649041,3925616⟩,
  ⟨3648996,3925576⟩,
  ⟨3648952,3925535⟩,
  ⟨3648907,3925494⟩,
  ⟨3648863,3925454⟩,
  ⟨3648818,3925413⟩,
  ⟨3648774,3925373⟩,
  ⟨3648729,3925332⟩,
  ⟨3648685,3925292⟩,
  ⟨3648640,3925251⟩,
  ⟨3648596,3925210⟩
]

theorem screenB536700Block11840_11872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11840 screenB536700Boundary11872 screenB536700Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11840 screenB536700Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11872_11904 : List CellEndpoint := [
  ⟨3648551,3925170⟩,
  ⟨3648506,3925129⟩,
  ⟨3648462,3925089⟩,
  ⟨3648417,3925048⟩,
  ⟨3648373,3925008⟩,
  ⟨3648328,3924967⟩,
  ⟨3648284,3924927⟩,
  ⟨3648239,3924886⟩,
  ⟨3648195,3924846⟩,
  ⟨3648150,3924805⟩,
  ⟨3648106,3924764⟩,
  ⟨3648061,3924724⟩,
  ⟨3648017,3924683⟩,
  ⟨3647972,3924643⟩,
  ⟨3647928,3924602⟩,
  ⟨3647883,3924562⟩,
  ⟨3647839,3924521⟩,
  ⟨3647794,3924481⟩,
  ⟨3647750,3924440⟩,
  ⟨3647705,3924400⟩,
  ⟨3647661,3924359⟩,
  ⟨3647616,3924319⟩,
  ⟨3647572,3924278⟩,
  ⟨3647528,3924238⟩,
  ⟨3647483,3924197⟩,
  ⟨3647439,3924157⟩,
  ⟨3647394,3924117⟩,
  ⟨3647350,3924076⟩,
  ⟨3647305,3924036⟩,
  ⟨3647261,3923995⟩,
  ⟨3647216,3923955⟩,
  ⟨3647172,3923914⟩
]

theorem screenB536700Block11872_11904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11872 screenB536700Boundary11904 screenB536700Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11872 screenB536700Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11904_11936 : List CellEndpoint := [
  ⟨3647127,3923874⟩,
  ⟨3647083,3923833⟩,
  ⟨3647039,3923793⟩,
  ⟨3646994,3923752⟩,
  ⟨3646950,3923712⟩,
  ⟨3646905,3923672⟩,
  ⟨3646861,3923631⟩,
  ⟨3646816,3923591⟩,
  ⟨3646772,3923550⟩,
  ⟨3646728,3923510⟩,
  ⟨3646683,3923469⟩,
  ⟨3646639,3923429⟩,
  ⟨3646594,3923389⟩,
  ⟨3646550,3923348⟩,
  ⟨3646506,3923308⟩,
  ⟨3646461,3923267⟩,
  ⟨3646417,3923227⟩,
  ⟨3646372,3923186⟩,
  ⟨3646328,3923146⟩,
  ⟨3646284,3923106⟩,
  ⟨3646239,3923065⟩,
  ⟨3646195,3923025⟩,
  ⟨3646150,3922984⟩,
  ⟨3646106,3922944⟩,
  ⟨3646062,3922904⟩,
  ⟨3646017,3922863⟩,
  ⟨3645973,3922823⟩,
  ⟨3645929,3922783⟩,
  ⟨3645884,3922742⟩,
  ⟨3645840,3922702⟩,
  ⟨3645796,3922661⟩,
  ⟨3645751,3922621⟩
]

theorem screenB536700Block11904_11936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11904 screenB536700Boundary11936 screenB536700Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11904 screenB536700Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11936_11968 : List CellEndpoint := [
  ⟨3645707,3922581⟩,
  ⟨3645662,3922540⟩,
  ⟨3645618,3922500⟩,
  ⟨3645574,3922460⟩,
  ⟨3645529,3922419⟩,
  ⟨3645485,3922379⟩,
  ⟨3645441,3922339⟩,
  ⟨3645396,3922298⟩,
  ⟨3645352,3922258⟩,
  ⟨3645308,3922218⟩,
  ⟨3645263,3922177⟩,
  ⟨3645219,3922137⟩,
  ⟨3645175,3922097⟩,
  ⟨3645130,3922056⟩,
  ⟨3645086,3922016⟩,
  ⟨3645042,3921976⟩,
  ⟨3644998,3921935⟩,
  ⟨3644953,3921895⟩,
  ⟨3644909,3921855⟩,
  ⟨3644865,3921815⟩,
  ⟨3644820,3921774⟩,
  ⟨3644776,3921734⟩,
  ⟨3644732,3921694⟩,
  ⟨3644687,3921653⟩,
  ⟨3644643,3921613⟩,
  ⟨3644599,3921573⟩,
  ⟨3644555,3921532⟩,
  ⟨3644510,3921492⟩,
  ⟨3644466,3921452⟩,
  ⟨3644422,3921412⟩,
  ⟨3644378,3921371⟩,
  ⟨3644333,3921331⟩
]

theorem screenB536700Block11936_11968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11936 screenB536700Boundary11968 screenB536700Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11936 screenB536700Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11968_12000 : List CellEndpoint := [
  ⟨3644289,3921291⟩,
  ⟨3644245,3921251⟩,
  ⟨3644201,3921210⟩,
  ⟨3644156,3921170⟩,
  ⟨3644112,3921130⟩,
  ⟨3644068,3921090⟩,
  ⟨3644024,3921049⟩,
  ⟨3643979,3921009⟩,
  ⟨3643935,3920969⟩,
  ⟨3643891,3920929⟩,
  ⟨3643847,3920888⟩,
  ⟨3643802,3920848⟩,
  ⟨3643758,3920808⟩,
  ⟨3643714,3920768⟩,
  ⟨3643670,3920727⟩,
  ⟨3643626,3920687⟩,
  ⟨3643581,3920647⟩,
  ⟨3643537,3920607⟩,
  ⟨3643493,3920567⟩,
  ⟨3643449,3920526⟩,
  ⟨3643405,3920486⟩,
  ⟨3643360,3920446⟩,
  ⟨3643316,3920406⟩,
  ⟨3643272,3920366⟩,
  ⟨3643228,3920325⟩,
  ⟨3643184,3920285⟩,
  ⟨3643140,3920245⟩,
  ⟨3643095,3920205⟩,
  ⟨3643051,3920165⟩,
  ⟨3643007,3920125⟩,
  ⟨3642963,3920084⟩,
  ⟨3642919,3920044⟩
]

theorem screenB536700Block11968_12000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11968 screenB536700Boundary12000 screenB536700Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11968 screenB536700Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12000_12032 : List CellEndpoint := [
  ⟨3642875,3920004⟩,
  ⟨3642830,3919964⟩,
  ⟨3642786,3919924⟩,
  ⟨3642742,3919884⟩,
  ⟨3642698,3919843⟩,
  ⟨3642654,3919803⟩,
  ⟨3642610,3919763⟩,
  ⟨3642566,3919723⟩,
  ⟨3642521,3919683⟩,
  ⟨3642477,3919643⟩,
  ⟨3642433,3919602⟩,
  ⟨3642389,3919562⟩,
  ⟨3642345,3919522⟩,
  ⟨3642301,3919482⟩,
  ⟨3642257,3919442⟩,
  ⟨3642213,3919402⟩,
  ⟨3642168,3919362⟩,
  ⟨3642124,3919322⟩,
  ⟨3642080,3919281⟩,
  ⟨3642036,3919241⟩,
  ⟨3641992,3919201⟩,
  ⟨3641948,3919161⟩,
  ⟨3641904,3919121⟩,
  ⟨3641860,3919081⟩,
  ⟨3641816,3919041⟩,
  ⟨3641772,3919001⟩,
  ⟨3641727,3918961⟩,
  ⟨3641683,3918921⟩,
  ⟨3641639,3918881⟩,
  ⟨3641595,3918840⟩,
  ⟨3641551,3918800⟩,
  ⟨3641507,3918760⟩
]

theorem screenB536700Block12000_12032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12000 screenB536700Boundary12032 screenB536700Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12000 screenB536700Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12032_12064 : List CellEndpoint := [
  ⟨3641463,3918720⟩,
  ⟨3641419,3918680⟩,
  ⟨3641375,3918640⟩,
  ⟨3641331,3918600⟩,
  ⟨3641287,3918560⟩,
  ⟨3641243,3918520⟩,
  ⟨3641199,3918480⟩,
  ⟨3641155,3918440⟩,
  ⟨3641111,3918400⟩,
  ⟨3641067,3918360⟩,
  ⟨3641023,3918320⟩,
  ⟨3640979,3918280⟩,
  ⟨3640934,3918240⟩,
  ⟨3640890,3918200⟩,
  ⟨3640846,3918159⟩,
  ⟨3640802,3918119⟩,
  ⟨3640758,3918079⟩,
  ⟨3640714,3918039⟩,
  ⟨3640670,3917999⟩,
  ⟨3640626,3917959⟩,
  ⟨3640582,3917919⟩,
  ⟨3640538,3917879⟩,
  ⟨3640494,3917839⟩,
  ⟨3640450,3917799⟩,
  ⟨3640406,3917759⟩,
  ⟨3640362,3917719⟩,
  ⟨3640318,3917679⟩,
  ⟨3640274,3917639⟩,
  ⟨3640230,3917599⟩,
  ⟨3640186,3917559⟩,
  ⟨3640142,3917519⟩,
  ⟨3640098,3917479⟩
]

theorem screenB536700Block12032_12064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12032 screenB536700Boundary12064 screenB536700Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12032 screenB536700Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12064_12096 : List CellEndpoint := [
  ⟨3640054,3917439⟩,
  ⟨3640010,3917399⟩,
  ⟨3639966,3917359⟩,
  ⟨3639922,3917320⟩,
  ⟨3639879,3917280⟩,
  ⟨3639835,3917240⟩,
  ⟨3639791,3917200⟩,
  ⟨3639747,3917160⟩,
  ⟨3639703,3917120⟩,
  ⟨3639659,3917080⟩,
  ⟨3639615,3917040⟩,
  ⟨3639571,3917000⟩,
  ⟨3639527,3916960⟩,
  ⟨3639483,3916920⟩,
  ⟨3639439,3916880⟩,
  ⟨3639395,3916840⟩,
  ⟨3639351,3916800⟩,
  ⟨3639307,3916760⟩,
  ⟨3639263,3916720⟩,
  ⟨3639219,3916680⟩,
  ⟨3639175,3916640⟩,
  ⟨3639132,3916601⟩,
  ⟨3639088,3916561⟩,
  ⟨3639044,3916521⟩,
  ⟨3639000,3916481⟩,
  ⟨3638956,3916441⟩,
  ⟨3638912,3916401⟩,
  ⟨3638868,3916361⟩,
  ⟨3638824,3916321⟩,
  ⟨3638780,3916281⟩,
  ⟨3638736,3916241⟩,
  ⟨3638693,3916202⟩
]

theorem screenB536700Block12064_12096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12064 screenB536700Boundary12096 screenB536700Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12064 screenB536700Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12096_12128 : List CellEndpoint := [
  ⟨3638649,3916162⟩,
  ⟨3638605,3916122⟩,
  ⟨3638561,3916082⟩,
  ⟨3638517,3916042⟩,
  ⟨3638473,3916002⟩,
  ⟨3638429,3915962⟩,
  ⟨3638385,3915922⟩,
  ⟨3638342,3915883⟩,
  ⟨3638298,3915843⟩,
  ⟨3638254,3915803⟩,
  ⟨3638210,3915763⟩,
  ⟨3638166,3915723⟩,
  ⟨3638122,3915683⟩,
  ⟨3638078,3915643⟩,
  ⟨3638035,3915604⟩,
  ⟨3637991,3915564⟩,
  ⟨3637947,3915524⟩,
  ⟨3637903,3915484⟩,
  ⟨3637859,3915444⟩,
  ⟨3637815,3915404⟩,
  ⟨3637772,3915365⟩,
  ⟨3637728,3915325⟩,
  ⟨3637684,3915285⟩,
  ⟨3637640,3915245⟩,
  ⟨3637596,3915205⟩,
  ⟨3637553,3915166⟩,
  ⟨3637509,3915126⟩,
  ⟨3637465,3915086⟩,
  ⟨3637421,3915046⟩,
  ⟨3637377,3915006⟩,
  ⟨3637334,3914967⟩,
  ⟨3637290,3914927⟩
]

theorem screenB536700Block12096_12128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12096 screenB536700Boundary12128 screenB536700Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12096 screenB536700Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12128_12160 : List CellEndpoint := [
  ⟨3637246,3914887⟩,
  ⟨3637202,3914847⟩,
  ⟨3637158,3914807⟩,
  ⟨3637115,3914768⟩,
  ⟨3637071,3914728⟩,
  ⟨3637027,3914688⟩,
  ⟨3636983,3914648⟩,
  ⟨3636940,3914608⟩,
  ⟨3636896,3914569⟩,
  ⟨3636852,3914529⟩,
  ⟨3636808,3914489⟩,
  ⟨3636764,3914449⟩,
  ⟨3636721,3914410⟩,
  ⟨3636677,3914370⟩,
  ⟨3636633,3914330⟩,
  ⟨3636589,3914290⟩,
  ⟨3636546,3914251⟩,
  ⟨3636502,3914211⟩,
  ⟨3636458,3914171⟩,
  ⟨3636414,3914131⟩,
  ⟨3636371,3914092⟩,
  ⟨3636327,3914052⟩,
  ⟨3636283,3914012⟩,
  ⟨3636240,3913973⟩,
  ⟨3636196,3913933⟩,
  ⟨3636152,3913893⟩,
  ⟨3636108,3913853⟩,
  ⟨3636065,3913814⟩,
  ⟨3636021,3913774⟩,
  ⟨3635977,3913734⟩,
  ⟨3635934,3913695⟩,
  ⟨3635890,3913655⟩
]

theorem screenB536700Block12128_12160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12128 screenB536700Boundary12160 screenB536700Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12128 screenB536700Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12160_12192 : List CellEndpoint := [
  ⟨3635846,3913615⟩,
  ⟨3635802,3913575⟩,
  ⟨3635759,3913536⟩,
  ⟨3635715,3913496⟩,
  ⟨3635671,3913456⟩,
  ⟨3635628,3913417⟩,
  ⟨3635584,3913377⟩,
  ⟨3635540,3913337⟩,
  ⟨3635497,3913298⟩,
  ⟨3635453,3913258⟩,
  ⟨3635409,3913218⟩,
  ⟨3635366,3913179⟩,
  ⟨3635322,3913139⟩,
  ⟨3635278,3913099⟩,
  ⟨3635235,3913060⟩,
  ⟨3635191,3913020⟩,
  ⟨3635147,3912980⟩,
  ⟨3635104,3912941⟩,
  ⟨3635060,3912901⟩,
  ⟨3635016,3912861⟩,
  ⟨3634973,3912822⟩,
  ⟨3634929,3912782⟩,
  ⟨3634885,3912743⟩,
  ⟨3634842,3912703⟩,
  ⟨3634798,3912663⟩,
  ⟨3634755,3912624⟩,
  ⟨3634711,3912584⟩,
  ⟨3634667,3912544⟩,
  ⟨3634624,3912505⟩,
  ⟨3634580,3912465⟩,
  ⟨3634536,3912426⟩,
  ⟨3634493,3912386⟩
]

theorem screenB536700Block12160_12192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12160 screenB536700Boundary12192 screenB536700Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12160 screenB536700Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12192_12224 : List CellEndpoint := [
  ⟨3634449,3912346⟩,
  ⟨3634406,3912307⟩,
  ⟨3634362,3912267⟩,
  ⟨3634318,3912228⟩,
  ⟨3634275,3912188⟩,
  ⟨3634231,3912148⟩,
  ⟨3634188,3912109⟩,
  ⟨3634144,3912069⟩,
  ⟨3634100,3912030⟩,
  ⟨3634057,3911990⟩,
  ⟨3634013,3911950⟩,
  ⟨3633970,3911911⟩,
  ⟨3633926,3911871⟩,
  ⟨3633883,3911832⟩,
  ⟨3633839,3911792⟩,
  ⟨3633795,3911753⟩,
  ⟨3633752,3911713⟩,
  ⟨3633708,3911674⟩,
  ⟨3633665,3911634⟩,
  ⟨3633621,3911594⟩,
  ⟨3633578,3911555⟩,
  ⟨3633534,3911515⟩,
  ⟨3633491,3911476⟩,
  ⟨3633447,3911436⟩,
  ⟨3633403,3911397⟩,
  ⟨3633360,3911357⟩,
  ⟨3633316,3911318⟩,
  ⟨3633273,3911278⟩,
  ⟨3633229,3911239⟩,
  ⟨3633186,3911199⟩,
  ⟨3633142,3911160⟩,
  ⟨3633099,3911120⟩
]

theorem screenB536700Block12192_12224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12192 screenB536700Boundary12224 screenB536700Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12192 screenB536700Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12224_12256 : List CellEndpoint := [
  ⟨3633055,3911081⟩,
  ⟨3633012,3911041⟩,
  ⟨3632968,3911002⟩,
  ⟨3632925,3910962⟩,
  ⟨3632881,3910923⟩,
  ⟨3632838,3910883⟩,
  ⟨3632794,3910844⟩,
  ⟨3632751,3910804⟩,
  ⟨3632707,3910765⟩,
  ⟨3632664,3910725⟩,
  ⟨3632620,3910686⟩,
  ⟨3632577,3910646⟩,
  ⟨3632533,3910607⟩,
  ⟨3632490,3910567⟩,
  ⟨3632446,3910528⟩,
  ⟨3632403,3910488⟩,
  ⟨3632359,3910449⟩,
  ⟨3632316,3910409⟩,
  ⟨3632273,3910370⟩,
  ⟨3632229,3910330⟩,
  ⟨3632186,3910291⟩,
  ⟨3632142,3910251⟩,
  ⟨3632099,3910212⟩,
  ⟨3632055,3910173⟩,
  ⟨3632012,3910133⟩,
  ⟨3631968,3910094⟩,
  ⟨3631925,3910054⟩,
  ⟨3631881,3910015⟩,
  ⟨3631838,3909975⟩,
  ⟨3631795,3909936⟩,
  ⟨3631751,3909896⟩,
  ⟨3631708,3909857⟩
]

theorem screenB536700Block12224_12256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12224 screenB536700Boundary12256 screenB536700Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12224 screenB536700Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12256_12288 : List CellEndpoint := [
  ⟨3631664,3909818⟩,
  ⟨3631621,3909778⟩,
  ⟨3631577,3909739⟩,
  ⟨3631534,3909699⟩,
  ⟨3631491,3909660⟩,
  ⟨3631447,3909621⟩,
  ⟨3631404,3909581⟩,
  ⟨3631360,3909542⟩,
  ⟨3631317,3909502⟩,
  ⟨3631274,3909463⟩,
  ⟨3631230,3909424⟩,
  ⟨3631187,3909384⟩,
  ⟨3631143,3909345⟩,
  ⟨3631100,3909305⟩,
  ⟨3631057,3909266⟩,
  ⟨3631013,3909227⟩,
  ⟨3630970,3909187⟩,
  ⟨3630926,3909148⟩,
  ⟨3630883,3909109⟩,
  ⟨3630840,3909069⟩,
  ⟨3630796,3909030⟩,
  ⟨3630753,3908990⟩,
  ⟨3630710,3908951⟩,
  ⟨3630666,3908912⟩,
  ⟨3630623,3908872⟩,
  ⟨3630579,3908833⟩,
  ⟨3630536,3908794⟩,
  ⟨3630493,3908754⟩,
  ⟨3630449,3908715⟩,
  ⟨3630406,3908676⟩,
  ⟨3630363,3908636⟩,
  ⟨3630319,3908597⟩
]

theorem screenB536700Block12256_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12256 screenB536700Boundary12288 screenB536700Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12256 screenB536700Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11264_11328 : List CellEndpoint := screenB536700Rows11264_11296++screenB536700Rows11296_11328
theorem screenB536700Block11264_11328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary11328 screenB536700Rows11264_11328 :=
  screenB536700Block11264_11296.append screenB536700Block11296_11328

def screenB536700Rows11328_11392 : List CellEndpoint := screenB536700Rows11328_11360++screenB536700Rows11360_11392
theorem screenB536700Block11328_11392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11328 screenB536700Boundary11392 screenB536700Rows11328_11392 :=
  screenB536700Block11328_11360.append screenB536700Block11360_11392

def screenB536700Rows11264_11392 : List CellEndpoint := screenB536700Rows11264_11328++screenB536700Rows11328_11392
theorem screenB536700Block11264_11392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary11392 screenB536700Rows11264_11392 :=
  screenB536700Block11264_11328.append screenB536700Block11328_11392

def screenB536700Rows11392_11456 : List CellEndpoint := screenB536700Rows11392_11424++screenB536700Rows11424_11456
theorem screenB536700Block11392_11456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11392 screenB536700Boundary11456 screenB536700Rows11392_11456 :=
  screenB536700Block11392_11424.append screenB536700Block11424_11456

def screenB536700Rows11456_11520 : List CellEndpoint := screenB536700Rows11456_11488++screenB536700Rows11488_11520
theorem screenB536700Block11456_11520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11456 screenB536700Boundary11520 screenB536700Rows11456_11520 :=
  screenB536700Block11456_11488.append screenB536700Block11488_11520

def screenB536700Rows11392_11520 : List CellEndpoint := screenB536700Rows11392_11456++screenB536700Rows11456_11520
theorem screenB536700Block11392_11520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11392 screenB536700Boundary11520 screenB536700Rows11392_11520 :=
  screenB536700Block11392_11456.append screenB536700Block11456_11520

def screenB536700Rows11264_11520 : List CellEndpoint := screenB536700Rows11264_11392++screenB536700Rows11392_11520
theorem screenB536700Block11264_11520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary11520 screenB536700Rows11264_11520 :=
  screenB536700Block11264_11392.append screenB536700Block11392_11520

def screenB536700Rows11520_11584 : List CellEndpoint := screenB536700Rows11520_11552++screenB536700Rows11552_11584
theorem screenB536700Block11520_11584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11520 screenB536700Boundary11584 screenB536700Rows11520_11584 :=
  screenB536700Block11520_11552.append screenB536700Block11552_11584

def screenB536700Rows11584_11648 : List CellEndpoint := screenB536700Rows11584_11616++screenB536700Rows11616_11648
theorem screenB536700Block11584_11648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11584 screenB536700Boundary11648 screenB536700Rows11584_11648 :=
  screenB536700Block11584_11616.append screenB536700Block11616_11648

def screenB536700Rows11520_11648 : List CellEndpoint := screenB536700Rows11520_11584++screenB536700Rows11584_11648
theorem screenB536700Block11520_11648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11520 screenB536700Boundary11648 screenB536700Rows11520_11648 :=
  screenB536700Block11520_11584.append screenB536700Block11584_11648

def screenB536700Rows11648_11712 : List CellEndpoint := screenB536700Rows11648_11680++screenB536700Rows11680_11712
theorem screenB536700Block11648_11712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11648 screenB536700Boundary11712 screenB536700Rows11648_11712 :=
  screenB536700Block11648_11680.append screenB536700Block11680_11712

def screenB536700Rows11712_11776 : List CellEndpoint := screenB536700Rows11712_11744++screenB536700Rows11744_11776
theorem screenB536700Block11712_11776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11712 screenB536700Boundary11776 screenB536700Rows11712_11776 :=
  screenB536700Block11712_11744.append screenB536700Block11744_11776

def screenB536700Rows11648_11776 : List CellEndpoint := screenB536700Rows11648_11712++screenB536700Rows11712_11776
theorem screenB536700Block11648_11776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11648 screenB536700Boundary11776 screenB536700Rows11648_11776 :=
  screenB536700Block11648_11712.append screenB536700Block11712_11776

def screenB536700Rows11520_11776 : List CellEndpoint := screenB536700Rows11520_11648++screenB536700Rows11648_11776
theorem screenB536700Block11520_11776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11520 screenB536700Boundary11776 screenB536700Rows11520_11776 :=
  screenB536700Block11520_11648.append screenB536700Block11648_11776

def screenB536700Rows11264_11776 : List CellEndpoint := screenB536700Rows11264_11520++screenB536700Rows11520_11776
theorem screenB536700Block11264_11776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary11776 screenB536700Rows11264_11776 :=
  screenB536700Block11264_11520.append screenB536700Block11520_11776

def screenB536700Rows11776_11840 : List CellEndpoint := screenB536700Rows11776_11808++screenB536700Rows11808_11840
theorem screenB536700Block11776_11840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11776 screenB536700Boundary11840 screenB536700Rows11776_11840 :=
  screenB536700Block11776_11808.append screenB536700Block11808_11840

def screenB536700Rows11840_11904 : List CellEndpoint := screenB536700Rows11840_11872++screenB536700Rows11872_11904
theorem screenB536700Block11840_11904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11840 screenB536700Boundary11904 screenB536700Rows11840_11904 :=
  screenB536700Block11840_11872.append screenB536700Block11872_11904

def screenB536700Rows11776_11904 : List CellEndpoint := screenB536700Rows11776_11840++screenB536700Rows11840_11904
theorem screenB536700Block11776_11904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11776 screenB536700Boundary11904 screenB536700Rows11776_11904 :=
  screenB536700Block11776_11840.append screenB536700Block11840_11904

def screenB536700Rows11904_11968 : List CellEndpoint := screenB536700Rows11904_11936++screenB536700Rows11936_11968
theorem screenB536700Block11904_11968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11904 screenB536700Boundary11968 screenB536700Rows11904_11968 :=
  screenB536700Block11904_11936.append screenB536700Block11936_11968

def screenB536700Rows11968_12032 : List CellEndpoint := screenB536700Rows11968_12000++screenB536700Rows12000_12032
theorem screenB536700Block11968_12032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11968 screenB536700Boundary12032 screenB536700Rows11968_12032 :=
  screenB536700Block11968_12000.append screenB536700Block12000_12032

def screenB536700Rows11904_12032 : List CellEndpoint := screenB536700Rows11904_11968++screenB536700Rows11968_12032
theorem screenB536700Block11904_12032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11904 screenB536700Boundary12032 screenB536700Rows11904_12032 :=
  screenB536700Block11904_11968.append screenB536700Block11968_12032

def screenB536700Rows11776_12032 : List CellEndpoint := screenB536700Rows11776_11904++screenB536700Rows11904_12032
theorem screenB536700Block11776_12032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11776 screenB536700Boundary12032 screenB536700Rows11776_12032 :=
  screenB536700Block11776_11904.append screenB536700Block11904_12032

def screenB536700Rows12032_12096 : List CellEndpoint := screenB536700Rows12032_12064++screenB536700Rows12064_12096
theorem screenB536700Block12032_12096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12032 screenB536700Boundary12096 screenB536700Rows12032_12096 :=
  screenB536700Block12032_12064.append screenB536700Block12064_12096

def screenB536700Rows12096_12160 : List CellEndpoint := screenB536700Rows12096_12128++screenB536700Rows12128_12160
theorem screenB536700Block12096_12160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12096 screenB536700Boundary12160 screenB536700Rows12096_12160 :=
  screenB536700Block12096_12128.append screenB536700Block12128_12160

def screenB536700Rows12032_12160 : List CellEndpoint := screenB536700Rows12032_12096++screenB536700Rows12096_12160
theorem screenB536700Block12032_12160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12032 screenB536700Boundary12160 screenB536700Rows12032_12160 :=
  screenB536700Block12032_12096.append screenB536700Block12096_12160

def screenB536700Rows12160_12224 : List CellEndpoint := screenB536700Rows12160_12192++screenB536700Rows12192_12224
theorem screenB536700Block12160_12224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12160 screenB536700Boundary12224 screenB536700Rows12160_12224 :=
  screenB536700Block12160_12192.append screenB536700Block12192_12224

def screenB536700Rows12224_12288 : List CellEndpoint := screenB536700Rows12224_12256++screenB536700Rows12256_12288
theorem screenB536700Block12224_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12224 screenB536700Boundary12288 screenB536700Rows12224_12288 :=
  screenB536700Block12224_12256.append screenB536700Block12256_12288

def screenB536700Rows12160_12288 : List CellEndpoint := screenB536700Rows12160_12224++screenB536700Rows12224_12288
theorem screenB536700Block12160_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12160 screenB536700Boundary12288 screenB536700Rows12160_12288 :=
  screenB536700Block12160_12224.append screenB536700Block12224_12288

def screenB536700Rows12032_12288 : List CellEndpoint := screenB536700Rows12032_12160++screenB536700Rows12160_12288
theorem screenB536700Block12032_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12032 screenB536700Boundary12288 screenB536700Rows12032_12288 :=
  screenB536700Block12032_12160.append screenB536700Block12160_12288

def screenB536700Rows11776_12288 : List CellEndpoint := screenB536700Rows11776_12032++screenB536700Rows12032_12288
theorem screenB536700Block11776_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11776 screenB536700Boundary12288 screenB536700Rows11776_12288 :=
  screenB536700Block11776_12032.append screenB536700Block12032_12288

def screenB536700Rows11264_12288 : List CellEndpoint := screenB536700Rows11264_11776++screenB536700Rows11776_12288
theorem screenB536700Block11264_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11264 screenB536700Boundary12288 screenB536700Rows11264_12288 :=
  screenB536700Block11264_11776.append screenB536700Block11776_12288

end V8.RealModel.ScreenGrid
