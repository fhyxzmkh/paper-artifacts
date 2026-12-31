import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows11264_11296 : List CellEndpoint := [
  ⟨3676793,3950950⟩,
  ⟨3676747,3950908⟩,
  ⟨3676700,3950865⟩,
  ⟨3676654,3950823⟩,
  ⟨3676607,3950780⟩,
  ⟨3676561,3950738⟩,
  ⟨3676515,3950696⟩,
  ⟨3676468,3950653⟩,
  ⟨3676422,3950611⟩,
  ⟨3676375,3950568⟩,
  ⟨3676329,3950526⟩,
  ⟨3676283,3950483⟩,
  ⟨3676236,3950441⟩,
  ⟨3676190,3950398⟩,
  ⟨3676143,3950356⟩,
  ⟨3676097,3950313⟩,
  ⟨3676051,3950271⟩,
  ⟨3676004,3950229⟩,
  ⟨3675958,3950186⟩,
  ⟨3675912,3950144⟩,
  ⟨3675865,3950101⟩,
  ⟨3675819,3950059⟩,
  ⟨3675772,3950016⟩,
  ⟨3675726,3949974⟩,
  ⟨3675680,3949932⟩,
  ⟨3675633,3949889⟩,
  ⟨3675587,3949847⟩,
  ⟨3675541,3949804⟩,
  ⟨3675494,3949762⟩,
  ⟨3675448,3949720⟩,
  ⟨3675402,3949677⟩,
  ⟨3675355,3949635⟩
]

theorem screenA537900Block11264_11296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary11296 screenA537900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11264 screenA537900Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11296_11328 : List CellEndpoint := [
  ⟨3675309,3949592⟩,
  ⟨3675263,3949550⟩,
  ⟨3675216,3949508⟩,
  ⟨3675170,3949465⟩,
  ⟨3675124,3949423⟩,
  ⟨3675077,3949381⟩,
  ⟨3675031,3949338⟩,
  ⟨3674985,3949296⟩,
  ⟨3674938,3949254⟩,
  ⟨3674892,3949211⟩,
  ⟨3674846,3949169⟩,
  ⟨3674800,3949126⟩,
  ⟨3674753,3949084⟩,
  ⟨3674707,3949042⟩,
  ⟨3674661,3948999⟩,
  ⟨3674614,3948957⟩,
  ⟨3674568,3948915⟩,
  ⟨3674522,3948872⟩,
  ⟨3674476,3948830⟩,
  ⟨3674429,3948788⟩,
  ⟨3674383,3948746⟩,
  ⟨3674337,3948703⟩,
  ⟨3674291,3948661⟩,
  ⟨3674244,3948619⟩,
  ⟨3674198,3948576⟩,
  ⟨3674152,3948534⟩,
  ⟨3674106,3948492⟩,
  ⟨3674059,3948449⟩,
  ⟨3674013,3948407⟩,
  ⟨3673967,3948365⟩,
  ⟨3673921,3948323⟩,
  ⟨3673874,3948280⟩
]

theorem screenA537900Block11296_11328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11296 screenA537900Boundary11328 screenA537900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11296 screenA537900Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11328_11360 : List CellEndpoint := [
  ⟨3673828,3948238⟩,
  ⟨3673782,3948196⟩,
  ⟨3673736,3948153⟩,
  ⟨3673690,3948111⟩,
  ⟨3673643,3948069⟩,
  ⟨3673597,3948027⟩,
  ⟨3673551,3947984⟩,
  ⟨3673505,3947942⟩,
  ⟨3673459,3947900⟩,
  ⟨3673412,3947858⟩,
  ⟨3673366,3947815⟩,
  ⟨3673320,3947773⟩,
  ⟨3673274,3947731⟩,
  ⟨3673228,3947689⟩,
  ⟨3673181,3947646⟩,
  ⟨3673135,3947604⟩,
  ⟨3673089,3947562⟩,
  ⟨3673043,3947520⟩,
  ⟨3672997,3947478⟩,
  ⟨3672951,3947435⟩,
  ⟨3672904,3947393⟩,
  ⟨3672858,3947351⟩,
  ⟨3672812,3947309⟩,
  ⟨3672766,3947267⟩,
  ⟨3672720,3947224⟩,
  ⟨3672674,3947182⟩,
  ⟨3672628,3947140⟩,
  ⟨3672581,3947098⟩,
  ⟨3672535,3947056⟩,
  ⟨3672489,3947013⟩,
  ⟨3672443,3946971⟩,
  ⟨3672397,3946929⟩
]

theorem screenA537900Block11328_11360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11328 screenA537900Boundary11360 screenA537900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11328 screenA537900Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11360_11392 : List CellEndpoint := [
  ⟨3672351,3946887⟩,
  ⟨3672305,3946845⟩,
  ⟨3672259,3946803⟩,
  ⟨3672213,3946760⟩,
  ⟨3672166,3946718⟩,
  ⟨3672120,3946676⟩,
  ⟨3672074,3946634⟩,
  ⟨3672028,3946592⟩,
  ⟨3671982,3946550⟩,
  ⟨3671936,3946507⟩,
  ⟨3671890,3946465⟩,
  ⟨3671844,3946423⟩,
  ⟨3671798,3946381⟩,
  ⟨3671752,3946339⟩,
  ⟨3671706,3946297⟩,
  ⟨3671660,3946255⟩,
  ⟨3671614,3946213⟩,
  ⟨3671567,3946170⟩,
  ⟨3671521,3946128⟩,
  ⟨3671475,3946086⟩,
  ⟨3671429,3946044⟩,
  ⟨3671383,3946002⟩,
  ⟨3671337,3945960⟩,
  ⟨3671291,3945918⟩,
  ⟨3671245,3945876⟩,
  ⟨3671199,3945834⟩,
  ⟨3671153,3945792⟩,
  ⟨3671107,3945749⟩,
  ⟨3671061,3945707⟩,
  ⟨3671015,3945665⟩,
  ⟨3670969,3945623⟩,
  ⟨3670923,3945581⟩
]

theorem screenA537900Block11360_11392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11360 screenA537900Boundary11392 screenA537900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11360 screenA537900Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11392_11424 : List CellEndpoint := [
  ⟨3670877,3945539⟩,
  ⟨3670831,3945497⟩,
  ⟨3670785,3945455⟩,
  ⟨3670739,3945413⟩,
  ⟨3670693,3945371⟩,
  ⟨3670647,3945329⟩,
  ⟨3670601,3945287⟩,
  ⟨3670555,3945245⟩,
  ⟨3670509,3945203⟩,
  ⟨3670463,3945161⟩,
  ⟨3670417,3945119⟩,
  ⟨3670371,3945077⟩,
  ⟨3670325,3945035⟩,
  ⟨3670279,3944993⟩,
  ⟨3670233,3944951⟩,
  ⟨3670187,3944909⟩,
  ⟨3670141,3944867⟩,
  ⟨3670095,3944825⟩,
  ⟨3670049,3944783⟩,
  ⟨3670003,3944741⟩,
  ⟨3669957,3944699⟩,
  ⟨3669911,3944657⟩,
  ⟨3669865,3944615⟩,
  ⟨3669819,3944573⟩,
  ⟨3669773,3944531⟩,
  ⟨3669728,3944489⟩,
  ⟨3669682,3944447⟩,
  ⟨3669636,3944405⟩,
  ⟨3669590,3944363⟩,
  ⟨3669544,3944321⟩,
  ⟨3669498,3944279⟩,
  ⟨3669452,3944237⟩
]

theorem screenA537900Block11392_11424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11392 screenA537900Boundary11424 screenA537900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11392 screenA537900Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11424_11456 : List CellEndpoint := [
  ⟨3669406,3944195⟩,
  ⟨3669360,3944153⟩,
  ⟨3669314,3944111⟩,
  ⟨3669268,3944069⟩,
  ⟨3669222,3944027⟩,
  ⟨3669177,3943985⟩,
  ⟨3669131,3943943⟩,
  ⟨3669085,3943901⟩,
  ⟨3669039,3943859⟩,
  ⟨3668993,3943817⟩,
  ⟨3668947,3943775⟩,
  ⟨3668901,3943733⟩,
  ⟨3668855,3943692⟩,
  ⟨3668809,3943650⟩,
  ⟨3668764,3943608⟩,
  ⟨3668718,3943566⟩,
  ⟨3668672,3943524⟩,
  ⟨3668626,3943482⟩,
  ⟨3668580,3943440⟩,
  ⟨3668534,3943398⟩,
  ⟨3668489,3943356⟩,
  ⟨3668443,3943314⟩,
  ⟨3668397,3943272⟩,
  ⟨3668351,3943231⟩,
  ⟨3668305,3943189⟩,
  ⟨3668259,3943147⟩,
  ⟨3668214,3943105⟩,
  ⟨3668168,3943063⟩,
  ⟨3668122,3943021⟩,
  ⟨3668076,3942979⟩,
  ⟨3668030,3942937⟩,
  ⟨3667984,3942896⟩
]

theorem screenA537900Block11424_11456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11424 screenA537900Boundary11456 screenA537900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11424 screenA537900Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11456_11488 : List CellEndpoint := [
  ⟨3667939,3942854⟩,
  ⟨3667893,3942812⟩,
  ⟨3667847,3942770⟩,
  ⟨3667801,3942728⟩,
  ⟨3667755,3942686⟩,
  ⟨3667710,3942645⟩,
  ⟨3667664,3942603⟩,
  ⟨3667618,3942561⟩,
  ⟨3667572,3942519⟩,
  ⟨3667526,3942477⟩,
  ⟨3667481,3942435⟩,
  ⟨3667435,3942394⟩,
  ⟨3667389,3942352⟩,
  ⟨3667343,3942310⟩,
  ⟨3667298,3942268⟩,
  ⟨3667252,3942226⟩,
  ⟨3667206,3942185⟩,
  ⟨3667160,3942143⟩,
  ⟨3667115,3942101⟩,
  ⟨3667069,3942059⟩,
  ⟨3667023,3942017⟩,
  ⟨3666977,3941976⟩,
  ⟨3666932,3941934⟩,
  ⟨3666886,3941892⟩,
  ⟨3666840,3941850⟩,
  ⟨3666794,3941808⟩,
  ⟨3666749,3941767⟩,
  ⟨3666703,3941725⟩,
  ⟨3666657,3941683⟩,
  ⟨3666612,3941641⟩,
  ⟨3666566,3941600⟩,
  ⟨3666520,3941558⟩
]

theorem screenA537900Block11456_11488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11456 screenA537900Boundary11488 screenA537900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11456 screenA537900Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11488_11520 : List CellEndpoint := [
  ⟨3666474,3941516⟩,
  ⟨3666429,3941474⟩,
  ⟨3666383,3941433⟩,
  ⟨3666337,3941391⟩,
  ⟨3666292,3941349⟩,
  ⟨3666246,3941307⟩,
  ⟨3666200,3941266⟩,
  ⟨3666155,3941224⟩,
  ⟨3666109,3941182⟩,
  ⟨3666063,3941140⟩,
  ⟨3666018,3941099⟩,
  ⟨3665972,3941057⟩,
  ⟨3665926,3941015⟩,
  ⟨3665881,3940974⟩,
  ⟨3665835,3940932⟩,
  ⟨3665789,3940890⟩,
  ⟨3665744,3940848⟩,
  ⟨3665698,3940807⟩,
  ⟨3665652,3940765⟩,
  ⟨3665607,3940723⟩,
  ⟨3665561,3940682⟩,
  ⟨3665515,3940640⟩,
  ⟨3665470,3940598⟩,
  ⟨3665424,3940557⟩,
  ⟨3665378,3940515⟩,
  ⟨3665333,3940473⟩,
  ⟨3665287,3940432⟩,
  ⟨3665242,3940390⟩,
  ⟨3665196,3940348⟩,
  ⟨3665150,3940307⟩,
  ⟨3665105,3940265⟩,
  ⟨3665059,3940223⟩
]

theorem screenA537900Block11488_11520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11488 screenA537900Boundary11520 screenA537900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11488 screenA537900Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11520_11552 : List CellEndpoint := [
  ⟨3665014,3940182⟩,
  ⟨3664968,3940140⟩,
  ⟨3664922,3940098⟩,
  ⟨3664877,3940057⟩,
  ⟨3664831,3940015⟩,
  ⟨3664786,3939974⟩,
  ⟨3664740,3939932⟩,
  ⟨3664694,3939890⟩,
  ⟨3664649,3939849⟩,
  ⟨3664603,3939807⟩,
  ⟨3664558,3939765⟩,
  ⟨3664512,3939724⟩,
  ⟨3664466,3939682⟩,
  ⟨3664421,3939641⟩,
  ⟨3664375,3939599⟩,
  ⟨3664330,3939557⟩,
  ⟨3664284,3939516⟩,
  ⟨3664239,3939474⟩,
  ⟨3664193,3939433⟩,
  ⟨3664148,3939391⟩,
  ⟨3664102,3939349⟩,
  ⟨3664056,3939308⟩,
  ⟨3664011,3939266⟩,
  ⟨3663965,3939225⟩,
  ⟨3663920,3939183⟩,
  ⟨3663874,3939142⟩,
  ⟨3663829,3939100⟩,
  ⟨3663783,3939058⟩,
  ⟨3663738,3939017⟩,
  ⟨3663692,3938975⟩,
  ⟨3663647,3938934⟩,
  ⟨3663601,3938892⟩
]

theorem screenA537900Block11520_11552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11520 screenA537900Boundary11552 screenA537900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11520 screenA537900Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11552_11584 : List CellEndpoint := [
  ⟨3663556,3938851⟩,
  ⟨3663510,3938809⟩,
  ⟨3663465,3938768⟩,
  ⟨3663419,3938726⟩,
  ⟨3663374,3938685⟩,
  ⟨3663328,3938643⟩,
  ⟨3663283,3938601⟩,
  ⟨3663237,3938560⟩,
  ⟨3663192,3938518⟩,
  ⟨3663146,3938477⟩,
  ⟨3663101,3938435⟩,
  ⟨3663055,3938394⟩,
  ⟨3663010,3938352⟩,
  ⟨3662964,3938311⟩,
  ⟨3662919,3938269⟩,
  ⟨3662873,3938228⟩,
  ⟨3662828,3938186⟩,
  ⟨3662783,3938145⟩,
  ⟨3662737,3938103⟩,
  ⟨3662692,3938062⟩,
  ⟨3662646,3938020⟩,
  ⟨3662601,3937979⟩,
  ⟨3662555,3937937⟩,
  ⟨3662510,3937896⟩,
  ⟨3662464,3937855⟩,
  ⟨3662419,3937813⟩,
  ⟨3662374,3937772⟩,
  ⟨3662328,3937730⟩,
  ⟨3662283,3937689⟩,
  ⟨3662237,3937647⟩,
  ⟨3662192,3937606⟩,
  ⟨3662147,3937564⟩
]

theorem screenA537900Block11552_11584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11552 screenA537900Boundary11584 screenA537900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11552 screenA537900Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11584_11616 : List CellEndpoint := [
  ⟨3662101,3937523⟩,
  ⟨3662056,3937481⟩,
  ⟨3662010,3937440⟩,
  ⟨3661965,3937399⟩,
  ⟨3661920,3937357⟩,
  ⟨3661874,3937316⟩,
  ⟨3661829,3937274⟩,
  ⟨3661783,3937233⟩,
  ⟨3661738,3937191⟩,
  ⟨3661693,3937150⟩,
  ⟨3661647,3937109⟩,
  ⟨3661602,3937067⟩,
  ⟨3661557,3937026⟩,
  ⟨3661511,3936984⟩,
  ⟨3661466,3936943⟩,
  ⟨3661421,3936902⟩,
  ⟨3661375,3936860⟩,
  ⟨3661330,3936819⟩,
  ⟨3661285,3936777⟩,
  ⟨3661239,3936736⟩,
  ⟨3661194,3936695⟩,
  ⟨3661149,3936653⟩,
  ⟨3661103,3936612⟩,
  ⟨3661058,3936571⟩,
  ⟨3661013,3936529⟩,
  ⟨3660967,3936488⟩,
  ⟨3660922,3936446⟩,
  ⟨3660877,3936405⟩,
  ⟨3660831,3936364⟩,
  ⟨3660786,3936322⟩,
  ⟨3660741,3936281⟩,
  ⟨3660695,3936240⟩
]

theorem screenA537900Block11584_11616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11584 screenA537900Boundary11616 screenA537900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11584 screenA537900Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11616_11648 : List CellEndpoint := [
  ⟨3660650,3936198⟩,
  ⟨3660605,3936157⟩,
  ⟨3660559,3936116⟩,
  ⟨3660514,3936074⟩,
  ⟨3660469,3936033⟩,
  ⟨3660424,3935992⟩,
  ⟨3660378,3935950⟩,
  ⟨3660333,3935909⟩,
  ⟨3660288,3935868⟩,
  ⟨3660242,3935826⟩,
  ⟨3660197,3935785⟩,
  ⟨3660152,3935744⟩,
  ⟨3660107,3935702⟩,
  ⟨3660061,3935661⟩,
  ⟨3660016,3935620⟩,
  ⟨3659971,3935579⟩,
  ⟨3659926,3935537⟩,
  ⟨3659880,3935496⟩,
  ⟨3659835,3935455⟩,
  ⟨3659790,3935413⟩,
  ⟨3659745,3935372⟩,
  ⟨3659699,3935331⟩,
  ⟨3659654,3935290⟩,
  ⟨3659609,3935248⟩,
  ⟨3659564,3935207⟩,
  ⟨3659518,3935166⟩,
  ⟨3659473,3935125⟩,
  ⟨3659428,3935083⟩,
  ⟨3659383,3935042⟩,
  ⟨3659338,3935001⟩,
  ⟨3659292,3934960⟩,
  ⟨3659247,3934918⟩
]

theorem screenA537900Block11616_11648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11616 screenA537900Boundary11648 screenA537900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11616 screenA537900Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11648_11680 : List CellEndpoint := [
  ⟨3659202,3934877⟩,
  ⟨3659157,3934836⟩,
  ⟨3659112,3934795⟩,
  ⟨3659066,3934753⟩,
  ⟨3659021,3934712⟩,
  ⟨3658976,3934671⟩,
  ⟨3658931,3934630⟩,
  ⟨3658886,3934588⟩,
  ⟨3658840,3934547⟩,
  ⟨3658795,3934506⟩,
  ⟨3658750,3934465⟩,
  ⟨3658705,3934424⟩,
  ⟨3658660,3934382⟩,
  ⟨3658614,3934341⟩,
  ⟨3658569,3934300⟩,
  ⟨3658524,3934259⟩,
  ⟨3658479,3934218⟩,
  ⟨3658434,3934176⟩,
  ⟨3658389,3934135⟩,
  ⟨3658343,3934094⟩,
  ⟨3658298,3934053⟩,
  ⟨3658253,3934012⟩,
  ⟨3658208,3933971⟩,
  ⟨3658163,3933929⟩,
  ⟨3658118,3933888⟩,
  ⟨3658073,3933847⟩,
  ⟨3658027,3933806⟩,
  ⟨3657982,3933765⟩,
  ⟨3657937,3933724⟩,
  ⟨3657892,3933682⟩,
  ⟨3657847,3933641⟩,
  ⟨3657802,3933600⟩
]

theorem screenA537900Block11648_11680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11648 screenA537900Boundary11680 screenA537900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11648 screenA537900Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11680_11712 : List CellEndpoint := [
  ⟨3657757,3933559⟩,
  ⟨3657712,3933518⟩,
  ⟨3657667,3933477⟩,
  ⟨3657621,3933436⟩,
  ⟨3657576,3933394⟩,
  ⟨3657531,3933353⟩,
  ⟨3657486,3933312⟩,
  ⟨3657441,3933271⟩,
  ⟨3657396,3933230⟩,
  ⟨3657351,3933189⟩,
  ⟨3657306,3933148⟩,
  ⟨3657261,3933107⟩,
  ⟨3657216,3933066⟩,
  ⟨3657171,3933024⟩,
  ⟨3657126,3932983⟩,
  ⟨3657080,3932942⟩,
  ⟨3657035,3932901⟩,
  ⟨3656990,3932860⟩,
  ⟨3656945,3932819⟩,
  ⟨3656900,3932778⟩,
  ⟨3656855,3932737⟩,
  ⟨3656810,3932696⟩,
  ⟨3656765,3932655⟩,
  ⟨3656720,3932614⟩,
  ⟨3656675,3932573⟩,
  ⟨3656630,3932532⟩,
  ⟨3656585,3932490⟩,
  ⟨3656540,3932449⟩,
  ⟨3656495,3932408⟩,
  ⟨3656450,3932367⟩,
  ⟨3656405,3932326⟩,
  ⟨3656360,3932285⟩
]

theorem screenA537900Block11680_11712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11680 screenA537900Boundary11712 screenA537900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11680 screenA537900Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11712_11744 : List CellEndpoint := [
  ⟨3656315,3932244⟩,
  ⟨3656270,3932203⟩,
  ⟨3656225,3932162⟩,
  ⟨3656180,3932121⟩,
  ⟨3656135,3932080⟩,
  ⟨3656090,3932039⟩,
  ⟨3656045,3931998⟩,
  ⟨3656000,3931957⟩,
  ⟨3655955,3931916⟩,
  ⟨3655910,3931875⟩,
  ⟨3655865,3931834⟩,
  ⟨3655820,3931793⟩,
  ⟨3655775,3931752⟩,
  ⟨3655730,3931711⟩,
  ⟨3655685,3931670⟩,
  ⟨3655640,3931629⟩,
  ⟨3655595,3931588⟩,
  ⟨3655550,3931547⟩,
  ⟨3655505,3931506⟩,
  ⟨3655460,3931465⟩,
  ⟨3655415,3931424⟩,
  ⟨3655370,3931383⟩,
  ⟨3655326,3931342⟩,
  ⟨3655281,3931301⟩,
  ⟨3655236,3931260⟩,
  ⟨3655191,3931219⟩,
  ⟨3655146,3931178⟩,
  ⟨3655101,3931137⟩,
  ⟨3655056,3931096⟩,
  ⟨3655011,3931055⟩,
  ⟨3654966,3931014⟩,
  ⟨3654921,3930973⟩
]

theorem screenA537900Block11712_11744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11712 screenA537900Boundary11744 screenA537900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11712 screenA537900Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11744_11776 : List CellEndpoint := [
  ⟨3654876,3930933⟩,
  ⟨3654831,3930892⟩,
  ⟨3654786,3930851⟩,
  ⟨3654742,3930810⟩,
  ⟨3654697,3930769⟩,
  ⟨3654652,3930728⟩,
  ⟨3654607,3930687⟩,
  ⟨3654562,3930646⟩,
  ⟨3654517,3930605⟩,
  ⟨3654472,3930564⟩,
  ⟨3654427,3930523⟩,
  ⟨3654383,3930482⟩,
  ⟨3654338,3930441⟩,
  ⟨3654293,3930401⟩,
  ⟨3654248,3930360⟩,
  ⟨3654203,3930319⟩,
  ⟨3654158,3930278⟩,
  ⟨3654113,3930237⟩,
  ⟨3654068,3930196⟩,
  ⟨3654024,3930155⟩,
  ⟨3653979,3930114⟩,
  ⟨3653934,3930073⟩,
  ⟨3653889,3930033⟩,
  ⟨3653844,3929992⟩,
  ⟨3653799,3929951⟩,
  ⟨3653755,3929910⟩,
  ⟨3653710,3929869⟩,
  ⟨3653665,3929828⟩,
  ⟨3653620,3929787⟩,
  ⟨3653575,3929747⟩,
  ⟨3653531,3929706⟩,
  ⟨3653486,3929665⟩
]

theorem screenA537900Block11744_11776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11744 screenA537900Boundary11776 screenA537900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11744 screenA537900Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11264_11328 : List CellEndpoint := screenA537900Rows11264_11296++screenA537900Rows11296_11328
theorem screenA537900Block11264_11328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary11328 screenA537900Rows11264_11328 :=
  screenA537900Block11264_11296.append screenA537900Block11296_11328

def screenA537900Rows11328_11392 : List CellEndpoint := screenA537900Rows11328_11360++screenA537900Rows11360_11392
theorem screenA537900Block11328_11392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11328 screenA537900Boundary11392 screenA537900Rows11328_11392 :=
  screenA537900Block11328_11360.append screenA537900Block11360_11392

def screenA537900Rows11264_11392 : List CellEndpoint := screenA537900Rows11264_11328++screenA537900Rows11328_11392
theorem screenA537900Block11264_11392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary11392 screenA537900Rows11264_11392 :=
  screenA537900Block11264_11328.append screenA537900Block11328_11392

def screenA537900Rows11392_11456 : List CellEndpoint := screenA537900Rows11392_11424++screenA537900Rows11424_11456
theorem screenA537900Block11392_11456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11392 screenA537900Boundary11456 screenA537900Rows11392_11456 :=
  screenA537900Block11392_11424.append screenA537900Block11424_11456

def screenA537900Rows11456_11520 : List CellEndpoint := screenA537900Rows11456_11488++screenA537900Rows11488_11520
theorem screenA537900Block11456_11520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11456 screenA537900Boundary11520 screenA537900Rows11456_11520 :=
  screenA537900Block11456_11488.append screenA537900Block11488_11520

def screenA537900Rows11392_11520 : List CellEndpoint := screenA537900Rows11392_11456++screenA537900Rows11456_11520
theorem screenA537900Block11392_11520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11392 screenA537900Boundary11520 screenA537900Rows11392_11520 :=
  screenA537900Block11392_11456.append screenA537900Block11456_11520

def screenA537900Rows11264_11520 : List CellEndpoint := screenA537900Rows11264_11392++screenA537900Rows11392_11520
theorem screenA537900Block11264_11520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary11520 screenA537900Rows11264_11520 :=
  screenA537900Block11264_11392.append screenA537900Block11392_11520

def screenA537900Rows11520_11584 : List CellEndpoint := screenA537900Rows11520_11552++screenA537900Rows11552_11584
theorem screenA537900Block11520_11584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11520 screenA537900Boundary11584 screenA537900Rows11520_11584 :=
  screenA537900Block11520_11552.append screenA537900Block11552_11584

def screenA537900Rows11584_11648 : List CellEndpoint := screenA537900Rows11584_11616++screenA537900Rows11616_11648
theorem screenA537900Block11584_11648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11584 screenA537900Boundary11648 screenA537900Rows11584_11648 :=
  screenA537900Block11584_11616.append screenA537900Block11616_11648

def screenA537900Rows11520_11648 : List CellEndpoint := screenA537900Rows11520_11584++screenA537900Rows11584_11648
theorem screenA537900Block11520_11648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11520 screenA537900Boundary11648 screenA537900Rows11520_11648 :=
  screenA537900Block11520_11584.append screenA537900Block11584_11648

def screenA537900Rows11648_11712 : List CellEndpoint := screenA537900Rows11648_11680++screenA537900Rows11680_11712
theorem screenA537900Block11648_11712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11648 screenA537900Boundary11712 screenA537900Rows11648_11712 :=
  screenA537900Block11648_11680.append screenA537900Block11680_11712

def screenA537900Rows11712_11776 : List CellEndpoint := screenA537900Rows11712_11744++screenA537900Rows11744_11776
theorem screenA537900Block11712_11776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11712 screenA537900Boundary11776 screenA537900Rows11712_11776 :=
  screenA537900Block11712_11744.append screenA537900Block11744_11776

def screenA537900Rows11648_11776 : List CellEndpoint := screenA537900Rows11648_11712++screenA537900Rows11712_11776
theorem screenA537900Block11648_11776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11648 screenA537900Boundary11776 screenA537900Rows11648_11776 :=
  screenA537900Block11648_11712.append screenA537900Block11712_11776

def screenA537900Rows11520_11776 : List CellEndpoint := screenA537900Rows11520_11648++screenA537900Rows11648_11776
theorem screenA537900Block11520_11776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11520 screenA537900Boundary11776 screenA537900Rows11520_11776 :=
  screenA537900Block11520_11648.append screenA537900Block11648_11776

def screenA537900Rows11264_11776 : List CellEndpoint := screenA537900Rows11264_11520++screenA537900Rows11520_11776
theorem screenA537900Block11264_11776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary11776 screenA537900Rows11264_11776 :=
  screenA537900Block11264_11520.append screenA537900Block11520_11776

end V8.RealModel.ScreenGrid
