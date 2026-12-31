import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows09216_09248 : List CellEndpoint := [
  ⟨3410959,3701559⟩,
  ⟨3410899,3701504⟩,
  ⟨3410839,3701449⟩,
  ⟨3410779,3701394⟩,
  ⟨3410719,3701339⟩,
  ⟨3410659,3701284⟩,
  ⟨3410599,3701229⟩,
  ⟨3410539,3701174⟩,
  ⟨3410479,3701119⟩,
  ⟨3410419,3701064⟩,
  ⟨3410359,3701009⟩,
  ⟨3410299,3700954⟩,
  ⟨3410239,3700899⟩,
  ⟨3410179,3700844⟩,
  ⟨3410119,3700789⟩,
  ⟨3410059,3700734⟩,
  ⟨3409999,3700679⟩,
  ⟨3409939,3700624⟩,
  ⟨3409879,3700569⟩,
  ⟨3409819,3700514⟩,
  ⟨3409759,3700459⟩,
  ⟨3409699,3700404⟩,
  ⟨3409639,3700349⟩,
  ⟨3409579,3700294⟩,
  ⟨3409519,3700239⟩,
  ⟨3409459,3700184⟩,
  ⟨3409399,3700129⟩,
  ⟨3409339,3700074⟩,
  ⟨3409279,3700019⟩,
  ⟨3409219,3699964⟩,
  ⟨3409159,3699910⟩,
  ⟨3409099,3699855⟩
]

theorem screenA142000Block09216_09248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary09248 screenA142000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9216 screenA142000Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09248_09280 : List CellEndpoint := [
  ⟨3409039,3699800⟩,
  ⟨3408979,3699745⟩,
  ⟨3408920,3699690⟩,
  ⟨3408860,3699635⟩,
  ⟨3408800,3699580⟩,
  ⟨3408740,3699525⟩,
  ⟨3408680,3699471⟩,
  ⟨3408620,3699416⟩,
  ⟨3408560,3699361⟩,
  ⟨3408500,3699306⟩,
  ⟨3408440,3699251⟩,
  ⟨3408381,3699196⟩,
  ⟨3408321,3699142⟩,
  ⟨3408261,3699087⟩,
  ⟨3408201,3699032⟩,
  ⟨3408141,3698977⟩,
  ⟨3408081,3698922⟩,
  ⟨3408022,3698867⟩,
  ⟨3407962,3698813⟩,
  ⟨3407902,3698758⟩,
  ⟨3407842,3698703⟩,
  ⟨3407782,3698648⟩,
  ⟨3407722,3698594⟩,
  ⟨3407663,3698539⟩,
  ⟨3407603,3698484⟩,
  ⟨3407543,3698429⟩,
  ⟨3407483,3698375⟩,
  ⟨3407424,3698320⟩,
  ⟨3407364,3698265⟩,
  ⟨3407304,3698210⟩,
  ⟨3407244,3698156⟩,
  ⟨3407185,3698101⟩
]

theorem screenA142000Block09248_09280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09248 screenA142000Boundary09280 screenA142000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9248 screenA142000Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09280_09312 : List CellEndpoint := [
  ⟨3407125,3698046⟩,
  ⟨3407065,3697991⟩,
  ⟨3407005,3697937⟩,
  ⟨3406946,3697882⟩,
  ⟨3406886,3697827⟩,
  ⟨3406826,3697773⟩,
  ⟨3406766,3697718⟩,
  ⟨3406707,3697663⟩,
  ⟨3406647,3697609⟩,
  ⟨3406587,3697554⟩,
  ⟨3406528,3697499⟩,
  ⟨3406468,3697445⟩,
  ⟨3406408,3697390⟩,
  ⟨3406349,3697335⟩,
  ⟨3406289,3697281⟩,
  ⟨3406229,3697226⟩,
  ⟨3406170,3697171⟩,
  ⟨3406110,3697117⟩,
  ⟨3406050,3697062⟩,
  ⟨3405991,3697007⟩,
  ⟨3405931,3696953⟩,
  ⟨3405871,3696898⟩,
  ⟨3405812,3696844⟩,
  ⟨3405752,3696789⟩,
  ⟨3405692,3696734⟩,
  ⟨3405633,3696680⟩,
  ⟨3405573,3696625⟩,
  ⟨3405514,3696571⟩,
  ⟨3405454,3696516⟩,
  ⟨3405394,3696461⟩,
  ⟨3405335,3696407⟩,
  ⟨3405275,3696352⟩
]

theorem screenA142000Block09280_09312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09280 screenA142000Boundary09312 screenA142000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9280 screenA142000Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09312_09344 : List CellEndpoint := [
  ⟨3405216,3696298⟩,
  ⟨3405156,3696243⟩,
  ⟨3405097,3696189⟩,
  ⟨3405037,3696134⟩,
  ⟨3404977,3696080⟩,
  ⟨3404918,3696025⟩,
  ⟨3404858,3695970⟩,
  ⟨3404799,3695916⟩,
  ⟨3404739,3695861⟩,
  ⟨3404680,3695807⟩,
  ⟨3404620,3695752⟩,
  ⟨3404561,3695698⟩,
  ⟨3404501,3695643⟩,
  ⟨3404442,3695589⟩,
  ⟨3404382,3695534⟩,
  ⟨3404322,3695480⟩,
  ⟨3404263,3695426⟩,
  ⟨3404203,3695371⟩,
  ⟨3404144,3695317⟩,
  ⟨3404084,3695262⟩,
  ⟨3404025,3695208⟩,
  ⟨3403965,3695153⟩,
  ⟨3403906,3695099⟩,
  ⟨3403847,3695044⟩,
  ⟨3403787,3694990⟩,
  ⟨3403728,3694935⟩,
  ⟨3403668,3694881⟩,
  ⟨3403609,3694827⟩,
  ⟨3403549,3694772⟩,
  ⟨3403490,3694718⟩,
  ⟨3403430,3694663⟩,
  ⟨3403371,3694609⟩
]

theorem screenA142000Block09312_09344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09312 screenA142000Boundary09344 screenA142000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9312 screenA142000Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09344_09376 : List CellEndpoint := [
  ⟨3403312,3694555⟩,
  ⟨3403252,3694500⟩,
  ⟨3403193,3694446⟩,
  ⟨3403133,3694391⟩,
  ⟨3403074,3694337⟩,
  ⟨3403014,3694283⟩,
  ⟨3402955,3694228⟩,
  ⟨3402896,3694174⟩,
  ⟨3402836,3694120⟩,
  ⟨3402777,3694065⟩,
  ⟨3402718,3694011⟩,
  ⟨3402658,3693957⟩,
  ⟨3402599,3693902⟩,
  ⟨3402539,3693848⟩,
  ⟨3402480,3693794⟩,
  ⟨3402421,3693739⟩,
  ⟨3402361,3693685⟩,
  ⟨3402302,3693631⟩,
  ⟨3402243,3693576⟩,
  ⟨3402183,3693522⟩,
  ⟨3402124,3693468⟩,
  ⟨3402065,3693414⟩,
  ⟨3402005,3693359⟩,
  ⟨3401946,3693305⟩,
  ⟨3401887,3693251⟩,
  ⟨3401828,3693196⟩,
  ⟨3401768,3693142⟩,
  ⟨3401709,3693088⟩,
  ⟨3401650,3693034⟩,
  ⟨3401590,3692979⟩,
  ⟨3401531,3692925⟩,
  ⟨3401472,3692871⟩
]

theorem screenA142000Block09344_09376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09344 screenA142000Boundary09376 screenA142000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9344 screenA142000Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09376_09408 : List CellEndpoint := [
  ⟨3401413,3692817⟩,
  ⟨3401353,3692763⟩,
  ⟨3401294,3692708⟩,
  ⟨3401235,3692654⟩,
  ⟨3401176,3692600⟩,
  ⟨3401116,3692546⟩,
  ⟨3401057,3692491⟩,
  ⟨3400998,3692437⟩,
  ⟨3400939,3692383⟩,
  ⟨3400879,3692329⟩,
  ⟨3400820,3692275⟩,
  ⟨3400761,3692221⟩,
  ⟨3400702,3692166⟩,
  ⟨3400643,3692112⟩,
  ⟨3400584,3692058⟩,
  ⟨3400524,3692004⟩,
  ⟨3400465,3691950⟩,
  ⟨3400406,3691896⟩,
  ⟨3400347,3691841⟩,
  ⟨3400288,3691787⟩,
  ⟨3400229,3691733⟩,
  ⟨3400169,3691679⟩,
  ⟨3400110,3691625⟩,
  ⟨3400051,3691571⟩,
  ⟨3399992,3691517⟩,
  ⟨3399933,3691463⟩,
  ⟨3399874,3691409⟩,
  ⟨3399815,3691354⟩,
  ⟨3399755,3691300⟩,
  ⟨3399696,3691246⟩,
  ⟨3399637,3691192⟩,
  ⟨3399578,3691138⟩
]

theorem screenA142000Block09376_09408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09376 screenA142000Boundary09408 screenA142000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9376 screenA142000Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09408_09440 : List CellEndpoint := [
  ⟨3399519,3691084⟩,
  ⟨3399460,3691030⟩,
  ⟨3399401,3690976⟩,
  ⟨3399342,3690922⟩,
  ⟨3399283,3690868⟩,
  ⟨3399224,3690814⟩,
  ⟨3399165,3690760⟩,
  ⟨3399106,3690706⟩,
  ⟨3399047,3690652⟩,
  ⟨3398987,3690598⟩,
  ⟨3398928,3690544⟩,
  ⟨3398869,3690490⟩,
  ⟨3398810,3690436⟩,
  ⟨3398751,3690382⟩,
  ⟨3398692,3690328⟩,
  ⟨3398633,3690274⟩,
  ⟨3398574,3690220⟩,
  ⟨3398515,3690166⟩,
  ⟨3398456,3690112⟩,
  ⟨3398397,3690058⟩,
  ⟨3398338,3690004⟩,
  ⟨3398279,3689950⟩,
  ⟨3398220,3689896⟩,
  ⟨3398161,3689842⟩,
  ⟨3398102,3689788⟩,
  ⟨3398043,3689734⟩,
  ⟨3397984,3689680⟩,
  ⟨3397925,3689626⟩,
  ⟨3397866,3689572⟩,
  ⟨3397807,3689518⟩,
  ⟨3397748,3689464⟩,
  ⟨3397689,3689410⟩
]

theorem screenA142000Block09408_09440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09408 screenA142000Boundary09440 screenA142000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9408 screenA142000Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09440_09472 : List CellEndpoint := [
  ⟨3397631,3689357⟩,
  ⟨3397572,3689303⟩,
  ⟨3397513,3689249⟩,
  ⟨3397454,3689195⟩,
  ⟨3397395,3689141⟩,
  ⟨3397336,3689087⟩,
  ⟨3397277,3689033⟩,
  ⟨3397218,3688979⟩,
  ⟨3397159,3688925⟩,
  ⟨3397100,3688872⟩,
  ⟨3397041,3688818⟩,
  ⟨3396983,3688764⟩,
  ⟨3396924,3688710⟩,
  ⟨3396865,3688656⟩,
  ⟨3396806,3688602⟩,
  ⟨3396747,3688549⟩,
  ⟨3396688,3688495⟩,
  ⟨3396629,3688441⟩,
  ⟨3396570,3688387⟩,
  ⟨3396512,3688333⟩,
  ⟨3396453,3688279⟩,
  ⟨3396394,3688226⟩,
  ⟨3396335,3688172⟩,
  ⟨3396276,3688118⟩,
  ⟨3396217,3688064⟩,
  ⟨3396159,3688011⟩,
  ⟨3396100,3687957⟩,
  ⟨3396041,3687903⟩,
  ⟨3395982,3687849⟩,
  ⟨3395923,3687795⟩,
  ⟨3395865,3687742⟩,
  ⟨3395806,3687688⟩
]

theorem screenA142000Block09440_09472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09440 screenA142000Boundary09472 screenA142000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9440 screenA142000Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09472_09504 : List CellEndpoint := [
  ⟨3395747,3687634⟩,
  ⟨3395688,3687580⟩,
  ⟨3395629,3687527⟩,
  ⟨3395571,3687473⟩,
  ⟨3395512,3687419⟩,
  ⟨3395453,3687366⟩,
  ⟨3395394,3687312⟩,
  ⟨3395336,3687258⟩,
  ⟨3395277,3687204⟩,
  ⟨3395218,3687151⟩,
  ⟨3395159,3687097⟩,
  ⟨3395101,3687043⟩,
  ⟨3395042,3686990⟩,
  ⟨3394983,3686936⟩,
  ⟨3394925,3686882⟩,
  ⟨3394866,3686829⟩,
  ⟨3394807,3686775⟩,
  ⟨3394749,3686721⟩,
  ⟨3394690,3686668⟩,
  ⟨3394631,3686614⟩,
  ⟨3394572,3686560⟩,
  ⟨3394514,3686507⟩,
  ⟨3394455,3686453⟩,
  ⟨3394396,3686399⟩,
  ⟨3394338,3686346⟩,
  ⟨3394279,3686292⟩,
  ⟨3394220,3686239⟩,
  ⟨3394162,3686185⟩,
  ⟨3394103,3686131⟩,
  ⟨3394045,3686078⟩,
  ⟨3393986,3686024⟩,
  ⟨3393927,3685970⟩
]

theorem screenA142000Block09472_09504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09472 screenA142000Boundary09504 screenA142000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9472 screenA142000Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09504_09536 : List CellEndpoint := [
  ⟨3393869,3685917⟩,
  ⟨3393810,3685863⟩,
  ⟨3393751,3685810⟩,
  ⟨3393693,3685756⟩,
  ⟨3393634,3685703⟩,
  ⟨3393576,3685649⟩,
  ⟨3393517,3685595⟩,
  ⟨3393458,3685542⟩,
  ⟨3393400,3685488⟩,
  ⟨3393341,3685435⟩,
  ⟨3393283,3685381⟩,
  ⟨3393224,3685328⟩,
  ⟨3393166,3685274⟩,
  ⟨3393107,3685221⟩,
  ⟨3393048,3685167⟩,
  ⟨3392990,3685114⟩,
  ⟨3392931,3685060⟩,
  ⟨3392873,3685007⟩,
  ⟨3392814,3684953⟩,
  ⟨3392756,3684900⟩,
  ⟨3392697,3684846⟩,
  ⟨3392639,3684793⟩,
  ⟨3392580,3684739⟩,
  ⟨3392522,3684686⟩,
  ⟨3392463,3684632⟩,
  ⟨3392405,3684579⟩,
  ⟨3392346,3684525⟩,
  ⟨3392288,3684472⟩,
  ⟨3392229,3684418⟩,
  ⟨3392171,3684365⟩,
  ⟨3392112,3684312⟩,
  ⟨3392054,3684258⟩
]

theorem screenA142000Block09504_09536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09504 screenA142000Boundary09536 screenA142000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9504 screenA142000Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09536_09568 : List CellEndpoint := [
  ⟨3391995,3684205⟩,
  ⟨3391937,3684151⟩,
  ⟨3391878,3684098⟩,
  ⟨3391820,3684044⟩,
  ⟨3391762,3683991⟩,
  ⟨3391703,3683938⟩,
  ⟨3391645,3683884⟩,
  ⟨3391586,3683831⟩,
  ⟨3391528,3683777⟩,
  ⟨3391469,3683724⟩,
  ⟨3391411,3683671⟩,
  ⟨3391353,3683617⟩,
  ⟨3391294,3683564⟩,
  ⟨3391236,3683511⟩,
  ⟨3391177,3683457⟩,
  ⟨3391119,3683404⟩,
  ⟨3391061,3683350⟩,
  ⟨3391002,3683297⟩,
  ⟨3390944,3683244⟩,
  ⟨3390885,3683190⟩,
  ⟨3390827,3683137⟩,
  ⟨3390769,3683084⟩,
  ⟨3390710,3683030⟩,
  ⟨3390652,3682977⟩,
  ⟨3390594,3682924⟩,
  ⟨3390535,3682871⟩,
  ⟨3390477,3682817⟩,
  ⟨3390419,3682764⟩,
  ⟨3390360,3682711⟩,
  ⟨3390302,3682657⟩,
  ⟨3390244,3682604⟩,
  ⟨3390185,3682551⟩
]

theorem screenA142000Block09536_09568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09536 screenA142000Boundary09568 screenA142000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9536 screenA142000Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09568_09600 : List CellEndpoint := [
  ⟨3390127,3682497⟩,
  ⟨3390069,3682444⟩,
  ⟨3390010,3682391⟩,
  ⟨3389952,3682338⟩,
  ⟨3389894,3682284⟩,
  ⟨3389836,3682231⟩,
  ⟨3389777,3682178⟩,
  ⟨3389719,3682125⟩,
  ⟨3389661,3682071⟩,
  ⟨3389602,3682018⟩,
  ⟨3389544,3681965⟩,
  ⟨3389486,3681912⟩,
  ⟨3389428,3681859⟩,
  ⟨3389369,3681805⟩,
  ⟨3389311,3681752⟩,
  ⟨3389253,3681699⟩,
  ⟨3389195,3681646⟩,
  ⟨3389137,3681593⟩,
  ⟨3389078,3681539⟩,
  ⟨3389020,3681486⟩,
  ⟨3388962,3681433⟩,
  ⟨3388904,3681380⟩,
  ⟨3388846,3681327⟩,
  ⟨3388787,3681274⟩,
  ⟨3388729,3681220⟩,
  ⟨3388671,3681167⟩,
  ⟨3388613,3681114⟩,
  ⟨3388555,3681061⟩,
  ⟨3388496,3681008⟩,
  ⟨3388438,3680955⟩,
  ⟨3388380,3680902⟩,
  ⟨3388322,3680848⟩
]

theorem screenA142000Block09568_09600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09568 screenA142000Boundary09600 screenA142000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9568 screenA142000Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09600_09632 : List CellEndpoint := [
  ⟨3388264,3680795⟩,
  ⟨3388206,3680742⟩,
  ⟨3388147,3680689⟩,
  ⟨3388089,3680636⟩,
  ⟨3388031,3680583⟩,
  ⟨3387973,3680530⟩,
  ⟨3387915,3680477⟩,
  ⟨3387857,3680424⟩,
  ⟨3387799,3680371⟩,
  ⟨3387741,3680317⟩,
  ⟨3387682,3680264⟩,
  ⟨3387624,3680211⟩,
  ⟨3387566,3680158⟩,
  ⟨3387508,3680105⟩,
  ⟨3387450,3680052⟩,
  ⟨3387392,3679999⟩,
  ⟨3387334,3679946⟩,
  ⟨3387276,3679893⟩,
  ⟨3387218,3679840⟩,
  ⟨3387160,3679787⟩,
  ⟨3387102,3679734⟩,
  ⟨3387043,3679681⟩,
  ⟨3386985,3679628⟩,
  ⟨3386927,3679575⟩,
  ⟨3386869,3679522⟩,
  ⟨3386811,3679469⟩,
  ⟨3386753,3679416⟩,
  ⟨3386695,3679363⟩,
  ⟨3386637,3679310⟩,
  ⟨3386579,3679257⟩,
  ⟨3386521,3679204⟩,
  ⟨3386463,3679151⟩
]

theorem screenA142000Block09600_09632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09600 screenA142000Boundary09632 screenA142000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9600 screenA142000Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09632_09664 : List CellEndpoint := [
  ⟨3386405,3679098⟩,
  ⟨3386347,3679045⟩,
  ⟨3386289,3678992⟩,
  ⟨3386231,3678939⟩,
  ⟨3386173,3678886⟩,
  ⟨3386115,3678833⟩,
  ⟨3386057,3678780⟩,
  ⟨3385999,3678727⟩,
  ⟨3385941,3678675⟩,
  ⟨3385883,3678622⟩,
  ⟨3385825,3678569⟩,
  ⟨3385767,3678516⟩,
  ⟨3385710,3678463⟩,
  ⟨3385652,3678410⟩,
  ⟨3385594,3678357⟩,
  ⟨3385536,3678304⟩,
  ⟨3385478,3678251⟩,
  ⟨3385420,3678198⟩,
  ⟨3385362,3678146⟩,
  ⟨3385304,3678093⟩,
  ⟨3385246,3678040⟩,
  ⟨3385188,3677987⟩,
  ⟨3385130,3677934⟩,
  ⟨3385072,3677881⟩,
  ⟨3385014,3677828⟩,
  ⟨3384957,3677776⟩,
  ⟨3384899,3677723⟩,
  ⟨3384841,3677670⟩,
  ⟨3384783,3677617⟩,
  ⟨3384725,3677564⟩,
  ⟨3384667,3677511⟩,
  ⟨3384609,3677459⟩
]

theorem screenA142000Block09632_09664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09632 screenA142000Boundary09664 screenA142000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9632 screenA142000Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09664_09696 : List CellEndpoint := [
  ⟨3384552,3677406⟩,
  ⟨3384494,3677353⟩,
  ⟨3384436,3677300⟩,
  ⟨3384378,3677247⟩,
  ⟨3384320,3677195⟩,
  ⟨3384262,3677142⟩,
  ⟨3384205,3677089⟩,
  ⟨3384147,3677036⟩,
  ⟨3384089,3676983⟩,
  ⟨3384031,3676931⟩,
  ⟨3383973,3676878⟩,
  ⟨3383916,3676825⟩,
  ⟨3383858,3676772⟩,
  ⟨3383800,3676720⟩,
  ⟨3383742,3676667⟩,
  ⟨3383684,3676614⟩,
  ⟨3383627,3676562⟩,
  ⟨3383569,3676509⟩,
  ⟨3383511,3676456⟩,
  ⟨3383453,3676403⟩,
  ⟨3383396,3676351⟩,
  ⟨3383338,3676298⟩,
  ⟨3383280,3676245⟩,
  ⟨3383222,3676193⟩,
  ⟨3383165,3676140⟩,
  ⟨3383107,3676087⟩,
  ⟨3383049,3676034⟩,
  ⟨3382991,3675982⟩,
  ⟨3382934,3675929⟩,
  ⟨3382876,3675876⟩,
  ⟨3382818,3675824⟩,
  ⟨3382761,3675771⟩
]

theorem screenA142000Block09664_09696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09664 screenA142000Boundary09696 screenA142000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9664 screenA142000Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09696_09728 : List CellEndpoint := [
  ⟨3382703,3675718⟩,
  ⟨3382645,3675666⟩,
  ⟨3382588,3675613⟩,
  ⟨3382530,3675560⟩,
  ⟨3382472,3675508⟩,
  ⟨3382415,3675455⟩,
  ⟨3382357,3675403⟩,
  ⟨3382299,3675350⟩,
  ⟨3382242,3675297⟩,
  ⟨3382184,3675245⟩,
  ⟨3382126,3675192⟩,
  ⟨3382069,3675140⟩,
  ⟨3382011,3675087⟩,
  ⟨3381953,3675034⟩,
  ⟨3381896,3674982⟩,
  ⟨3381838,3674929⟩,
  ⟨3381781,3674877⟩,
  ⟨3381723,3674824⟩,
  ⟨3381665,3674771⟩,
  ⟨3381608,3674719⟩,
  ⟨3381550,3674666⟩,
  ⟨3381492,3674614⟩,
  ⟨3381435,3674561⟩,
  ⟨3381377,3674509⟩,
  ⟨3381320,3674456⟩,
  ⟨3381262,3674404⟩,
  ⟨3381204,3674351⟩,
  ⟨3381147,3674298⟩,
  ⟨3381089,3674246⟩,
  ⟨3381032,3674193⟩,
  ⟨3380974,3674141⟩,
  ⟨3380917,3674088⟩
]

theorem screenA142000Block09696_09728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09696 screenA142000Boundary09728 screenA142000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 9696 screenA142000Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows09216_09280 : List CellEndpoint := screenA142000Rows09216_09248++screenA142000Rows09248_09280
theorem screenA142000Block09216_09280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary09280 screenA142000Rows09216_09280 :=
  screenA142000Block09216_09248.append screenA142000Block09248_09280

def screenA142000Rows09280_09344 : List CellEndpoint := screenA142000Rows09280_09312++screenA142000Rows09312_09344
theorem screenA142000Block09280_09344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09280 screenA142000Boundary09344 screenA142000Rows09280_09344 :=
  screenA142000Block09280_09312.append screenA142000Block09312_09344

def screenA142000Rows09216_09344 : List CellEndpoint := screenA142000Rows09216_09280++screenA142000Rows09280_09344
theorem screenA142000Block09216_09344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary09344 screenA142000Rows09216_09344 :=
  screenA142000Block09216_09280.append screenA142000Block09280_09344

def screenA142000Rows09344_09408 : List CellEndpoint := screenA142000Rows09344_09376++screenA142000Rows09376_09408
theorem screenA142000Block09344_09408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09344 screenA142000Boundary09408 screenA142000Rows09344_09408 :=
  screenA142000Block09344_09376.append screenA142000Block09376_09408

def screenA142000Rows09408_09472 : List CellEndpoint := screenA142000Rows09408_09440++screenA142000Rows09440_09472
theorem screenA142000Block09408_09472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09408 screenA142000Boundary09472 screenA142000Rows09408_09472 :=
  screenA142000Block09408_09440.append screenA142000Block09440_09472

def screenA142000Rows09344_09472 : List CellEndpoint := screenA142000Rows09344_09408++screenA142000Rows09408_09472
theorem screenA142000Block09344_09472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09344 screenA142000Boundary09472 screenA142000Rows09344_09472 :=
  screenA142000Block09344_09408.append screenA142000Block09408_09472

def screenA142000Rows09216_09472 : List CellEndpoint := screenA142000Rows09216_09344++screenA142000Rows09344_09472
theorem screenA142000Block09216_09472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary09472 screenA142000Rows09216_09472 :=
  screenA142000Block09216_09344.append screenA142000Block09344_09472

def screenA142000Rows09472_09536 : List CellEndpoint := screenA142000Rows09472_09504++screenA142000Rows09504_09536
theorem screenA142000Block09472_09536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09472 screenA142000Boundary09536 screenA142000Rows09472_09536 :=
  screenA142000Block09472_09504.append screenA142000Block09504_09536

def screenA142000Rows09536_09600 : List CellEndpoint := screenA142000Rows09536_09568++screenA142000Rows09568_09600
theorem screenA142000Block09536_09600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09536 screenA142000Boundary09600 screenA142000Rows09536_09600 :=
  screenA142000Block09536_09568.append screenA142000Block09568_09600

def screenA142000Rows09472_09600 : List CellEndpoint := screenA142000Rows09472_09536++screenA142000Rows09536_09600
theorem screenA142000Block09472_09600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09472 screenA142000Boundary09600 screenA142000Rows09472_09600 :=
  screenA142000Block09472_09536.append screenA142000Block09536_09600

def screenA142000Rows09600_09664 : List CellEndpoint := screenA142000Rows09600_09632++screenA142000Rows09632_09664
theorem screenA142000Block09600_09664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09600 screenA142000Boundary09664 screenA142000Rows09600_09664 :=
  screenA142000Block09600_09632.append screenA142000Block09632_09664

def screenA142000Rows09664_09728 : List CellEndpoint := screenA142000Rows09664_09696++screenA142000Rows09696_09728
theorem screenA142000Block09664_09728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09664 screenA142000Boundary09728 screenA142000Rows09664_09728 :=
  screenA142000Block09664_09696.append screenA142000Block09696_09728

def screenA142000Rows09600_09728 : List CellEndpoint := screenA142000Rows09600_09664++screenA142000Rows09664_09728
theorem screenA142000Block09600_09728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09600 screenA142000Boundary09728 screenA142000Rows09600_09728 :=
  screenA142000Block09600_09664.append screenA142000Block09664_09728

def screenA142000Rows09472_09728 : List CellEndpoint := screenA142000Rows09472_09600++screenA142000Rows09600_09728
theorem screenA142000Block09472_09728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09472 screenA142000Boundary09728 screenA142000Rows09472_09728 :=
  screenA142000Block09472_09600.append screenA142000Block09600_09728

def screenA142000Rows09216_09728 : List CellEndpoint := screenA142000Rows09216_09472++screenA142000Rows09472_09728
theorem screenA142000Block09216_09728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary09728 screenA142000Rows09216_09728 :=
  screenA142000Block09216_09472.append screenA142000Block09472_09728

end V8.RealModel.ScreenGrid
