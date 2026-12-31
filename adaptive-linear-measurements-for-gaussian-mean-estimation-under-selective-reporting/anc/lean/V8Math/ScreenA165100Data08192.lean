import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows08192_08224 : List CellEndpoint := [
  ⟨3518975,3801580⟩,
  ⟨3518910,3801519⟩,
  ⟨3518844,3801459⟩,
  ⟨3518779,3801398⟩,
  ⟨3518714,3801338⟩,
  ⟨3518648,3801277⟩,
  ⟨3518583,3801217⟩,
  ⟨3518518,3801157⟩,
  ⟨3518452,3801096⟩,
  ⟨3518387,3801036⟩,
  ⟨3518321,3800975⟩,
  ⟨3518256,3800915⟩,
  ⟨3518191,3800854⟩,
  ⟨3518125,3800794⟩,
  ⟨3518060,3800734⟩,
  ⟨3517995,3800673⟩,
  ⟨3517929,3800613⟩,
  ⟨3517864,3800553⟩,
  ⟨3517799,3800492⟩,
  ⟨3517734,3800432⟩,
  ⟨3517668,3800371⟩,
  ⟨3517603,3800311⟩,
  ⟨3517538,3800251⟩,
  ⟨3517472,3800190⟩,
  ⟨3517407,3800130⟩,
  ⟨3517342,3800070⟩,
  ⟨3517277,3800010⟩,
  ⟨3517211,3799949⟩,
  ⟨3517146,3799889⟩,
  ⟨3517081,3799829⟩,
  ⟨3517016,3799768⟩,
  ⟨3516950,3799708⟩
]

theorem screenA165100Block08192_08224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary08224 screenA165100Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8192 screenA165100Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08224_08256 : List CellEndpoint := [
  ⟨3516885,3799648⟩,
  ⟨3516820,3799587⟩,
  ⟨3516755,3799527⟩,
  ⟨3516690,3799467⟩,
  ⟨3516624,3799407⟩,
  ⟨3516559,3799346⟩,
  ⟨3516494,3799286⟩,
  ⟨3516429,3799226⟩,
  ⟨3516364,3799166⟩,
  ⟨3516299,3799106⟩,
  ⟨3516233,3799045⟩,
  ⟨3516168,3798985⟩,
  ⟨3516103,3798925⟩,
  ⟨3516038,3798865⟩,
  ⟨3515973,3798805⟩,
  ⟨3515908,3798744⟩,
  ⟨3515843,3798684⟩,
  ⟨3515778,3798624⟩,
  ⟨3515712,3798564⟩,
  ⟨3515647,3798504⟩,
  ⟨3515582,3798444⟩,
  ⟨3515517,3798384⟩,
  ⟨3515452,3798323⟩,
  ⟨3515387,3798263⟩,
  ⟨3515322,3798203⟩,
  ⟨3515257,3798143⟩,
  ⟨3515192,3798083⟩,
  ⟨3515127,3798023⟩,
  ⟨3515062,3797963⟩,
  ⟨3514997,3797903⟩,
  ⟨3514932,3797843⟩,
  ⟨3514867,3797782⟩
]

theorem screenA165100Block08224_08256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08224 screenA165100Boundary08256 screenA165100Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8224 screenA165100Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08256_08288 : List CellEndpoint := [
  ⟨3514802,3797722⟩,
  ⟨3514737,3797662⟩,
  ⟨3514672,3797602⟩,
  ⟨3514607,3797542⟩,
  ⟨3514542,3797482⟩,
  ⟨3514477,3797422⟩,
  ⟨3514412,3797362⟩,
  ⟨3514347,3797302⟩,
  ⟨3514282,3797242⟩,
  ⟨3514217,3797182⟩,
  ⟨3514152,3797122⟩,
  ⟨3514087,3797062⟩,
  ⟨3514022,3797002⟩,
  ⟨3513957,3796942⟩,
  ⟨3513892,3796882⟩,
  ⟨3513828,3796822⟩,
  ⟨3513763,3796762⟩,
  ⟨3513698,3796702⟩,
  ⟨3513633,3796642⟩,
  ⟨3513568,3796582⟩,
  ⟨3513503,3796522⟩,
  ⟨3513438,3796462⟩,
  ⟨3513373,3796403⟩,
  ⟨3513308,3796343⟩,
  ⟨3513244,3796283⟩,
  ⟨3513179,3796223⟩,
  ⟨3513114,3796163⟩,
  ⟨3513049,3796103⟩,
  ⟨3512984,3796043⟩,
  ⟨3512919,3795983⟩,
  ⟨3512855,3795923⟩,
  ⟨3512790,3795863⟩
]

theorem screenA165100Block08256_08288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08256 screenA165100Boundary08288 screenA165100Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8256 screenA165100Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08288_08320 : List CellEndpoint := [
  ⟨3512725,3795804⟩,
  ⟨3512660,3795744⟩,
  ⟨3512595,3795684⟩,
  ⟨3512531,3795624⟩,
  ⟨3512466,3795564⟩,
  ⟨3512401,3795504⟩,
  ⟨3512336,3795445⟩,
  ⟨3512272,3795385⟩,
  ⟨3512207,3795325⟩,
  ⟨3512142,3795265⟩,
  ⟨3512077,3795205⟩,
  ⟨3512013,3795146⟩,
  ⟨3511948,3795086⟩,
  ⟨3511883,3795026⟩,
  ⟨3511819,3794966⟩,
  ⟨3511754,3794906⟩,
  ⟨3511689,3794847⟩,
  ⟨3511624,3794787⟩,
  ⟨3511560,3794727⟩,
  ⟨3511495,3794667⟩,
  ⟨3511430,3794608⟩,
  ⟨3511366,3794548⟩,
  ⟨3511301,3794488⟩,
  ⟨3511236,3794429⟩,
  ⟨3511172,3794369⟩,
  ⟨3511107,3794309⟩,
  ⟨3511043,3794249⟩,
  ⟨3510978,3794190⟩,
  ⟨3510913,3794130⟩,
  ⟨3510849,3794070⟩,
  ⟨3510784,3794011⟩,
  ⟨3510719,3793951⟩
]

theorem screenA165100Block08288_08320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08288 screenA165100Boundary08320 screenA165100Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8288 screenA165100Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08320_08352 : List CellEndpoint := [
  ⟨3510655,3793891⟩,
  ⟨3510590,3793832⟩,
  ⟨3510526,3793772⟩,
  ⟨3510461,3793712⟩,
  ⟨3510397,3793653⟩,
  ⟨3510332,3793593⟩,
  ⟨3510267,3793534⟩,
  ⟨3510203,3793474⟩,
  ⟨3510138,3793414⟩,
  ⟨3510074,3793355⟩,
  ⟨3510009,3793295⟩,
  ⟨3509945,3793236⟩,
  ⟨3509880,3793176⟩,
  ⟨3509816,3793116⟩,
  ⟨3509751,3793057⟩,
  ⟨3509687,3792997⟩,
  ⟨3509622,3792938⟩,
  ⟨3509558,3792878⟩,
  ⟨3509493,3792819⟩,
  ⟨3509429,3792759⟩,
  ⟨3509364,3792700⟩,
  ⟨3509300,3792640⟩,
  ⟨3509235,3792580⟩,
  ⟨3509171,3792521⟩,
  ⟨3509107,3792461⟩,
  ⟨3509042,3792402⟩,
  ⟨3508978,3792342⟩,
  ⟨3508913,3792283⟩,
  ⟨3508849,3792223⟩,
  ⟨3508784,3792164⟩,
  ⟨3508720,3792105⟩,
  ⟨3508656,3792045⟩
]

theorem screenA165100Block08320_08352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08320 screenA165100Boundary08352 screenA165100Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8320 screenA165100Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08352_08384 : List CellEndpoint := [
  ⟨3508591,3791986⟩,
  ⟨3508527,3791926⟩,
  ⟨3508462,3791867⟩,
  ⟨3508398,3791807⟩,
  ⟨3508334,3791748⟩,
  ⟨3508269,3791688⟩,
  ⟨3508205,3791629⟩,
  ⟨3508141,3791570⟩,
  ⟨3508076,3791510⟩,
  ⟨3508012,3791451⟩,
  ⟨3507948,3791391⟩,
  ⟨3507883,3791332⟩,
  ⟨3507819,3791273⟩,
  ⟨3507755,3791213⟩,
  ⟨3507690,3791154⟩,
  ⟨3507626,3791095⟩,
  ⟨3507562,3791035⟩,
  ⟨3507498,3790976⟩,
  ⟨3507433,3790916⟩,
  ⟨3507369,3790857⟩,
  ⟨3507305,3790798⟩,
  ⟨3507240,3790738⟩,
  ⟨3507176,3790679⟩,
  ⟨3507112,3790620⟩,
  ⟨3507048,3790561⟩,
  ⟨3506984,3790501⟩,
  ⟨3506919,3790442⟩,
  ⟨3506855,3790383⟩,
  ⟨3506791,3790323⟩,
  ⟨3506727,3790264⟩,
  ⟨3506662,3790205⟩,
  ⟨3506598,3790146⟩
]

theorem screenA165100Block08352_08384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08352 screenA165100Boundary08384 screenA165100Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8352 screenA165100Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08384_08416 : List CellEndpoint := [
  ⟨3506534,3790086⟩,
  ⟨3506470,3790027⟩,
  ⟨3506406,3789968⟩,
  ⟨3506342,3789909⟩,
  ⟨3506277,3789849⟩,
  ⟨3506213,3789790⟩,
  ⟨3506149,3789731⟩,
  ⟨3506085,3789672⟩,
  ⟨3506021,3789612⟩,
  ⟨3505957,3789553⟩,
  ⟨3505892,3789494⟩,
  ⟨3505828,3789435⟩,
  ⟨3505764,3789376⟩,
  ⟨3505700,3789317⟩,
  ⟨3505636,3789257⟩,
  ⟨3505572,3789198⟩,
  ⟨3505508,3789139⟩,
  ⟨3505444,3789080⟩,
  ⟨3505380,3789021⟩,
  ⟨3505316,3788962⟩,
  ⟨3505252,3788902⟩,
  ⟨3505188,3788843⟩,
  ⟨3505123,3788784⟩,
  ⟨3505059,3788725⟩,
  ⟨3504995,3788666⟩,
  ⟨3504931,3788607⟩,
  ⟨3504867,3788548⟩,
  ⟨3504803,3788489⟩,
  ⟨3504739,3788430⟩,
  ⟨3504675,3788371⟩,
  ⟨3504611,3788311⟩,
  ⟨3504547,3788252⟩
]

theorem screenA165100Block08384_08416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08384 screenA165100Boundary08416 screenA165100Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8384 screenA165100Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08416_08448 : List CellEndpoint := [
  ⟨3504483,3788193⟩,
  ⟨3504419,3788134⟩,
  ⟨3504355,3788075⟩,
  ⟨3504291,3788016⟩,
  ⟨3504227,3787957⟩,
  ⟨3504163,3787898⟩,
  ⟨3504099,3787839⟩,
  ⟨3504036,3787780⟩,
  ⟨3503972,3787721⟩,
  ⟨3503908,3787662⟩,
  ⟨3503844,3787603⟩,
  ⟨3503780,3787544⟩,
  ⟨3503716,3787485⟩,
  ⟨3503652,3787426⟩,
  ⟨3503588,3787367⟩,
  ⟨3503524,3787308⟩,
  ⟨3503460,3787249⟩,
  ⟨3503396,3787190⟩,
  ⟨3503333,3787131⟩,
  ⟨3503269,3787072⟩,
  ⟨3503205,3787014⟩,
  ⟨3503141,3786955⟩,
  ⟨3503077,3786896⟩,
  ⟨3503013,3786837⟩,
  ⟨3502949,3786778⟩,
  ⟨3502886,3786719⟩,
  ⟨3502822,3786660⟩,
  ⟨3502758,3786601⟩,
  ⟨3502694,3786542⟩,
  ⟨3502630,3786483⟩,
  ⟨3502567,3786425⟩,
  ⟨3502503,3786366⟩
]

theorem screenA165100Block08416_08448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08416 screenA165100Boundary08448 screenA165100Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8416 screenA165100Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08448_08480 : List CellEndpoint := [
  ⟨3502439,3786307⟩,
  ⟨3502375,3786248⟩,
  ⟨3502311,3786189⟩,
  ⟨3502248,3786130⟩,
  ⟨3502184,3786071⟩,
  ⟨3502120,3786013⟩,
  ⟨3502056,3785954⟩,
  ⟨3501993,3785895⟩,
  ⟨3501929,3785836⟩,
  ⟨3501865,3785777⟩,
  ⟨3501801,3785719⟩,
  ⟨3501738,3785660⟩,
  ⟨3501674,3785601⟩,
  ⟨3501610,3785542⟩,
  ⟨3501547,3785483⟩,
  ⟨3501483,3785425⟩,
  ⟨3501419,3785366⟩,
  ⟨3501356,3785307⟩,
  ⟨3501292,3785248⟩,
  ⟨3501228,3785190⟩,
  ⟨3501165,3785131⟩,
  ⟨3501101,3785072⟩,
  ⟨3501037,3785013⟩,
  ⟨3500974,3784955⟩,
  ⟨3500910,3784896⟩,
  ⟨3500846,3784837⟩,
  ⟨3500783,3784779⟩,
  ⟨3500719,3784720⟩,
  ⟨3500655,3784661⟩,
  ⟨3500592,3784603⟩,
  ⟨3500528,3784544⟩,
  ⟨3500465,3784485⟩
]

theorem screenA165100Block08448_08480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08448 screenA165100Boundary08480 screenA165100Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8448 screenA165100Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08480_08512 : List CellEndpoint := [
  ⟨3500401,3784426⟩,
  ⟨3500337,3784368⟩,
  ⟨3500274,3784309⟩,
  ⟨3500210,3784251⟩,
  ⟨3500147,3784192⟩,
  ⟨3500083,3784133⟩,
  ⟨3500020,3784075⟩,
  ⟨3499956,3784016⟩,
  ⟨3499892,3783957⟩,
  ⟨3499829,3783899⟩,
  ⟨3499765,3783840⟩,
  ⟨3499702,3783782⟩,
  ⟨3499638,3783723⟩,
  ⟨3499575,3783664⟩,
  ⟨3499511,3783606⟩,
  ⟨3499448,3783547⟩,
  ⟨3499384,3783489⟩,
  ⟨3499321,3783430⟩,
  ⟨3499257,3783372⟩,
  ⟨3499194,3783313⟩,
  ⟨3499130,3783254⟩,
  ⟨3499067,3783196⟩,
  ⟨3499003,3783137⟩,
  ⟨3498940,3783079⟩,
  ⟨3498877,3783020⟩,
  ⟨3498813,3782962⟩,
  ⟨3498750,3782903⟩,
  ⟨3498686,3782845⟩,
  ⟨3498623,3782786⟩,
  ⟨3498559,3782728⟩,
  ⟨3498496,3782669⟩,
  ⟨3498433,3782611⟩
]

theorem screenA165100Block08480_08512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08480 screenA165100Boundary08512 screenA165100Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8480 screenA165100Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08512_08544 : List CellEndpoint := [
  ⟨3498369,3782552⟩,
  ⟨3498306,3782494⟩,
  ⟨3498242,3782436⟩,
  ⟨3498179,3782377⟩,
  ⟨3498116,3782319⟩,
  ⟨3498052,3782260⟩,
  ⟨3497989,3782202⟩,
  ⟨3497926,3782143⟩,
  ⟨3497862,3782085⟩,
  ⟨3497799,3782026⟩,
  ⟨3497736,3781968⟩,
  ⟨3497672,3781910⟩,
  ⟨3497609,3781851⟩,
  ⟨3497546,3781793⟩,
  ⟨3497482,3781735⟩,
  ⟨3497419,3781676⟩,
  ⟨3497356,3781618⟩,
  ⟨3497292,3781559⟩,
  ⟨3497229,3781501⟩,
  ⟨3497166,3781443⟩,
  ⟨3497102,3781384⟩,
  ⟨3497039,3781326⟩,
  ⟨3496976,3781268⟩,
  ⟨3496913,3781209⟩,
  ⟨3496849,3781151⟩,
  ⟨3496786,3781093⟩,
  ⟨3496723,3781034⟩,
  ⟨3496660,3780976⟩,
  ⟨3496597,3780918⟩,
  ⟨3496533,3780859⟩,
  ⟨3496470,3780801⟩,
  ⟨3496407,3780743⟩
]

theorem screenA165100Block08512_08544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08512 screenA165100Boundary08544 screenA165100Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8512 screenA165100Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08544_08576 : List CellEndpoint := [
  ⟨3496344,3780685⟩,
  ⟨3496280,3780626⟩,
  ⟨3496217,3780568⟩,
  ⟨3496154,3780510⟩,
  ⟨3496091,3780452⟩,
  ⟨3496028,3780393⟩,
  ⟨3495965,3780335⟩,
  ⟨3495901,3780277⟩,
  ⟨3495838,3780219⟩,
  ⟨3495775,3780160⟩,
  ⟨3495712,3780102⟩,
  ⟨3495649,3780044⟩,
  ⟨3495586,3779986⟩,
  ⟨3495523,3779928⟩,
  ⟨3495460,3779869⟩,
  ⟨3495396,3779811⟩,
  ⟨3495333,3779753⟩,
  ⟨3495270,3779695⟩,
  ⟨3495207,3779637⟩,
  ⟨3495144,3779579⟩,
  ⟨3495081,3779520⟩,
  ⟨3495018,3779462⟩,
  ⟨3494955,3779404⟩,
  ⟨3494892,3779346⟩,
  ⟨3494829,3779288⟩,
  ⟨3494766,3779230⟩,
  ⟨3494703,3779172⟩,
  ⟨3494640,3779113⟩,
  ⟨3494576,3779055⟩,
  ⟨3494513,3778997⟩,
  ⟨3494450,3778939⟩,
  ⟨3494387,3778881⟩
]

theorem screenA165100Block08544_08576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08544 screenA165100Boundary08576 screenA165100Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8544 screenA165100Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08576_08608 : List CellEndpoint := [
  ⟨3494324,3778823⟩,
  ⟨3494261,3778765⟩,
  ⟨3494198,3778707⟩,
  ⟨3494135,3778649⟩,
  ⟨3494072,3778591⟩,
  ⟨3494009,3778533⟩,
  ⟨3493946,3778475⟩,
  ⟨3493883,3778417⟩,
  ⟨3493821,3778358⟩,
  ⟨3493758,3778300⟩,
  ⟨3493695,3778242⟩,
  ⟨3493632,3778184⟩,
  ⟨3493569,3778126⟩,
  ⟨3493506,3778068⟩,
  ⟨3493443,3778010⟩,
  ⟨3493380,3777952⟩,
  ⟨3493317,3777894⟩,
  ⟨3493254,3777836⟩,
  ⟨3493191,3777778⟩,
  ⟨3493128,3777720⟩,
  ⟨3493065,3777663⟩,
  ⟨3493003,3777605⟩,
  ⟨3492940,3777547⟩,
  ⟨3492877,3777489⟩,
  ⟨3492814,3777431⟩,
  ⟨3492751,3777373⟩,
  ⟨3492688,3777315⟩,
  ⟨3492625,3777257⟩,
  ⟨3492563,3777199⟩,
  ⟨3492500,3777141⟩,
  ⟨3492437,3777083⟩,
  ⟨3492374,3777025⟩
]

theorem screenA165100Block08576_08608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08576 screenA165100Boundary08608 screenA165100Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8576 screenA165100Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08608_08640 : List CellEndpoint := [
  ⟨3492311,3776967⟩,
  ⟨3492248,3776909⟩,
  ⟨3492186,3776852⟩,
  ⟨3492123,3776794⟩,
  ⟨3492060,3776736⟩,
  ⟨3491997,3776678⟩,
  ⟨3491935,3776620⟩,
  ⟨3491872,3776562⟩,
  ⟨3491809,3776504⟩,
  ⟨3491746,3776447⟩,
  ⟨3491683,3776389⟩,
  ⟨3491621,3776331⟩,
  ⟨3491558,3776273⟩,
  ⟨3491495,3776215⟩,
  ⟨3491432,3776157⟩,
  ⟨3491370,3776100⟩,
  ⟨3491307,3776042⟩,
  ⟨3491244,3775984⟩,
  ⟨3491182,3775926⟩,
  ⟨3491119,3775869⟩,
  ⟨3491056,3775811⟩,
  ⟨3490993,3775753⟩,
  ⟨3490931,3775695⟩,
  ⟨3490868,3775637⟩,
  ⟨3490805,3775580⟩,
  ⟨3490743,3775522⟩,
  ⟨3490680,3775464⟩,
  ⟨3490617,3775406⟩,
  ⟨3490555,3775349⟩,
  ⟨3490492,3775291⟩,
  ⟨3490429,3775233⟩,
  ⟨3490367,3775176⟩
]

theorem screenA165100Block08608_08640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08608 screenA165100Boundary08640 screenA165100Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8608 screenA165100Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08640_08672 : List CellEndpoint := [
  ⟨3490304,3775118⟩,
  ⟨3490242,3775060⟩,
  ⟨3490179,3775003⟩,
  ⟨3490116,3774945⟩,
  ⟨3490054,3774887⟩,
  ⟨3489991,3774829⟩,
  ⟨3489929,3774772⟩,
  ⟨3489866,3774714⟩,
  ⟨3489803,3774656⟩,
  ⟨3489741,3774599⟩,
  ⟨3489678,3774541⟩,
  ⟨3489616,3774484⟩,
  ⟨3489553,3774426⟩,
  ⟨3489491,3774368⟩,
  ⟨3489428,3774311⟩,
  ⟨3489365,3774253⟩,
  ⟨3489303,3774195⟩,
  ⟨3489240,3774138⟩,
  ⟨3489178,3774080⟩,
  ⟨3489115,3774023⟩,
  ⟨3489053,3773965⟩,
  ⟨3488990,3773907⟩,
  ⟨3488928,3773850⟩,
  ⟨3488865,3773792⟩,
  ⟨3488803,3773735⟩,
  ⟨3488740,3773677⟩,
  ⟨3488678,3773620⟩,
  ⟨3488615,3773562⟩,
  ⟨3488553,3773505⟩,
  ⟨3488491,3773447⟩,
  ⟨3488428,3773390⟩,
  ⟨3488366,3773332⟩
]

theorem screenA165100Block08640_08672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08640 screenA165100Boundary08672 screenA165100Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8640 screenA165100Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08672_08704 : List CellEndpoint := [
  ⟨3488303,3773274⟩,
  ⟨3488241,3773217⟩,
  ⟨3488178,3773159⟩,
  ⟨3488116,3773102⟩,
  ⟨3488053,3773044⟩,
  ⟨3487991,3772987⟩,
  ⟨3487929,3772929⟩,
  ⟨3487866,3772872⟩,
  ⟨3487804,3772815⟩,
  ⟨3487741,3772757⟩,
  ⟨3487679,3772700⟩,
  ⟨3487617,3772642⟩,
  ⟨3487554,3772585⟩,
  ⟨3487492,3772527⟩,
  ⟨3487430,3772470⟩,
  ⟨3487367,3772412⟩,
  ⟨3487305,3772355⟩,
  ⟨3487243,3772298⟩,
  ⟨3487180,3772240⟩,
  ⟨3487118,3772183⟩,
  ⟨3487056,3772125⟩,
  ⟨3486993,3772068⟩,
  ⟨3486931,3772011⟩,
  ⟨3486869,3771953⟩,
  ⟨3486806,3771896⟩,
  ⟨3486744,3771838⟩,
  ⟨3486682,3771781⟩,
  ⟨3486619,3771724⟩,
  ⟨3486557,3771666⟩,
  ⟨3486495,3771609⟩,
  ⟨3486433,3771552⟩,
  ⟨3486370,3771494⟩
]

theorem screenA165100Block08672_08704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08672 screenA165100Boundary08704 screenA165100Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8672 screenA165100Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08192_08256 : List CellEndpoint := screenA165100Rows08192_08224++screenA165100Rows08224_08256
theorem screenA165100Block08192_08256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary08256 screenA165100Rows08192_08256 :=
  screenA165100Block08192_08224.append screenA165100Block08224_08256

def screenA165100Rows08256_08320 : List CellEndpoint := screenA165100Rows08256_08288++screenA165100Rows08288_08320
theorem screenA165100Block08256_08320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08256 screenA165100Boundary08320 screenA165100Rows08256_08320 :=
  screenA165100Block08256_08288.append screenA165100Block08288_08320

def screenA165100Rows08192_08320 : List CellEndpoint := screenA165100Rows08192_08256++screenA165100Rows08256_08320
theorem screenA165100Block08192_08320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary08320 screenA165100Rows08192_08320 :=
  screenA165100Block08192_08256.append screenA165100Block08256_08320

def screenA165100Rows08320_08384 : List CellEndpoint := screenA165100Rows08320_08352++screenA165100Rows08352_08384
theorem screenA165100Block08320_08384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08320 screenA165100Boundary08384 screenA165100Rows08320_08384 :=
  screenA165100Block08320_08352.append screenA165100Block08352_08384

def screenA165100Rows08384_08448 : List CellEndpoint := screenA165100Rows08384_08416++screenA165100Rows08416_08448
theorem screenA165100Block08384_08448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08384 screenA165100Boundary08448 screenA165100Rows08384_08448 :=
  screenA165100Block08384_08416.append screenA165100Block08416_08448

def screenA165100Rows08320_08448 : List CellEndpoint := screenA165100Rows08320_08384++screenA165100Rows08384_08448
theorem screenA165100Block08320_08448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08320 screenA165100Boundary08448 screenA165100Rows08320_08448 :=
  screenA165100Block08320_08384.append screenA165100Block08384_08448

def screenA165100Rows08192_08448 : List CellEndpoint := screenA165100Rows08192_08320++screenA165100Rows08320_08448
theorem screenA165100Block08192_08448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary08448 screenA165100Rows08192_08448 :=
  screenA165100Block08192_08320.append screenA165100Block08320_08448

def screenA165100Rows08448_08512 : List CellEndpoint := screenA165100Rows08448_08480++screenA165100Rows08480_08512
theorem screenA165100Block08448_08512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08448 screenA165100Boundary08512 screenA165100Rows08448_08512 :=
  screenA165100Block08448_08480.append screenA165100Block08480_08512

def screenA165100Rows08512_08576 : List CellEndpoint := screenA165100Rows08512_08544++screenA165100Rows08544_08576
theorem screenA165100Block08512_08576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08512 screenA165100Boundary08576 screenA165100Rows08512_08576 :=
  screenA165100Block08512_08544.append screenA165100Block08544_08576

def screenA165100Rows08448_08576 : List CellEndpoint := screenA165100Rows08448_08512++screenA165100Rows08512_08576
theorem screenA165100Block08448_08576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08448 screenA165100Boundary08576 screenA165100Rows08448_08576 :=
  screenA165100Block08448_08512.append screenA165100Block08512_08576

def screenA165100Rows08576_08640 : List CellEndpoint := screenA165100Rows08576_08608++screenA165100Rows08608_08640
theorem screenA165100Block08576_08640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08576 screenA165100Boundary08640 screenA165100Rows08576_08640 :=
  screenA165100Block08576_08608.append screenA165100Block08608_08640

def screenA165100Rows08640_08704 : List CellEndpoint := screenA165100Rows08640_08672++screenA165100Rows08672_08704
theorem screenA165100Block08640_08704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08640 screenA165100Boundary08704 screenA165100Rows08640_08704 :=
  screenA165100Block08640_08672.append screenA165100Block08672_08704

def screenA165100Rows08576_08704 : List CellEndpoint := screenA165100Rows08576_08640++screenA165100Rows08640_08704
theorem screenA165100Block08576_08704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08576 screenA165100Boundary08704 screenA165100Rows08576_08704 :=
  screenA165100Block08576_08640.append screenA165100Block08640_08704

def screenA165100Rows08448_08704 : List CellEndpoint := screenA165100Rows08448_08576++screenA165100Rows08576_08704
theorem screenA165100Block08448_08704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08448 screenA165100Boundary08704 screenA165100Rows08448_08704 :=
  screenA165100Block08448_08576.append screenA165100Block08576_08704

def screenA165100Rows08192_08704 : List CellEndpoint := screenA165100Rows08192_08448++screenA165100Rows08448_08704
theorem screenA165100Block08192_08704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary08704 screenA165100Rows08192_08704 :=
  screenA165100Block08192_08448.append screenA165100Block08448_08704

end V8.RealModel.ScreenGrid
