import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows04608_04640 : List CellEndpoint := [
  ⟨3687572,3958504⟩,
  ⟨3687462,3958401⟩,
  ⟨3687351,3958297⟩,
  ⟨3687241,3958193⟩,
  ⟨3687131,3958090⟩,
  ⟨3687020,3957986⟩,
  ⟨3686910,3957883⟩,
  ⟨3686799,3957779⟩,
  ⟨3686689,3957676⟩,
  ⟨3686579,3957572⟩,
  ⟨3686468,3957469⟩,
  ⟨3686358,3957365⟩,
  ⟨3686248,3957262⟩,
  ⟨3686137,3957158⟩,
  ⟨3686027,3957055⟩,
  ⟨3685917,3956951⟩,
  ⟨3685807,3956848⟩,
  ⟨3685697,3956745⟩,
  ⟨3685586,3956641⟩,
  ⟨3685476,3956538⟩,
  ⟨3685366,3956435⟩,
  ⟨3685256,3956331⟩,
  ⟨3685146,3956228⟩,
  ⟨3685036,3956125⟩,
  ⟨3684926,3956022⟩,
  ⟨3684816,3955919⟩,
  ⟨3684706,3955815⟩,
  ⟨3684596,3955712⟩,
  ⟨3684486,3955609⟩,
  ⟨3684376,3955506⟩,
  ⟨3684266,3955403⟩,
  ⟨3684156,3955300⟩
]

theorem screenA102700Block04608_04640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04608 screenA102700Boundary04640 screenA102700Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4608 screenA102700Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04640_04672 : List CellEndpoint := [
  ⟨3684046,3955197⟩,
  ⟨3683937,3955094⟩,
  ⟨3683827,3954991⟩,
  ⟨3683717,3954888⟩,
  ⟨3683607,3954785⟩,
  ⟨3683497,3954682⟩,
  ⟨3683388,3954579⟩,
  ⟨3683278,3954476⟩,
  ⟨3683168,3954373⟩,
  ⟨3683059,3954270⟩,
  ⟨3682949,3954167⟩,
  ⟨3682839,3954064⟩,
  ⟨3682730,3953962⟩,
  ⟨3682620,3953859⟩,
  ⟨3682510,3953756⟩,
  ⟨3682401,3953653⟩,
  ⟨3682291,3953551⟩,
  ⟨3682182,3953448⟩,
  ⟨3682072,3953345⟩,
  ⟨3681963,3953242⟩,
  ⟨3681853,3953140⟩,
  ⟨3681744,3953037⟩,
  ⟨3681635,3952935⟩,
  ⟨3681525,3952832⟩,
  ⟨3681416,3952729⟩,
  ⟨3681306,3952627⟩,
  ⟨3681197,3952524⟩,
  ⟨3681088,3952422⟩,
  ⟨3680979,3952319⟩,
  ⟨3680869,3952217⟩,
  ⟨3680760,3952114⟩,
  ⟨3680651,3952012⟩
]

theorem screenA102700Block04640_04672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04640 screenA102700Boundary04672 screenA102700Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4640 screenA102700Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04672_04704 : List CellEndpoint := [
  ⟨3680542,3951909⟩,
  ⟨3680432,3951807⟩,
  ⟨3680323,3951705⟩,
  ⟨3680214,3951602⟩,
  ⟨3680105,3951500⟩,
  ⟨3679996,3951398⟩,
  ⟨3679887,3951295⟩,
  ⟨3679778,3951193⟩,
  ⟨3679669,3951091⟩,
  ⟨3679560,3950988⟩,
  ⟨3679451,3950886⟩,
  ⟨3679342,3950784⟩,
  ⟨3679233,3950682⟩,
  ⟨3679124,3950580⟩,
  ⟨3679015,3950477⟩,
  ⟨3678906,3950375⟩,
  ⟨3678797,3950273⟩,
  ⟨3678688,3950171⟩,
  ⟨3678579,3950069⟩,
  ⟨3678470,3949967⟩,
  ⟨3678362,3949865⟩,
  ⟨3678253,3949763⟩,
  ⟨3678144,3949661⟩,
  ⟨3678035,3949559⟩,
  ⟨3677927,3949457⟩,
  ⟨3677818,3949355⟩,
  ⟨3677709,3949253⟩,
  ⟨3677600,3949151⟩,
  ⟨3677492,3949049⟩,
  ⟨3677383,3948947⟩,
  ⟨3677275,3948846⟩,
  ⟨3677166,3948744⟩
]

theorem screenA102700Block04672_04704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04672 screenA102700Boundary04704 screenA102700Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4672 screenA102700Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04704_04736 : List CellEndpoint := [
  ⟨3677057,3948642⟩,
  ⟨3676949,3948540⟩,
  ⟨3676840,3948438⟩,
  ⟨3676732,3948337⟩,
  ⟨3676623,3948235⟩,
  ⟨3676515,3948133⟩,
  ⟨3676407,3948032⟩,
  ⟨3676298,3947930⟩,
  ⟨3676190,3947828⟩,
  ⟨3676081,3947727⟩,
  ⟨3675973,3947625⟩,
  ⟨3675865,3947523⟩,
  ⟨3675756,3947422⟩,
  ⟨3675648,3947320⟩,
  ⟨3675540,3947219⟩,
  ⟨3675431,3947117⟩,
  ⟨3675323,3947016⟩,
  ⟨3675215,3946914⟩,
  ⟨3675107,3946813⟩,
  ⟨3674999,3946711⟩,
  ⟨3674890,3946610⟩,
  ⟨3674782,3946508⟩,
  ⟨3674674,3946407⟩,
  ⟨3674566,3946306⟩,
  ⟨3674458,3946204⟩,
  ⟨3674350,3946103⟩,
  ⟨3674242,3946002⟩,
  ⟨3674134,3945900⟩,
  ⟨3674026,3945799⟩,
  ⟨3673918,3945698⟩,
  ⟨3673810,3945597⟩,
  ⟨3673702,3945495⟩
]

theorem screenA102700Block04704_04736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04704 screenA102700Boundary04736 screenA102700Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4704 screenA102700Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04736_04768 : List CellEndpoint := [
  ⟨3673594,3945394⟩,
  ⟨3673486,3945293⟩,
  ⟨3673378,3945192⟩,
  ⟨3673270,3945091⟩,
  ⟨3673163,3944990⟩,
  ⟨3673055,3944889⟩,
  ⟨3672947,3944788⟩,
  ⟨3672839,3944686⟩,
  ⟨3672731,3944585⟩,
  ⟨3672624,3944484⟩,
  ⟨3672516,3944383⟩,
  ⟨3672408,3944282⟩,
  ⟨3672301,3944181⟩,
  ⟨3672193,3944081⟩,
  ⟨3672085,3943980⟩,
  ⟨3671978,3943879⟩,
  ⟨3671870,3943778⟩,
  ⟨3671762,3943677⟩,
  ⟨3671655,3943576⟩,
  ⟨3671547,3943475⟩,
  ⟨3671440,3943374⟩,
  ⟨3671332,3943274⟩,
  ⟨3671225,3943173⟩,
  ⟨3671117,3943072⟩,
  ⟨3671010,3942971⟩,
  ⟨3670902,3942871⟩,
  ⟨3670795,3942770⟩,
  ⟨3670688,3942669⟩,
  ⟨3670580,3942569⟩,
  ⟨3670473,3942468⟩,
  ⟨3670366,3942367⟩,
  ⟨3670258,3942267⟩
]

theorem screenA102700Block04736_04768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04736 screenA102700Boundary04768 screenA102700Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4736 screenA102700Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04768_04800 : List CellEndpoint := [
  ⟨3670151,3942166⟩,
  ⟨3670044,3942066⟩,
  ⟨3669936,3941965⟩,
  ⟨3669829,3941864⟩,
  ⟨3669722,3941764⟩,
  ⟨3669615,3941663⟩,
  ⟨3669508,3941563⟩,
  ⟨3669400,3941463⟩,
  ⟨3669293,3941362⟩,
  ⟨3669186,3941262⟩,
  ⟨3669079,3941161⟩,
  ⟨3668972,3941061⟩,
  ⟨3668865,3940961⟩,
  ⟨3668758,3940860⟩,
  ⟨3668651,3940760⟩,
  ⟨3668544,3940660⟩,
  ⟨3668437,3940559⟩,
  ⟨3668330,3940459⟩,
  ⟨3668223,3940359⟩,
  ⟨3668116,3940259⟩,
  ⟨3668009,3940158⟩,
  ⟨3667902,3940058⟩,
  ⟨3667795,3939958⟩,
  ⟨3667689,3939858⟩,
  ⟨3667582,3939758⟩,
  ⟨3667475,3939658⟩,
  ⟨3667368,3939557⟩,
  ⟨3667261,3939457⟩,
  ⟨3667155,3939357⟩,
  ⟨3667048,3939257⟩,
  ⟨3666941,3939157⟩,
  ⟨3666835,3939057⟩
]

theorem screenA102700Block04768_04800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04768 screenA102700Boundary04800 screenA102700Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4768 screenA102700Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04800_04832 : List CellEndpoint := [
  ⟨3666728,3938957⟩,
  ⟨3666621,3938857⟩,
  ⟨3666515,3938757⟩,
  ⟨3666408,3938657⟩,
  ⟨3666301,3938557⟩,
  ⟨3666195,3938458⟩,
  ⟨3666088,3938358⟩,
  ⟨3665982,3938258⟩,
  ⟨3665875,3938158⟩,
  ⟨3665769,3938058⟩,
  ⟨3665662,3937958⟩,
  ⟨3665556,3937859⟩,
  ⟨3665449,3937759⟩,
  ⟨3665343,3937659⟩,
  ⟨3665237,3937559⟩,
  ⟨3665130,3937460⟩,
  ⟨3665024,3937360⟩,
  ⟨3664917,3937260⟩,
  ⟨3664811,3937161⟩,
  ⟨3664705,3937061⟩,
  ⟨3664599,3936961⟩,
  ⟨3664492,3936862⟩,
  ⟨3664386,3936762⟩,
  ⟨3664280,3936663⟩,
  ⟨3664174,3936563⟩,
  ⟨3664067,3936463⟩,
  ⟨3663961,3936364⟩,
  ⟨3663855,3936264⟩,
  ⟨3663749,3936165⟩,
  ⟨3663643,3936066⟩,
  ⟨3663537,3935966⟩,
  ⟨3663431,3935867⟩
]

theorem screenA102700Block04800_04832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04800 screenA102700Boundary04832 screenA102700Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4800 screenA102700Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04832_04864 : List CellEndpoint := [
  ⟨3663325,3935767⟩,
  ⟨3663219,3935668⟩,
  ⟨3663113,3935568⟩,
  ⟨3663007,3935469⟩,
  ⟨3662901,3935370⟩,
  ⟨3662795,3935271⟩,
  ⟨3662689,3935171⟩,
  ⟨3662583,3935072⟩,
  ⟨3662477,3934973⟩,
  ⟨3662371,3934873⟩,
  ⟨3662265,3934774⟩,
  ⟨3662159,3934675⟩,
  ⟨3662054,3934576⟩,
  ⟨3661948,3934477⟩,
  ⟨3661842,3934378⟩,
  ⟨3661736,3934278⟩,
  ⟨3661630,3934179⟩,
  ⟨3661525,3934080⟩,
  ⟨3661419,3933981⟩,
  ⟨3661313,3933882⟩,
  ⟨3661208,3933783⟩,
  ⟨3661102,3933684⟩,
  ⟨3660996,3933585⟩,
  ⟨3660891,3933486⟩,
  ⟨3660785,3933387⟩,
  ⟨3660680,3933288⟩,
  ⟨3660574,3933189⟩,
  ⟨3660468,3933090⟩,
  ⟨3660363,3932991⟩,
  ⟨3660257,3932893⟩,
  ⟨3660152,3932794⟩,
  ⟨3660046,3932695⟩
]

theorem screenA102700Block04832_04864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04832 screenA102700Boundary04864 screenA102700Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4832 screenA102700Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04864_04896 : List CellEndpoint := [
  ⟨3659941,3932596⟩,
  ⟨3659836,3932497⟩,
  ⟨3659730,3932398⟩,
  ⟨3659625,3932300⟩,
  ⟨3659519,3932201⟩,
  ⟨3659414,3932102⟩,
  ⟨3659309,3932004⟩,
  ⟨3659203,3931905⟩,
  ⟨3659098,3931806⟩,
  ⟨3658993,3931707⟩,
  ⟨3658888,3931609⟩,
  ⟨3658782,3931510⟩,
  ⟨3658677,3931412⟩,
  ⟨3658572,3931313⟩,
  ⟨3658467,3931214⟩,
  ⟨3658361,3931116⟩,
  ⟨3658256,3931017⟩,
  ⟨3658151,3930919⟩,
  ⟨3658046,3930820⟩,
  ⟨3657941,3930722⟩,
  ⟨3657836,3930623⟩,
  ⟨3657731,3930525⟩,
  ⟨3657626,3930427⟩,
  ⟨3657521,3930328⟩,
  ⟨3657416,3930230⟩,
  ⟨3657311,3930131⟩,
  ⟨3657206,3930033⟩,
  ⟨3657101,3929935⟩,
  ⟨3656996,3929836⟩,
  ⟨3656891,3929738⟩,
  ⟨3656786,3929640⟩,
  ⟨3656681,3929542⟩
]

theorem screenA102700Block04864_04896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04864 screenA102700Boundary04896 screenA102700Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4864 screenA102700Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04896_04928 : List CellEndpoint := [
  ⟨3656577,3929443⟩,
  ⟨3656472,3929345⟩,
  ⟨3656367,3929247⟩,
  ⟨3656262,3929149⟩,
  ⟨3656157,3929051⟩,
  ⟨3656053,3928952⟩,
  ⟨3655948,3928854⟩,
  ⟨3655843,3928756⟩,
  ⟨3655738,3928658⟩,
  ⟨3655634,3928560⟩,
  ⟨3655529,3928462⟩,
  ⟨3655424,3928364⟩,
  ⟨3655320,3928266⟩,
  ⟨3655215,3928168⟩,
  ⟨3655111,3928070⟩,
  ⟨3655006,3927972⟩,
  ⟨3654902,3927874⟩,
  ⟨3654797,3927776⟩,
  ⟨3654692,3927678⟩,
  ⟨3654588,3927580⟩,
  ⟨3654484,3927482⟩,
  ⟨3654379,3927384⟩,
  ⟨3654275,3927287⟩,
  ⟨3654170,3927189⟩,
  ⟨3654066,3927091⟩,
  ⟨3653961,3926993⟩,
  ⟨3653857,3926895⟩,
  ⟨3653753,3926798⟩,
  ⟨3653648,3926700⟩,
  ⟨3653544,3926602⟩,
  ⟨3653440,3926504⟩,
  ⟨3653336,3926407⟩
]

theorem screenA102700Block04896_04928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04896 screenA102700Boundary04928 screenA102700Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4896 screenA102700Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04928_04960 : List CellEndpoint := [
  ⟨3653231,3926309⟩,
  ⟨3653127,3926211⟩,
  ⟨3653023,3926114⟩,
  ⟨3652919,3926016⟩,
  ⟨3652814,3925918⟩,
  ⟨3652710,3925821⟩,
  ⟨3652606,3925723⟩,
  ⟨3652502,3925626⟩,
  ⟨3652398,3925528⟩,
  ⟨3652294,3925431⟩,
  ⟨3652190,3925333⟩,
  ⟨3652086,3925236⟩,
  ⟨3651982,3925138⟩,
  ⟨3651878,3925041⟩,
  ⟨3651774,3924943⟩,
  ⟨3651670,3924846⟩,
  ⟨3651566,3924749⟩,
  ⟨3651462,3924651⟩,
  ⟨3651358,3924554⟩,
  ⟨3651254,3924456⟩,
  ⟨3651150,3924359⟩,
  ⟨3651046,3924262⟩,
  ⟨3650942,3924165⟩,
  ⟨3650838,3924067⟩,
  ⟨3650735,3923970⟩,
  ⟨3650631,3923873⟩,
  ⟨3650527,3923776⟩,
  ⟨3650423,3923678⟩,
  ⟨3650320,3923581⟩,
  ⟨3650216,3923484⟩,
  ⟨3650112,3923387⟩,
  ⟨3650008,3923290⟩
]

theorem screenA102700Block04928_04960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04928 screenA102700Boundary04960 screenA102700Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4928 screenA102700Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04960_04992 : List CellEndpoint := [
  ⟨3649905,3923193⟩,
  ⟨3649801,3923096⟩,
  ⟨3649697,3922998⟩,
  ⟨3649594,3922901⟩,
  ⟨3649490,3922804⟩,
  ⟨3649387,3922707⟩,
  ⟨3649283,3922610⟩,
  ⟨3649180,3922513⟩,
  ⟨3649076,3922416⟩,
  ⟨3648972,3922319⟩,
  ⟨3648869,3922222⟩,
  ⟨3648766,3922126⟩,
  ⟨3648662,3922029⟩,
  ⟨3648559,3921932⟩,
  ⟨3648455,3921835⟩,
  ⟨3648352,3921738⟩,
  ⟨3648248,3921641⟩,
  ⟨3648145,3921544⟩,
  ⟨3648042,3921448⟩,
  ⟨3647938,3921351⟩,
  ⟨3647835,3921254⟩,
  ⟨3647732,3921157⟩,
  ⟨3647629,3921061⟩,
  ⟨3647525,3920964⟩,
  ⟨3647422,3920867⟩,
  ⟨3647319,3920770⟩,
  ⟨3647216,3920674⟩,
  ⟨3647112,3920577⟩,
  ⟨3647009,3920480⟩,
  ⟨3646906,3920384⟩,
  ⟨3646803,3920287⟩,
  ⟨3646700,3920191⟩
]

theorem screenA102700Block04960_04992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04960 screenA102700Boundary04992 screenA102700Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4960 screenA102700Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04992_05024 : List CellEndpoint := [
  ⟨3646597,3920094⟩,
  ⟨3646494,3919998⟩,
  ⟨3646391,3919901⟩,
  ⟨3646288,3919805⟩,
  ⟨3646185,3919708⟩,
  ⟨3646082,3919612⟩,
  ⟨3645979,3919515⟩,
  ⟨3645876,3919419⟩,
  ⟨3645773,3919322⟩,
  ⟨3645670,3919226⟩,
  ⟨3645567,3919129⟩,
  ⟨3645464,3919033⟩,
  ⟨3645361,3918937⟩,
  ⟨3645258,3918840⟩,
  ⟨3645155,3918744⟩,
  ⟨3645053,3918648⟩,
  ⟨3644950,3918551⟩,
  ⟨3644847,3918455⟩,
  ⟨3644744,3918359⟩,
  ⟨3644641,3918263⟩,
  ⟨3644539,3918167⟩,
  ⟨3644436,3918070⟩,
  ⟨3644333,3917974⟩,
  ⟨3644231,3917878⟩,
  ⟨3644128,3917782⟩,
  ⟨3644025,3917686⟩,
  ⟨3643923,3917590⟩,
  ⟨3643820,3917493⟩,
  ⟨3643717,3917397⟩,
  ⟨3643615,3917301⟩,
  ⟨3643512,3917205⟩,
  ⟨3643410,3917109⟩
]

theorem screenA102700Block04992_05024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04992 screenA102700Boundary05024 screenA102700Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4992 screenA102700Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05024_05056 : List CellEndpoint := [
  ⟨3643307,3917013⟩,
  ⟨3643205,3916917⟩,
  ⟨3643102,3916821⟩,
  ⟨3643000,3916725⟩,
  ⟨3642897,3916629⟩,
  ⟨3642795,3916533⟩,
  ⟨3642693,3916438⟩,
  ⟨3642590,3916342⟩,
  ⟨3642488,3916246⟩,
  ⟨3642385,3916150⟩,
  ⟨3642283,3916054⟩,
  ⟨3642181,3915958⟩,
  ⟨3642078,3915862⟩,
  ⟨3641976,3915767⟩,
  ⟨3641874,3915671⟩,
  ⟨3641772,3915575⟩,
  ⟨3641669,3915479⟩,
  ⟨3641567,3915384⟩,
  ⟨3641465,3915288⟩,
  ⟨3641363,3915192⟩,
  ⟨3641261,3915097⟩,
  ⟨3641158,3915001⟩,
  ⟨3641056,3914905⟩,
  ⟨3640954,3914810⟩,
  ⟨3640852,3914714⟩,
  ⟨3640750,3914618⟩,
  ⟨3640648,3914523⟩,
  ⟨3640546,3914427⟩,
  ⟨3640444,3914332⟩,
  ⟨3640342,3914236⟩,
  ⟨3640240,3914141⟩,
  ⟨3640138,3914045⟩
]

theorem screenA102700Block05024_05056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05024 screenA102700Boundary05056 screenA102700Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5024 screenA102700Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05056_05088 : List CellEndpoint := [
  ⟨3640036,3913950⟩,
  ⟨3639934,3913854⟩,
  ⟨3639832,3913759⟩,
  ⟨3639730,3913663⟩,
  ⟨3639628,3913568⟩,
  ⟨3639526,3913473⟩,
  ⟨3639424,3913377⟩,
  ⟨3639323,3913282⟩,
  ⟨3639221,3913187⟩,
  ⟨3639119,3913091⟩,
  ⟨3639017,3912996⟩,
  ⟨3638915,3912901⟩,
  ⟨3638814,3912805⟩,
  ⟨3638712,3912710⟩,
  ⟨3638610,3912615⟩,
  ⟨3638508,3912520⟩,
  ⟨3638407,3912424⟩,
  ⟨3638305,3912329⟩,
  ⟨3638203,3912234⟩,
  ⟨3638102,3912139⟩,
  ⟨3638000,3912044⟩,
  ⟨3637899,3911949⟩,
  ⟨3637797,3911854⟩,
  ⟨3637695,3911758⟩,
  ⟨3637594,3911663⟩,
  ⟨3637492,3911568⟩,
  ⟨3637391,3911473⟩,
  ⟨3637289,3911378⟩,
  ⟨3637188,3911283⟩,
  ⟨3637086,3911188⟩,
  ⟨3636985,3911093⟩,
  ⟨3636884,3910998⟩
]

theorem screenA102700Block05056_05088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05056 screenA102700Boundary05088 screenA102700Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5056 screenA102700Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05088_05120 : List CellEndpoint := [
  ⟨3636782,3910903⟩,
  ⟨3636681,3910809⟩,
  ⟨3636579,3910714⟩,
  ⟨3636478,3910619⟩,
  ⟨3636377,3910524⟩,
  ⟨3636275,3910429⟩,
  ⟨3636174,3910334⟩,
  ⟨3636073,3910239⟩,
  ⟨3635972,3910145⟩,
  ⟨3635870,3910050⟩,
  ⟨3635769,3909955⟩,
  ⟨3635668,3909860⟩,
  ⟨3635567,3909765⟩,
  ⟨3635466,3909671⟩,
  ⟨3635364,3909576⟩,
  ⟨3635263,3909481⟩,
  ⟨3635162,3909387⟩,
  ⟨3635061,3909292⟩,
  ⟨3634960,3909197⟩,
  ⟨3634859,3909103⟩,
  ⟨3634758,3909008⟩,
  ⟨3634657,3908914⟩,
  ⟨3634556,3908819⟩,
  ⟨3634455,3908724⟩,
  ⟨3634354,3908630⟩,
  ⟨3634253,3908535⟩,
  ⟨3634152,3908441⟩,
  ⟨3634051,3908346⟩,
  ⟨3633950,3908252⟩,
  ⟨3633849,3908157⟩,
  ⟨3633748,3908063⟩,
  ⟨3633647,3907969⟩
]

theorem screenA102700Block05088_05120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05088 screenA102700Boundary05120 screenA102700Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5088 screenA102700Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04608_04672 : List CellEndpoint := screenA102700Rows04608_04640++screenA102700Rows04640_04672
theorem screenA102700Block04608_04672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04608 screenA102700Boundary04672 screenA102700Rows04608_04672 :=
  screenA102700Block04608_04640.append screenA102700Block04640_04672

def screenA102700Rows04672_04736 : List CellEndpoint := screenA102700Rows04672_04704++screenA102700Rows04704_04736
theorem screenA102700Block04672_04736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04672 screenA102700Boundary04736 screenA102700Rows04672_04736 :=
  screenA102700Block04672_04704.append screenA102700Block04704_04736

def screenA102700Rows04608_04736 : List CellEndpoint := screenA102700Rows04608_04672++screenA102700Rows04672_04736
theorem screenA102700Block04608_04736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04608 screenA102700Boundary04736 screenA102700Rows04608_04736 :=
  screenA102700Block04608_04672.append screenA102700Block04672_04736

def screenA102700Rows04736_04800 : List CellEndpoint := screenA102700Rows04736_04768++screenA102700Rows04768_04800
theorem screenA102700Block04736_04800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04736 screenA102700Boundary04800 screenA102700Rows04736_04800 :=
  screenA102700Block04736_04768.append screenA102700Block04768_04800

def screenA102700Rows04800_04864 : List CellEndpoint := screenA102700Rows04800_04832++screenA102700Rows04832_04864
theorem screenA102700Block04800_04864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04800 screenA102700Boundary04864 screenA102700Rows04800_04864 :=
  screenA102700Block04800_04832.append screenA102700Block04832_04864

def screenA102700Rows04736_04864 : List CellEndpoint := screenA102700Rows04736_04800++screenA102700Rows04800_04864
theorem screenA102700Block04736_04864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04736 screenA102700Boundary04864 screenA102700Rows04736_04864 :=
  screenA102700Block04736_04800.append screenA102700Block04800_04864

def screenA102700Rows04608_04864 : List CellEndpoint := screenA102700Rows04608_04736++screenA102700Rows04736_04864
theorem screenA102700Block04608_04864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04608 screenA102700Boundary04864 screenA102700Rows04608_04864 :=
  screenA102700Block04608_04736.append screenA102700Block04736_04864

def screenA102700Rows04864_04928 : List CellEndpoint := screenA102700Rows04864_04896++screenA102700Rows04896_04928
theorem screenA102700Block04864_04928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04864 screenA102700Boundary04928 screenA102700Rows04864_04928 :=
  screenA102700Block04864_04896.append screenA102700Block04896_04928

def screenA102700Rows04928_04992 : List CellEndpoint := screenA102700Rows04928_04960++screenA102700Rows04960_04992
theorem screenA102700Block04928_04992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04928 screenA102700Boundary04992 screenA102700Rows04928_04992 :=
  screenA102700Block04928_04960.append screenA102700Block04960_04992

def screenA102700Rows04864_04992 : List CellEndpoint := screenA102700Rows04864_04928++screenA102700Rows04928_04992
theorem screenA102700Block04864_04992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04864 screenA102700Boundary04992 screenA102700Rows04864_04992 :=
  screenA102700Block04864_04928.append screenA102700Block04928_04992

def screenA102700Rows04992_05056 : List CellEndpoint := screenA102700Rows04992_05024++screenA102700Rows05024_05056
theorem screenA102700Block04992_05056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04992 screenA102700Boundary05056 screenA102700Rows04992_05056 :=
  screenA102700Block04992_05024.append screenA102700Block05024_05056

def screenA102700Rows05056_05120 : List CellEndpoint := screenA102700Rows05056_05088++screenA102700Rows05088_05120
theorem screenA102700Block05056_05120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05056 screenA102700Boundary05120 screenA102700Rows05056_05120 :=
  screenA102700Block05056_05088.append screenA102700Block05088_05120

def screenA102700Rows04992_05120 : List CellEndpoint := screenA102700Rows04992_05056++screenA102700Rows05056_05120
theorem screenA102700Block04992_05120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04992 screenA102700Boundary05120 screenA102700Rows04992_05120 :=
  screenA102700Block04992_05056.append screenA102700Block05056_05120

def screenA102700Rows04864_05120 : List CellEndpoint := screenA102700Rows04864_04992++screenA102700Rows04992_05120
theorem screenA102700Block04864_05120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04864 screenA102700Boundary05120 screenA102700Rows04864_05120 :=
  screenA102700Block04864_04992.append screenA102700Block04992_05120

def screenA102700Rows04608_05120 : List CellEndpoint := screenA102700Rows04608_04864++screenA102700Rows04864_05120
theorem screenA102700Block04608_05120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04608 screenA102700Boundary05120 screenA102700Rows04608_05120 :=
  screenA102700Block04608_04864.append screenA102700Block04864_05120

end V8.RealModel.ScreenGrid
