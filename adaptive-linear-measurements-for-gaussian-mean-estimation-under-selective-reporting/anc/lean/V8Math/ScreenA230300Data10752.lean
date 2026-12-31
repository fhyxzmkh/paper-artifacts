import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows10752_10784 : List CellEndpoint := [
  ⟨3464689,3752153⟩,
  ⟨3464638,3752107⟩,
  ⟨3464587,3752060⟩,
  ⟨3464536,3752013⟩,
  ⟨3464485,3751967⟩,
  ⟨3464434,3751920⟩,
  ⟨3464383,3751874⟩,
  ⟨3464332,3751827⟩,
  ⟨3464281,3751780⟩,
  ⟨3464230,3751734⟩,
  ⟨3464179,3751687⟩,
  ⟨3464128,3751641⟩,
  ⟨3464077,3751594⟩,
  ⟨3464026,3751548⟩,
  ⟨3463975,3751501⟩,
  ⟨3463924,3751454⟩,
  ⟨3463873,3751408⟩,
  ⟨3463822,3751361⟩,
  ⟨3463771,3751315⟩,
  ⟨3463720,3751268⟩,
  ⟨3463669,3751222⟩,
  ⟨3463618,3751175⟩,
  ⟨3463567,3751129⟩,
  ⟨3463516,3751082⟩,
  ⟨3463465,3751035⟩,
  ⟨3463414,3750989⟩,
  ⟨3463363,3750942⟩,
  ⟨3463313,3750896⟩,
  ⟨3463262,3750849⟩,
  ⟨3463211,3750803⟩,
  ⟨3463160,3750756⟩,
  ⟨3463109,3750710⟩
]

theorem screenA230300Block10752_10784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10752 screenA230300Boundary10784 screenA230300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10752 screenA230300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10784_10816 : List CellEndpoint := [
  ⟨3463058,3750663⟩,
  ⟨3463007,3750617⟩,
  ⟨3462956,3750570⟩,
  ⟨3462905,3750524⟩,
  ⟨3462854,3750477⟩,
  ⟨3462803,3750431⟩,
  ⟨3462752,3750384⟩,
  ⟨3462702,3750338⟩,
  ⟨3462651,3750291⟩,
  ⟨3462600,3750245⟩,
  ⟨3462549,3750199⟩,
  ⟨3462498,3750152⟩,
  ⟨3462447,3750106⟩,
  ⟨3462396,3750059⟩,
  ⟨3462346,3750013⟩,
  ⟨3462295,3749966⟩,
  ⟨3462244,3749920⟩,
  ⟨3462193,3749873⟩,
  ⟨3462142,3749827⟩,
  ⟨3462091,3749781⟩,
  ⟨3462040,3749734⟩,
  ⟨3461990,3749688⟩,
  ⟨3461939,3749641⟩,
  ⟨3461888,3749595⟩,
  ⟨3461837,3749548⟩,
  ⟨3461786,3749502⟩,
  ⟨3461736,3749456⟩,
  ⟨3461685,3749409⟩,
  ⟨3461634,3749363⟩,
  ⟨3461583,3749316⟩,
  ⟨3461532,3749270⟩,
  ⟨3461482,3749224⟩
]

theorem screenA230300Block10784_10816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10784 screenA230300Boundary10816 screenA230300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10784 screenA230300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10816_10848 : List CellEndpoint := [
  ⟨3461431,3749177⟩,
  ⟨3461380,3749131⟩,
  ⟨3461329,3749085⟩,
  ⟨3461278,3749038⟩,
  ⟨3461228,3748992⟩,
  ⟨3461177,3748946⟩,
  ⟨3461126,3748899⟩,
  ⟨3461075,3748853⟩,
  ⟨3461024,3748806⟩,
  ⟨3460974,3748760⟩,
  ⟨3460923,3748714⟩,
  ⟨3460872,3748667⟩,
  ⟨3460821,3748621⟩,
  ⟨3460771,3748575⟩,
  ⟨3460720,3748528⟩,
  ⟨3460669,3748482⟩,
  ⟨3460618,3748436⟩,
  ⟨3460568,3748389⟩,
  ⟨3460517,3748343⟩,
  ⟨3460466,3748297⟩,
  ⟨3460416,3748251⟩,
  ⟨3460365,3748204⟩,
  ⟨3460314,3748158⟩,
  ⟨3460263,3748112⟩,
  ⟨3460213,3748065⟩,
  ⟨3460162,3748019⟩,
  ⟨3460111,3747973⟩,
  ⟨3460061,3747927⟩,
  ⟨3460010,3747880⟩,
  ⟨3459959,3747834⟩,
  ⟨3459908,3747788⟩,
  ⟨3459858,3747741⟩
]

theorem screenA230300Block10816_10848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10816 screenA230300Boundary10848 screenA230300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10816 screenA230300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10848_10880 : List CellEndpoint := [
  ⟨3459807,3747695⟩,
  ⟨3459756,3747649⟩,
  ⟨3459706,3747603⟩,
  ⟨3459655,3747556⟩,
  ⟨3459604,3747510⟩,
  ⟨3459554,3747464⟩,
  ⟨3459503,3747418⟩,
  ⟨3459452,3747371⟩,
  ⟨3459402,3747325⟩,
  ⟨3459351,3747279⟩,
  ⟨3459301,3747233⟩,
  ⟨3459250,3747187⟩,
  ⟨3459199,3747140⟩,
  ⟨3459149,3747094⟩,
  ⟨3459098,3747048⟩,
  ⟨3459047,3747002⟩,
  ⟨3458997,3746956⟩,
  ⟨3458946,3746909⟩,
  ⟨3458896,3746863⟩,
  ⟨3458845,3746817⟩,
  ⟨3458794,3746771⟩,
  ⟨3458744,3746725⟩,
  ⟨3458693,3746678⟩,
  ⟨3458643,3746632⟩,
  ⟨3458592,3746586⟩,
  ⟨3458541,3746540⟩,
  ⟨3458491,3746494⟩,
  ⟨3458440,3746448⟩,
  ⟨3458390,3746401⟩,
  ⟨3458339,3746355⟩,
  ⟨3458288,3746309⟩,
  ⟨3458238,3746263⟩
]

theorem screenA230300Block10848_10880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10848 screenA230300Boundary10880 screenA230300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10848 screenA230300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10880_10912 : List CellEndpoint := [
  ⟨3458187,3746217⟩,
  ⟨3458137,3746171⟩,
  ⟨3458086,3746125⟩,
  ⟨3458036,3746078⟩,
  ⟨3457985,3746032⟩,
  ⟨3457935,3745986⟩,
  ⟨3457884,3745940⟩,
  ⟨3457834,3745894⟩,
  ⟨3457783,3745848⟩,
  ⟨3457732,3745802⟩,
  ⟨3457682,3745756⟩,
  ⟨3457631,3745710⟩,
  ⟨3457581,3745664⟩,
  ⟨3457530,3745617⟩,
  ⟨3457480,3745571⟩,
  ⟨3457429,3745525⟩,
  ⟨3457379,3745479⟩,
  ⟨3457328,3745433⟩,
  ⟨3457278,3745387⟩,
  ⟨3457227,3745341⟩,
  ⟨3457177,3745295⟩,
  ⟨3457127,3745249⟩,
  ⟨3457076,3745203⟩,
  ⟨3457026,3745157⟩,
  ⟨3456975,3745111⟩,
  ⟨3456925,3745065⟩,
  ⟨3456874,3745019⟩,
  ⟨3456824,3744973⟩,
  ⟨3456773,3744926⟩,
  ⟨3456723,3744880⟩,
  ⟨3456672,3744834⟩,
  ⟨3456622,3744788⟩
]

theorem screenA230300Block10880_10912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10880 screenA230300Boundary10912 screenA230300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10880 screenA230300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10912_10944 : List CellEndpoint := [
  ⟨3456572,3744742⟩,
  ⟨3456521,3744696⟩,
  ⟨3456471,3744650⟩,
  ⟨3456420,3744604⟩,
  ⟨3456370,3744558⟩,
  ⟨3456319,3744512⟩,
  ⟨3456269,3744466⟩,
  ⟨3456219,3744420⟩,
  ⟨3456168,3744374⟩,
  ⟨3456118,3744328⟩,
  ⟨3456067,3744282⟩,
  ⟨3456017,3744236⟩,
  ⟨3455967,3744190⟩,
  ⟨3455916,3744144⟩,
  ⟨3455866,3744099⟩,
  ⟨3455815,3744053⟩,
  ⟨3455765,3744007⟩,
  ⟨3455715,3743961⟩,
  ⟨3455664,3743915⟩,
  ⟨3455614,3743869⟩,
  ⟨3455564,3743823⟩,
  ⟨3455513,3743777⟩,
  ⟨3455463,3743731⟩,
  ⟨3455412,3743685⟩,
  ⟨3455362,3743639⟩,
  ⟨3455312,3743593⟩,
  ⟨3455261,3743547⟩,
  ⟨3455211,3743501⟩,
  ⟨3455161,3743455⟩,
  ⟨3455110,3743409⟩,
  ⟨3455060,3743364⟩,
  ⟨3455010,3743318⟩
]

theorem screenA230300Block10912_10944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10912 screenA230300Boundary10944 screenA230300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10912 screenA230300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10944_10976 : List CellEndpoint := [
  ⟨3454959,3743272⟩,
  ⟨3454909,3743226⟩,
  ⟨3454859,3743180⟩,
  ⟨3454808,3743134⟩,
  ⟨3454758,3743088⟩,
  ⟨3454708,3743042⟩,
  ⟨3454658,3742996⟩,
  ⟨3454607,3742951⟩,
  ⟨3454557,3742905⟩,
  ⟨3454507,3742859⟩,
  ⟨3454456,3742813⟩,
  ⟨3454406,3742767⟩,
  ⟨3454356,3742721⟩,
  ⟨3454305,3742675⟩,
  ⟨3454255,3742629⟩,
  ⟨3454205,3742584⟩,
  ⟨3454155,3742538⟩,
  ⟨3454104,3742492⟩,
  ⟨3454054,3742446⟩,
  ⟨3454004,3742400⟩,
  ⟨3453954,3742354⟩,
  ⟨3453903,3742309⟩,
  ⟨3453853,3742263⟩,
  ⟨3453803,3742217⟩,
  ⟨3453753,3742171⟩,
  ⟨3453702,3742125⟩,
  ⟨3453652,3742080⟩,
  ⟨3453602,3742034⟩,
  ⟨3453552,3741988⟩,
  ⟨3453501,3741942⟩,
  ⟨3453451,3741896⟩,
  ⟨3453401,3741851⟩
]

theorem screenA230300Block10944_10976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10944 screenA230300Boundary10976 screenA230300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10944 screenA230300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10976_11008 : List CellEndpoint := [
  ⟨3453351,3741805⟩,
  ⟨3453301,3741759⟩,
  ⟨3453250,3741713⟩,
  ⟨3453200,3741667⟩,
  ⟨3453150,3741622⟩,
  ⟨3453100,3741576⟩,
  ⟨3453050,3741530⟩,
  ⟨3452999,3741484⟩,
  ⟨3452949,3741439⟩,
  ⟨3452899,3741393⟩,
  ⟨3452849,3741347⟩,
  ⟨3452799,3741301⟩,
  ⟨3452749,3741256⟩,
  ⟨3452698,3741210⟩,
  ⟨3452648,3741164⟩,
  ⟨3452598,3741118⟩,
  ⟨3452548,3741073⟩,
  ⟨3452498,3741027⟩,
  ⟨3452448,3740981⟩,
  ⟨3452397,3740936⟩,
  ⟨3452347,3740890⟩,
  ⟨3452297,3740844⟩,
  ⟨3452247,3740798⟩,
  ⟨3452197,3740753⟩,
  ⟨3452147,3740707⟩,
  ⟨3452097,3740661⟩,
  ⟨3452047,3740616⟩,
  ⟨3451996,3740570⟩,
  ⟨3451946,3740524⟩,
  ⟨3451896,3740479⟩,
  ⟨3451846,3740433⟩,
  ⟨3451796,3740387⟩
]

theorem screenA230300Block10976_11008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10976 screenA230300Boundary11008 screenA230300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10976 screenA230300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11008_11040 : List CellEndpoint := [
  ⟨3451746,3740342⟩,
  ⟨3451696,3740296⟩,
  ⟨3451646,3740250⟩,
  ⟨3451596,3740205⟩,
  ⟨3451546,3740159⟩,
  ⟨3451496,3740113⟩,
  ⟨3451445,3740068⟩,
  ⟨3451395,3740022⟩,
  ⟨3451345,3739976⟩,
  ⟨3451295,3739931⟩,
  ⟨3451245,3739885⟩,
  ⟨3451195,3739840⟩,
  ⟨3451145,3739794⟩,
  ⟨3451095,3739748⟩,
  ⟨3451045,3739703⟩,
  ⟨3450995,3739657⟩,
  ⟨3450945,3739611⟩,
  ⟨3450895,3739566⟩,
  ⟨3450845,3739520⟩,
  ⟨3450795,3739475⟩,
  ⟨3450745,3739429⟩,
  ⟨3450695,3739384⟩,
  ⟨3450645,3739338⟩,
  ⟨3450595,3739292⟩,
  ⟨3450545,3739247⟩,
  ⟨3450495,3739201⟩,
  ⟨3450445,3739156⟩,
  ⟨3450395,3739110⟩,
  ⟨3450345,3739064⟩,
  ⟨3450295,3739019⟩,
  ⟨3450245,3738973⟩,
  ⟨3450195,3738928⟩
]

theorem screenA230300Block11008_11040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11008 screenA230300Boundary11040 screenA230300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11008 screenA230300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11040_11072 : List CellEndpoint := [
  ⟨3450145,3738882⟩,
  ⟨3450095,3738837⟩,
  ⟨3450045,3738791⟩,
  ⟨3449995,3738746⟩,
  ⟨3449945,3738700⟩,
  ⟨3449895,3738655⟩,
  ⟨3449845,3738609⟩,
  ⟨3449795,3738564⟩,
  ⟨3449745,3738518⟩,
  ⟨3449695,3738472⟩,
  ⟨3449645,3738427⟩,
  ⟨3449595,3738381⟩,
  ⟨3449546,3738336⟩,
  ⟨3449496,3738290⟩,
  ⟨3449446,3738245⟩,
  ⟨3449396,3738199⟩,
  ⟨3449346,3738154⟩,
  ⟨3449296,3738108⟩,
  ⟨3449246,3738063⟩,
  ⟨3449196,3738017⟩,
  ⟨3449146,3737972⟩,
  ⟨3449096,3737927⟩,
  ⟨3449046,3737881⟩,
  ⟨3448997,3737836⟩,
  ⟨3448947,3737790⟩,
  ⟨3448897,3737745⟩,
  ⟨3448847,3737699⟩,
  ⟨3448797,3737654⟩,
  ⟨3448747,3737608⟩,
  ⟨3448697,3737563⟩,
  ⟨3448647,3737517⟩,
  ⟨3448598,3737472⟩
]

theorem screenA230300Block11040_11072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11040 screenA230300Boundary11072 screenA230300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11040 screenA230300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11072_11104 : List CellEndpoint := [
  ⟨3448548,3737427⟩,
  ⟨3448498,3737381⟩,
  ⟨3448448,3737336⟩,
  ⟨3448398,3737290⟩,
  ⟨3448348,3737245⟩,
  ⟨3448298,3737199⟩,
  ⟨3448249,3737154⟩,
  ⟨3448199,3737109⟩,
  ⟨3448149,3737063⟩,
  ⟨3448099,3737018⟩,
  ⟨3448049,3736972⟩,
  ⟨3447999,3736927⟩,
  ⟨3447950,3736882⟩,
  ⟨3447900,3736836⟩,
  ⟨3447850,3736791⟩,
  ⟨3447800,3736745⟩,
  ⟨3447750,3736700⟩,
  ⟨3447700,3736655⟩,
  ⟨3447651,3736609⟩,
  ⟨3447601,3736564⟩,
  ⟨3447551,3736519⟩,
  ⟨3447501,3736473⟩,
  ⟨3447451,3736428⟩,
  ⟨3447402,3736383⟩,
  ⟨3447352,3736337⟩,
  ⟨3447302,3736292⟩,
  ⟨3447252,3736247⟩,
  ⟨3447203,3736201⟩,
  ⟨3447153,3736156⟩,
  ⟨3447103,3736111⟩,
  ⟨3447053,3736065⟩,
  ⟨3447003,3736020⟩
]

theorem screenA230300Block11072_11104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11072 screenA230300Boundary11104 screenA230300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11072 screenA230300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11104_11136 : List CellEndpoint := [
  ⟨3446954,3735975⟩,
  ⟨3446904,3735929⟩,
  ⟨3446854,3735884⟩,
  ⟨3446804,3735839⟩,
  ⟨3446755,3735793⟩,
  ⟨3446705,3735748⟩,
  ⟨3446655,3735703⟩,
  ⟨3446606,3735657⟩,
  ⟨3446556,3735612⟩,
  ⟨3446506,3735567⟩,
  ⟨3446456,3735522⟩,
  ⟨3446407,3735476⟩,
  ⟨3446357,3735431⟩,
  ⟨3446307,3735386⟩,
  ⟨3446258,3735340⟩,
  ⟨3446208,3735295⟩,
  ⟨3446158,3735250⟩,
  ⟨3446108,3735205⟩,
  ⟨3446059,3735159⟩,
  ⟨3446009,3735114⟩,
  ⟨3445959,3735069⟩,
  ⟨3445910,3735024⟩,
  ⟨3445860,3734978⟩,
  ⟨3445810,3734933⟩,
  ⟨3445761,3734888⟩,
  ⟨3445711,3734843⟩,
  ⟨3445661,3734798⟩,
  ⟨3445612,3734752⟩,
  ⟨3445562,3734707⟩,
  ⟨3445512,3734662⟩,
  ⟨3445463,3734617⟩,
  ⟨3445413,3734571⟩
]

theorem screenA230300Block11104_11136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11104 screenA230300Boundary11136 screenA230300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11104 screenA230300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11136_11168 : List CellEndpoint := [
  ⟨3445363,3734526⟩,
  ⟨3445314,3734481⟩,
  ⟨3445264,3734436⟩,
  ⟨3445215,3734391⟩,
  ⟨3445165,3734345⟩,
  ⟨3445115,3734300⟩,
  ⟨3445066,3734255⟩,
  ⟨3445016,3734210⟩,
  ⟨3444966,3734165⟩,
  ⟨3444917,3734120⟩,
  ⟨3444867,3734074⟩,
  ⟨3444818,3734029⟩,
  ⟨3444768,3733984⟩,
  ⟨3444718,3733939⟩,
  ⟨3444669,3733894⟩,
  ⟨3444619,3733849⟩,
  ⟨3444570,3733803⟩,
  ⟨3444520,3733758⟩,
  ⟨3444471,3733713⟩,
  ⟨3444421,3733668⟩,
  ⟨3444371,3733623⟩,
  ⟨3444322,3733578⟩,
  ⟨3444272,3733533⟩,
  ⟨3444223,3733488⟩,
  ⟨3444173,3733442⟩,
  ⟨3444124,3733397⟩,
  ⟨3444074,3733352⟩,
  ⟨3444025,3733307⟩,
  ⟨3443975,3733262⟩,
  ⟨3443925,3733217⟩,
  ⟨3443876,3733172⟩,
  ⟨3443826,3733127⟩
]

theorem screenA230300Block11136_11168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11136 screenA230300Boundary11168 screenA230300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11136 screenA230300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11168_11200 : List CellEndpoint := [
  ⟨3443777,3733082⟩,
  ⟨3443727,3733037⟩,
  ⟨3443678,3732991⟩,
  ⟨3443628,3732946⟩,
  ⟨3443579,3732901⟩,
  ⟨3443529,3732856⟩,
  ⟨3443480,3732811⟩,
  ⟨3443430,3732766⟩,
  ⟨3443381,3732721⟩,
  ⟨3443331,3732676⟩,
  ⟨3443282,3732631⟩,
  ⟨3443232,3732586⟩,
  ⟨3443183,3732541⟩,
  ⟨3443133,3732496⟩,
  ⟨3443084,3732451⟩,
  ⟨3443034,3732406⟩,
  ⟨3442985,3732361⟩,
  ⟨3442936,3732316⟩,
  ⟨3442886,3732271⟩,
  ⟨3442837,3732226⟩,
  ⟨3442787,3732181⟩,
  ⟨3442738,3732136⟩,
  ⟨3442688,3732091⟩,
  ⟨3442639,3732046⟩,
  ⟨3442589,3732001⟩,
  ⟨3442540,3731956⟩,
  ⟨3442491,3731911⟩,
  ⟨3442441,3731866⟩,
  ⟨3442392,3731821⟩,
  ⟨3442342,3731776⟩,
  ⟨3442293,3731731⟩,
  ⟨3442243,3731686⟩
]

theorem screenA230300Block11168_11200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11168 screenA230300Boundary11200 screenA230300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11168 screenA230300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11200_11232 : List CellEndpoint := [
  ⟨3442194,3731641⟩,
  ⟨3442145,3731596⟩,
  ⟨3442095,3731551⟩,
  ⟨3442046,3731506⟩,
  ⟨3441996,3731461⟩,
  ⟨3441947,3731416⟩,
  ⟨3441898,3731371⟩,
  ⟨3441848,3731326⟩,
  ⟨3441799,3731281⟩,
  ⟨3441749,3731236⟩,
  ⟨3441700,3731191⟩,
  ⟨3441651,3731146⟩,
  ⟨3441601,3731101⟩,
  ⟨3441552,3731056⟩,
  ⟨3441503,3731011⟩,
  ⟨3441453,3730966⟩,
  ⟨3441404,3730921⟩,
  ⟨3441354,3730877⟩,
  ⟨3441305,3730832⟩,
  ⟨3441256,3730787⟩,
  ⟨3441206,3730742⟩,
  ⟨3441157,3730697⟩,
  ⟨3441108,3730652⟩,
  ⟨3441058,3730607⟩,
  ⟨3441009,3730562⟩,
  ⟨3440960,3730517⟩,
  ⟨3440910,3730472⟩,
  ⟨3440861,3730428⟩,
  ⟨3440812,3730383⟩,
  ⟨3440762,3730338⟩,
  ⟨3440713,3730293⟩,
  ⟨3440664,3730248⟩
]

theorem screenA230300Block11200_11232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11200 screenA230300Boundary11232 screenA230300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11200 screenA230300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11232_11264 : List CellEndpoint := [
  ⟨3440615,3730203⟩,
  ⟨3440565,3730158⟩,
  ⟨3440516,3730113⟩,
  ⟨3440467,3730069⟩,
  ⟨3440417,3730024⟩,
  ⟨3440368,3729979⟩,
  ⟨3440319,3729934⟩,
  ⟨3440269,3729889⟩,
  ⟨3440220,3729844⟩,
  ⟨3440171,3729800⟩,
  ⟨3440122,3729755⟩,
  ⟨3440072,3729710⟩,
  ⟨3440023,3729665⟩,
  ⟨3439974,3729620⟩,
  ⟨3439925,3729575⟩,
  ⟨3439875,3729531⟩,
  ⟨3439826,3729486⟩,
  ⟨3439777,3729441⟩,
  ⟨3439728,3729396⟩,
  ⟨3439678,3729351⟩,
  ⟨3439629,3729307⟩,
  ⟨3439580,3729262⟩,
  ⟨3439531,3729217⟩,
  ⟨3439481,3729172⟩,
  ⟨3439432,3729128⟩,
  ⟨3439383,3729083⟩,
  ⟨3439334,3729038⟩,
  ⟨3439284,3728993⟩,
  ⟨3439235,3728948⟩,
  ⟨3439186,3728904⟩,
  ⟨3439137,3728859⟩,
  ⟨3439088,3728814⟩
]

theorem screenA230300Block11232_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11232 screenA230300Boundary11264 screenA230300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11232 screenA230300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10752_10816 : List CellEndpoint := screenA230300Rows10752_10784++screenA230300Rows10784_10816
theorem screenA230300Block10752_10816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10752 screenA230300Boundary10816 screenA230300Rows10752_10816 :=
  screenA230300Block10752_10784.append screenA230300Block10784_10816

def screenA230300Rows10816_10880 : List CellEndpoint := screenA230300Rows10816_10848++screenA230300Rows10848_10880
theorem screenA230300Block10816_10880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10816 screenA230300Boundary10880 screenA230300Rows10816_10880 :=
  screenA230300Block10816_10848.append screenA230300Block10848_10880

def screenA230300Rows10752_10880 : List CellEndpoint := screenA230300Rows10752_10816++screenA230300Rows10816_10880
theorem screenA230300Block10752_10880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10752 screenA230300Boundary10880 screenA230300Rows10752_10880 :=
  screenA230300Block10752_10816.append screenA230300Block10816_10880

def screenA230300Rows10880_10944 : List CellEndpoint := screenA230300Rows10880_10912++screenA230300Rows10912_10944
theorem screenA230300Block10880_10944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10880 screenA230300Boundary10944 screenA230300Rows10880_10944 :=
  screenA230300Block10880_10912.append screenA230300Block10912_10944

def screenA230300Rows10944_11008 : List CellEndpoint := screenA230300Rows10944_10976++screenA230300Rows10976_11008
theorem screenA230300Block10944_11008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10944 screenA230300Boundary11008 screenA230300Rows10944_11008 :=
  screenA230300Block10944_10976.append screenA230300Block10976_11008

def screenA230300Rows10880_11008 : List CellEndpoint := screenA230300Rows10880_10944++screenA230300Rows10944_11008
theorem screenA230300Block10880_11008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10880 screenA230300Boundary11008 screenA230300Rows10880_11008 :=
  screenA230300Block10880_10944.append screenA230300Block10944_11008

def screenA230300Rows10752_11008 : List CellEndpoint := screenA230300Rows10752_10880++screenA230300Rows10880_11008
theorem screenA230300Block10752_11008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10752 screenA230300Boundary11008 screenA230300Rows10752_11008 :=
  screenA230300Block10752_10880.append screenA230300Block10880_11008

def screenA230300Rows11008_11072 : List CellEndpoint := screenA230300Rows11008_11040++screenA230300Rows11040_11072
theorem screenA230300Block11008_11072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11008 screenA230300Boundary11072 screenA230300Rows11008_11072 :=
  screenA230300Block11008_11040.append screenA230300Block11040_11072

def screenA230300Rows11072_11136 : List CellEndpoint := screenA230300Rows11072_11104++screenA230300Rows11104_11136
theorem screenA230300Block11072_11136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11072 screenA230300Boundary11136 screenA230300Rows11072_11136 :=
  screenA230300Block11072_11104.append screenA230300Block11104_11136

def screenA230300Rows11008_11136 : List CellEndpoint := screenA230300Rows11008_11072++screenA230300Rows11072_11136
theorem screenA230300Block11008_11136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11008 screenA230300Boundary11136 screenA230300Rows11008_11136 :=
  screenA230300Block11008_11072.append screenA230300Block11072_11136

def screenA230300Rows11136_11200 : List CellEndpoint := screenA230300Rows11136_11168++screenA230300Rows11168_11200
theorem screenA230300Block11136_11200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11136 screenA230300Boundary11200 screenA230300Rows11136_11200 :=
  screenA230300Block11136_11168.append screenA230300Block11168_11200

def screenA230300Rows11200_11264 : List CellEndpoint := screenA230300Rows11200_11232++screenA230300Rows11232_11264
theorem screenA230300Block11200_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11200 screenA230300Boundary11264 screenA230300Rows11200_11264 :=
  screenA230300Block11200_11232.append screenA230300Block11232_11264

def screenA230300Rows11136_11264 : List CellEndpoint := screenA230300Rows11136_11200++screenA230300Rows11200_11264
theorem screenA230300Block11136_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11136 screenA230300Boundary11264 screenA230300Rows11136_11264 :=
  screenA230300Block11136_11200.append screenA230300Block11200_11264

def screenA230300Rows11008_11264 : List CellEndpoint := screenA230300Rows11008_11136++screenA230300Rows11136_11264
theorem screenA230300Block11008_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11008 screenA230300Boundary11264 screenA230300Rows11008_11264 :=
  screenA230300Block11008_11136.append screenA230300Block11136_11264

def screenA230300Rows10752_11264 : List CellEndpoint := screenA230300Rows10752_11008++screenA230300Rows11008_11264
theorem screenA230300Block10752_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10752 screenA230300Boundary11264 screenA230300Rows10752_11264 :=
  screenA230300Block10752_11008.append screenA230300Block11008_11264

end V8.RealModel.ScreenGrid
