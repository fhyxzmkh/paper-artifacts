import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows08192_08224 : List CellEndpoint := [
  ⟨3676221,3948129⟩,
  ⟨3676158,3948070⟩,
  ⟨3676095,3948012⟩,
  ⟨3676033,3947953⟩,
  ⟨3675970,3947895⟩,
  ⟨3675908,3947836⟩,
  ⟨3675845,3947778⟩,
  ⟨3675782,3947720⟩,
  ⟨3675720,3947661⟩,
  ⟨3675657,3947603⟩,
  ⟨3675595,3947544⟩,
  ⟨3675532,3947486⟩,
  ⟨3675470,3947428⟩,
  ⟨3675407,3947369⟩,
  ⟨3675345,3947311⟩,
  ⟨3675282,3947252⟩,
  ⟨3675220,3947194⟩,
  ⟨3675157,3947136⟩,
  ⟨3675095,3947077⟩,
  ⟨3675032,3947019⟩,
  ⟨3674970,3946961⟩,
  ⟨3674907,3946902⟩,
  ⟨3674845,3946844⟩,
  ⟨3674782,3946786⟩,
  ⟨3674720,3946727⟩,
  ⟨3674657,3946669⟩,
  ⟨3674595,3946611⟩,
  ⟨3674532,3946553⟩,
  ⟨3674470,3946494⟩,
  ⟨3674407,3946436⟩,
  ⟨3674345,3946378⟩,
  ⟨3674283,3946319⟩
]

theorem screenA294200Block08192_08224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary08224 screenA294200Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8192 screenA294200Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08224_08256 : List CellEndpoint := [
  ⟨3674220,3946261⟩,
  ⟨3674158,3946203⟩,
  ⟨3674095,3946145⟩,
  ⟨3674033,3946086⟩,
  ⟨3673971,3946028⟩,
  ⟨3673908,3945970⟩,
  ⟨3673846,3945912⟩,
  ⟨3673783,3945854⟩,
  ⟨3673721,3945795⟩,
  ⟨3673659,3945737⟩,
  ⟨3673596,3945679⟩,
  ⟨3673534,3945621⟩,
  ⟨3673472,3945563⟩,
  ⟨3673409,3945504⟩,
  ⟨3673347,3945446⟩,
  ⟨3673285,3945388⟩,
  ⟨3673222,3945330⟩,
  ⟨3673160,3945272⟩,
  ⟨3673098,3945214⟩,
  ⟨3673036,3945155⟩,
  ⟨3672973,3945097⟩,
  ⟨3672911,3945039⟩,
  ⟨3672849,3944981⟩,
  ⟨3672786,3944923⟩,
  ⟨3672724,3944865⟩,
  ⟨3672662,3944807⟩,
  ⟨3672600,3944749⟩,
  ⟨3672537,3944691⟩,
  ⟨3672475,3944632⟩,
  ⟨3672413,3944574⟩,
  ⟨3672351,3944516⟩,
  ⟨3672289,3944458⟩
]

theorem screenA294200Block08224_08256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08224 screenA294200Boundary08256 screenA294200Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8224 screenA294200Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08256_08288 : List CellEndpoint := [
  ⟨3672226,3944400⟩,
  ⟨3672164,3944342⟩,
  ⟨3672102,3944284⟩,
  ⟨3672040,3944226⟩,
  ⟨3671978,3944168⟩,
  ⟨3671915,3944110⟩,
  ⟨3671853,3944052⟩,
  ⟨3671791,3943994⟩,
  ⟨3671729,3943936⟩,
  ⟨3671667,3943878⟩,
  ⟨3671605,3943820⟩,
  ⟨3671543,3943762⟩,
  ⟨3671480,3943704⟩,
  ⟨3671418,3943646⟩,
  ⟨3671356,3943588⟩,
  ⟨3671294,3943530⟩,
  ⟨3671232,3943472⟩,
  ⟨3671170,3943414⟩,
  ⟨3671108,3943356⟩,
  ⟨3671046,3943298⟩,
  ⟨3670984,3943240⟩,
  ⟨3670921,3943182⟩,
  ⟨3670859,3943124⟩,
  ⟨3670797,3943067⟩,
  ⟨3670735,3943009⟩,
  ⟨3670673,3942951⟩,
  ⟨3670611,3942893⟩,
  ⟨3670549,3942835⟩,
  ⟨3670487,3942777⟩,
  ⟨3670425,3942719⟩,
  ⟨3670363,3942661⟩,
  ⟨3670301,3942603⟩
]

theorem screenA294200Block08256_08288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08256 screenA294200Boundary08288 screenA294200Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8256 screenA294200Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08288_08320 : List CellEndpoint := [
  ⟨3670239,3942546⟩,
  ⟨3670177,3942488⟩,
  ⟨3670115,3942430⟩,
  ⟨3670053,3942372⟩,
  ⟨3669991,3942314⟩,
  ⟨3669929,3942256⟩,
  ⟨3669867,3942199⟩,
  ⟨3669805,3942141⟩,
  ⟨3669743,3942083⟩,
  ⟨3669681,3942025⟩,
  ⟨3669619,3941967⟩,
  ⟨3669557,3941910⟩,
  ⟨3669495,3941852⟩,
  ⟨3669434,3941794⟩,
  ⟨3669372,3941736⟩,
  ⟨3669310,3941678⟩,
  ⟨3669248,3941621⟩,
  ⟨3669186,3941563⟩,
  ⟨3669124,3941505⟩,
  ⟨3669062,3941447⟩,
  ⟨3669000,3941390⟩,
  ⟨3668938,3941332⟩,
  ⟨3668877,3941274⟩,
  ⟨3668815,3941216⟩,
  ⟨3668753,3941159⟩,
  ⟨3668691,3941101⟩,
  ⟨3668629,3941043⟩,
  ⟨3668567,3940986⟩,
  ⟨3668505,3940928⟩,
  ⟨3668444,3940870⟩,
  ⟨3668382,3940813⟩,
  ⟨3668320,3940755⟩
]

theorem screenA294200Block08288_08320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08288 screenA294200Boundary08320 screenA294200Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8288 screenA294200Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08320_08352 : List CellEndpoint := [
  ⟨3668258,3940697⟩,
  ⟨3668196,3940640⟩,
  ⟨3668135,3940582⟩,
  ⟨3668073,3940524⟩,
  ⟨3668011,3940467⟩,
  ⟨3667949,3940409⟩,
  ⟨3667888,3940351⟩,
  ⟨3667826,3940294⟩,
  ⟨3667764,3940236⟩,
  ⟨3667702,3940179⟩,
  ⟨3667641,3940121⟩,
  ⟨3667579,3940063⟩,
  ⟨3667517,3940006⟩,
  ⟨3667455,3939948⟩,
  ⟨3667394,3939891⟩,
  ⟨3667332,3939833⟩,
  ⟨3667270,3939776⟩,
  ⟨3667209,3939718⟩,
  ⟨3667147,3939660⟩,
  ⟨3667085,3939603⟩,
  ⟨3667024,3939545⟩,
  ⟨3666962,3939488⟩,
  ⟨3666900,3939430⟩,
  ⟨3666839,3939373⟩,
  ⟨3666777,3939315⟩,
  ⟨3666715,3939258⟩,
  ⟨3666654,3939200⟩,
  ⟨3666592,3939143⟩,
  ⟨3666530,3939085⟩,
  ⟨3666469,3939028⟩,
  ⟨3666407,3938970⟩,
  ⟨3666346,3938913⟩
]

theorem screenA294200Block08320_08352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08320 screenA294200Boundary08352 screenA294200Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8320 screenA294200Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08352_08384 : List CellEndpoint := [
  ⟨3666284,3938855⟩,
  ⟨3666222,3938798⟩,
  ⟨3666161,3938740⟩,
  ⟨3666099,3938683⟩,
  ⟨3666038,3938626⟩,
  ⟨3665976,3938568⟩,
  ⟨3665914,3938511⟩,
  ⟨3665853,3938453⟩,
  ⟨3665791,3938396⟩,
  ⟨3665730,3938338⟩,
  ⟨3665668,3938281⟩,
  ⟨3665607,3938224⟩,
  ⟨3665545,3938166⟩,
  ⟨3665484,3938109⟩,
  ⟨3665422,3938052⟩,
  ⟨3665361,3937994⟩,
  ⟨3665299,3937937⟩,
  ⟨3665238,3937879⟩,
  ⟨3665176,3937822⟩,
  ⟨3665115,3937765⟩,
  ⟨3665053,3937707⟩,
  ⟨3664992,3937650⟩,
  ⟨3664930,3937593⟩,
  ⟨3664869,3937535⟩,
  ⟨3664807,3937478⟩,
  ⟨3664746,3937421⟩,
  ⟨3664684,3937363⟩,
  ⟨3664623,3937306⟩,
  ⟨3664562,3937249⟩,
  ⟨3664500,3937192⟩,
  ⟨3664439,3937134⟩,
  ⟨3664377,3937077⟩
]

theorem screenA294200Block08352_08384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08352 screenA294200Boundary08384 screenA294200Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8352 screenA294200Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08384_08416 : List CellEndpoint := [
  ⟨3664316,3937020⟩,
  ⟨3664255,3936962⟩,
  ⟨3664193,3936905⟩,
  ⟨3664132,3936848⟩,
  ⟨3664070,3936791⟩,
  ⟨3664009,3936733⟩,
  ⟨3663948,3936676⟩,
  ⟨3663886,3936619⟩,
  ⟨3663825,3936562⟩,
  ⟨3663764,3936505⟩,
  ⟨3663702,3936447⟩,
  ⟨3663641,3936390⟩,
  ⟨3663580,3936333⟩,
  ⟨3663518,3936276⟩,
  ⟨3663457,3936219⟩,
  ⟨3663396,3936161⟩,
  ⟨3663334,3936104⟩,
  ⟨3663273,3936047⟩,
  ⟨3663212,3935990⟩,
  ⟨3663150,3935933⟩,
  ⟨3663089,3935876⟩,
  ⟨3663028,3935818⟩,
  ⟨3662967,3935761⟩,
  ⟨3662905,3935704⟩,
  ⟨3662844,3935647⟩,
  ⟨3662783,3935590⟩,
  ⟨3662722,3935533⟩,
  ⟨3662660,3935476⟩,
  ⟨3662599,3935419⟩,
  ⟨3662538,3935362⟩,
  ⟨3662477,3935304⟩,
  ⟨3662415,3935247⟩
]

theorem screenA294200Block08384_08416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08384 screenA294200Boundary08416 screenA294200Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8384 screenA294200Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08416_08448 : List CellEndpoint := [
  ⟨3662354,3935190⟩,
  ⟨3662293,3935133⟩,
  ⟨3662232,3935076⟩,
  ⟨3662171,3935019⟩,
  ⟨3662109,3934962⟩,
  ⟨3662048,3934905⟩,
  ⟨3661987,3934848⟩,
  ⟨3661926,3934791⟩,
  ⟨3661865,3934734⟩,
  ⟨3661804,3934677⟩,
  ⟨3661742,3934620⟩,
  ⟨3661681,3934563⟩,
  ⟨3661620,3934506⟩,
  ⟨3661559,3934449⟩,
  ⟨3661498,3934392⟩,
  ⟨3661437,3934335⟩,
  ⟨3661376,3934278⟩,
  ⟨3661315,3934221⟩,
  ⟨3661254,3934164⟩,
  ⟨3661192,3934107⟩,
  ⟨3661131,3934050⟩,
  ⟨3661070,3933993⟩,
  ⟨3661009,3933936⟩,
  ⟨3660948,3933879⟩,
  ⟨3660887,3933822⟩,
  ⟨3660826,3933765⟩,
  ⟨3660765,3933708⟩,
  ⟨3660704,3933652⟩,
  ⟨3660643,3933595⟩,
  ⟨3660582,3933538⟩,
  ⟨3660521,3933481⟩,
  ⟨3660460,3933424⟩
]

theorem screenA294200Block08416_08448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08416 screenA294200Boundary08448 screenA294200Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8416 screenA294200Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08448_08480 : List CellEndpoint := [
  ⟨3660399,3933367⟩,
  ⟨3660338,3933310⟩,
  ⟨3660277,3933253⟩,
  ⟨3660216,3933196⟩,
  ⟨3660155,3933140⟩,
  ⟨3660094,3933083⟩,
  ⟨3660033,3933026⟩,
  ⟨3659972,3932969⟩,
  ⟨3659911,3932912⟩,
  ⟨3659850,3932855⟩,
  ⟨3659789,3932799⟩,
  ⟨3659728,3932742⟩,
  ⟨3659667,3932685⟩,
  ⟨3659606,3932628⟩,
  ⟨3659545,3932571⟩,
  ⟨3659484,3932515⟩,
  ⟨3659424,3932458⟩,
  ⟨3659363,3932401⟩,
  ⟨3659302,3932344⟩,
  ⟨3659241,3932287⟩,
  ⟨3659180,3932231⟩,
  ⟨3659119,3932174⟩,
  ⟨3659058,3932117⟩,
  ⟨3658997,3932060⟩,
  ⟨3658936,3932004⟩,
  ⟨3658876,3931947⟩,
  ⟨3658815,3931890⟩,
  ⟨3658754,3931833⟩,
  ⟨3658693,3931777⟩,
  ⟨3658632,3931720⟩,
  ⟨3658571,3931663⟩,
  ⟨3658511,3931607⟩
]

theorem screenA294200Block08448_08480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08448 screenA294200Boundary08480 screenA294200Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8448 screenA294200Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08480_08512 : List CellEndpoint := [
  ⟨3658450,3931550⟩,
  ⟨3658389,3931493⟩,
  ⟨3658328,3931437⟩,
  ⟨3658267,3931380⟩,
  ⟨3658207,3931323⟩,
  ⟨3658146,3931267⟩,
  ⟨3658085,3931210⟩,
  ⟨3658024,3931153⟩,
  ⟨3657963,3931097⟩,
  ⟨3657903,3931040⟩,
  ⟨3657842,3930983⟩,
  ⟨3657781,3930927⟩,
  ⟨3657720,3930870⟩,
  ⟨3657660,3930814⟩,
  ⟨3657599,3930757⟩,
  ⟨3657538,3930700⟩,
  ⟨3657478,3930644⟩,
  ⟨3657417,3930587⟩,
  ⟨3657356,3930531⟩,
  ⟨3657295,3930474⟩,
  ⟨3657235,3930417⟩,
  ⟨3657174,3930361⟩,
  ⟨3657113,3930304⟩,
  ⟨3657053,3930248⟩,
  ⟨3656992,3930191⟩,
  ⟨3656931,3930135⟩,
  ⟨3656871,3930078⟩,
  ⟨3656810,3930022⟩,
  ⟨3656749,3929965⟩,
  ⟨3656689,3929908⟩,
  ⟨3656628,3929852⟩,
  ⟨3656567,3929795⟩
]

theorem screenA294200Block08480_08512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08480 screenA294200Boundary08512 screenA294200Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8480 screenA294200Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08512_08544 : List CellEndpoint := [
  ⟨3656507,3929739⟩,
  ⟨3656446,3929682⟩,
  ⟨3656386,3929626⟩,
  ⟨3656325,3929569⟩,
  ⟨3656264,3929513⟩,
  ⟨3656204,3929457⟩,
  ⟨3656143,3929400⟩,
  ⟨3656083,3929344⟩,
  ⟨3656022,3929287⟩,
  ⟨3655961,3929231⟩,
  ⟨3655901,3929174⟩,
  ⟨3655840,3929118⟩,
  ⟨3655780,3929061⟩,
  ⟨3655719,3929005⟩,
  ⟨3655659,3928949⟩,
  ⟨3655598,3928892⟩,
  ⟨3655538,3928836⟩,
  ⟨3655477,3928779⟩,
  ⟨3655417,3928723⟩,
  ⟨3655356,3928667⟩,
  ⟨3655296,3928610⟩,
  ⟨3655235,3928554⟩,
  ⟨3655175,3928497⟩,
  ⟨3655114,3928441⟩,
  ⟨3655054,3928385⟩,
  ⟨3654993,3928328⟩,
  ⟨3654933,3928272⟩,
  ⟨3654872,3928216⟩,
  ⟨3654812,3928159⟩,
  ⟨3654751,3928103⟩,
  ⟨3654691,3928047⟩,
  ⟨3654630,3927990⟩
]

theorem screenA294200Block08512_08544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08512 screenA294200Boundary08544 screenA294200Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8512 screenA294200Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08544_08576 : List CellEndpoint := [
  ⟨3654570,3927934⟩,
  ⟨3654510,3927878⟩,
  ⟨3654449,3927821⟩,
  ⟨3654389,3927765⟩,
  ⟨3654328,3927709⟩,
  ⟨3654268,3927653⟩,
  ⟨3654207,3927596⟩,
  ⟨3654147,3927540⟩,
  ⟨3654087,3927484⟩,
  ⟨3654026,3927427⟩,
  ⟨3653966,3927371⟩,
  ⟨3653906,3927315⟩,
  ⟨3653845,3927259⟩,
  ⟨3653785,3927202⟩,
  ⟨3653725,3927146⟩,
  ⟨3653664,3927090⟩,
  ⟨3653604,3927034⟩,
  ⟨3653544,3926978⟩,
  ⟨3653483,3926921⟩,
  ⟨3653423,3926865⟩,
  ⟨3653363,3926809⟩,
  ⟨3653302,3926753⟩,
  ⟨3653242,3926697⟩,
  ⟨3653182,3926640⟩,
  ⟨3653121,3926584⟩,
  ⟨3653061,3926528⟩,
  ⟨3653001,3926472⟩,
  ⟨3652941,3926416⟩,
  ⟨3652880,3926360⟩,
  ⟨3652820,3926303⟩,
  ⟨3652760,3926247⟩,
  ⟨3652700,3926191⟩
]

theorem screenA294200Block08544_08576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08544 screenA294200Boundary08576 screenA294200Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8544 screenA294200Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08576_08608 : List CellEndpoint := [
  ⟨3652639,3926135⟩,
  ⟨3652579,3926079⟩,
  ⟨3652519,3926023⟩,
  ⟨3652459,3925967⟩,
  ⟨3652398,3925911⟩,
  ⟨3652338,3925854⟩,
  ⟨3652278,3925798⟩,
  ⟨3652218,3925742⟩,
  ⟨3652158,3925686⟩,
  ⟨3652097,3925630⟩,
  ⟨3652037,3925574⟩,
  ⟨3651977,3925518⟩,
  ⟨3651917,3925462⟩,
  ⟨3651857,3925406⟩,
  ⟨3651797,3925350⟩,
  ⟨3651736,3925294⟩,
  ⟨3651676,3925238⟩,
  ⟨3651616,3925182⟩,
  ⟨3651556,3925126⟩,
  ⟨3651496,3925070⟩,
  ⟨3651436,3925014⟩,
  ⟨3651376,3924958⟩,
  ⟨3651316,3924902⟩,
  ⟨3651255,3924846⟩,
  ⟨3651195,3924790⟩,
  ⟨3651135,3924734⟩,
  ⟨3651075,3924678⟩,
  ⟨3651015,3924622⟩,
  ⟨3650955,3924566⟩,
  ⟨3650895,3924510⟩,
  ⟨3650835,3924454⟩,
  ⟨3650775,3924398⟩
]

theorem screenA294200Block08576_08608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08576 screenA294200Boundary08608 screenA294200Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8576 screenA294200Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08608_08640 : List CellEndpoint := [
  ⟨3650715,3924342⟩,
  ⟨3650655,3924286⟩,
  ⟨3650595,3924230⟩,
  ⟨3650535,3924174⟩,
  ⟨3650474,3924118⟩,
  ⟨3650414,3924062⟩,
  ⟨3650354,3924007⟩,
  ⟨3650294,3923951⟩,
  ⟨3650234,3923895⟩,
  ⟨3650174,3923839⟩,
  ⟨3650114,3923783⟩,
  ⟨3650054,3923727⟩,
  ⟨3649994,3923671⟩,
  ⟨3649934,3923615⟩,
  ⟨3649874,3923559⟩,
  ⟨3649814,3923504⟩,
  ⟨3649755,3923448⟩,
  ⟨3649695,3923392⟩,
  ⟨3649635,3923336⟩,
  ⟨3649575,3923280⟩,
  ⟨3649515,3923224⟩,
  ⟨3649455,3923169⟩,
  ⟨3649395,3923113⟩,
  ⟨3649335,3923057⟩,
  ⟨3649275,3923001⟩,
  ⟨3649215,3922945⟩,
  ⟨3649155,3922890⟩,
  ⟨3649095,3922834⟩,
  ⟨3649035,3922778⟩,
  ⟨3648976,3922722⟩,
  ⟨3648916,3922666⟩,
  ⟨3648856,3922611⟩
]

theorem screenA294200Block08608_08640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08608 screenA294200Boundary08640 screenA294200Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8608 screenA294200Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08640_08672 : List CellEndpoint := [
  ⟨3648796,3922555⟩,
  ⟨3648736,3922499⟩,
  ⟨3648676,3922443⟩,
  ⟨3648616,3922388⟩,
  ⟨3648556,3922332⟩,
  ⟨3648497,3922276⟩,
  ⟨3648437,3922221⟩,
  ⟨3648377,3922165⟩,
  ⟨3648317,3922109⟩,
  ⟨3648257,3922053⟩,
  ⟨3648198,3921998⟩,
  ⟨3648138,3921942⟩,
  ⟨3648078,3921886⟩,
  ⟨3648018,3921831⟩,
  ⟨3647958,3921775⟩,
  ⟨3647899,3921719⟩,
  ⟨3647839,3921664⟩,
  ⟨3647779,3921608⟩,
  ⟨3647719,3921552⟩,
  ⟨3647660,3921497⟩,
  ⟨3647600,3921441⟩,
  ⟨3647540,3921385⟩,
  ⟨3647480,3921330⟩,
  ⟨3647421,3921274⟩,
  ⟨3647361,3921219⟩,
  ⟨3647301,3921163⟩,
  ⟨3647241,3921107⟩,
  ⟨3647182,3921052⟩,
  ⟨3647122,3920996⟩,
  ⟨3647062,3920940⟩,
  ⟨3647003,3920885⟩,
  ⟨3646943,3920829⟩
]

theorem screenA294200Block08640_08672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08640 screenA294200Boundary08672 screenA294200Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8640 screenA294200Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08672_08704 : List CellEndpoint := [
  ⟨3646883,3920774⟩,
  ⟨3646824,3920718⟩,
  ⟨3646764,3920663⟩,
  ⟨3646704,3920607⟩,
  ⟨3646645,3920552⟩,
  ⟨3646585,3920496⟩,
  ⟨3646525,3920440⟩,
  ⟨3646466,3920385⟩,
  ⟨3646406,3920329⟩,
  ⟨3646346,3920274⟩,
  ⟨3646287,3920218⟩,
  ⟨3646227,3920163⟩,
  ⟨3646168,3920107⟩,
  ⟨3646108,3920052⟩,
  ⟨3646048,3919996⟩,
  ⟨3645989,3919941⟩,
  ⟨3645929,3919885⟩,
  ⟨3645870,3919830⟩,
  ⟨3645810,3919774⟩,
  ⟨3645751,3919719⟩,
  ⟨3645691,3919663⟩,
  ⟨3645631,3919608⟩,
  ⟨3645572,3919553⟩,
  ⟨3645512,3919497⟩,
  ⟨3645453,3919442⟩,
  ⟨3645393,3919386⟩,
  ⟨3645334,3919331⟩,
  ⟨3645274,3919275⟩,
  ⟨3645215,3919220⟩,
  ⟨3645155,3919165⟩,
  ⟨3645096,3919109⟩,
  ⟨3645036,3919054⟩
]

theorem screenA294200Block08672_08704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08672 screenA294200Boundary08704 screenA294200Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8672 screenA294200Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08192_08256 : List CellEndpoint := screenA294200Rows08192_08224++screenA294200Rows08224_08256
theorem screenA294200Block08192_08256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary08256 screenA294200Rows08192_08256 :=
  screenA294200Block08192_08224.append screenA294200Block08224_08256

def screenA294200Rows08256_08320 : List CellEndpoint := screenA294200Rows08256_08288++screenA294200Rows08288_08320
theorem screenA294200Block08256_08320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08256 screenA294200Boundary08320 screenA294200Rows08256_08320 :=
  screenA294200Block08256_08288.append screenA294200Block08288_08320

def screenA294200Rows08192_08320 : List CellEndpoint := screenA294200Rows08192_08256++screenA294200Rows08256_08320
theorem screenA294200Block08192_08320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary08320 screenA294200Rows08192_08320 :=
  screenA294200Block08192_08256.append screenA294200Block08256_08320

def screenA294200Rows08320_08384 : List CellEndpoint := screenA294200Rows08320_08352++screenA294200Rows08352_08384
theorem screenA294200Block08320_08384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08320 screenA294200Boundary08384 screenA294200Rows08320_08384 :=
  screenA294200Block08320_08352.append screenA294200Block08352_08384

def screenA294200Rows08384_08448 : List CellEndpoint := screenA294200Rows08384_08416++screenA294200Rows08416_08448
theorem screenA294200Block08384_08448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08384 screenA294200Boundary08448 screenA294200Rows08384_08448 :=
  screenA294200Block08384_08416.append screenA294200Block08416_08448

def screenA294200Rows08320_08448 : List CellEndpoint := screenA294200Rows08320_08384++screenA294200Rows08384_08448
theorem screenA294200Block08320_08448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08320 screenA294200Boundary08448 screenA294200Rows08320_08448 :=
  screenA294200Block08320_08384.append screenA294200Block08384_08448

def screenA294200Rows08192_08448 : List CellEndpoint := screenA294200Rows08192_08320++screenA294200Rows08320_08448
theorem screenA294200Block08192_08448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary08448 screenA294200Rows08192_08448 :=
  screenA294200Block08192_08320.append screenA294200Block08320_08448

def screenA294200Rows08448_08512 : List CellEndpoint := screenA294200Rows08448_08480++screenA294200Rows08480_08512
theorem screenA294200Block08448_08512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08448 screenA294200Boundary08512 screenA294200Rows08448_08512 :=
  screenA294200Block08448_08480.append screenA294200Block08480_08512

def screenA294200Rows08512_08576 : List CellEndpoint := screenA294200Rows08512_08544++screenA294200Rows08544_08576
theorem screenA294200Block08512_08576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08512 screenA294200Boundary08576 screenA294200Rows08512_08576 :=
  screenA294200Block08512_08544.append screenA294200Block08544_08576

def screenA294200Rows08448_08576 : List CellEndpoint := screenA294200Rows08448_08512++screenA294200Rows08512_08576
theorem screenA294200Block08448_08576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08448 screenA294200Boundary08576 screenA294200Rows08448_08576 :=
  screenA294200Block08448_08512.append screenA294200Block08512_08576

def screenA294200Rows08576_08640 : List CellEndpoint := screenA294200Rows08576_08608++screenA294200Rows08608_08640
theorem screenA294200Block08576_08640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08576 screenA294200Boundary08640 screenA294200Rows08576_08640 :=
  screenA294200Block08576_08608.append screenA294200Block08608_08640

def screenA294200Rows08640_08704 : List CellEndpoint := screenA294200Rows08640_08672++screenA294200Rows08672_08704
theorem screenA294200Block08640_08704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08640 screenA294200Boundary08704 screenA294200Rows08640_08704 :=
  screenA294200Block08640_08672.append screenA294200Block08672_08704

def screenA294200Rows08576_08704 : List CellEndpoint := screenA294200Rows08576_08640++screenA294200Rows08640_08704
theorem screenA294200Block08576_08704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08576 screenA294200Boundary08704 screenA294200Rows08576_08704 :=
  screenA294200Block08576_08640.append screenA294200Block08640_08704

def screenA294200Rows08448_08704 : List CellEndpoint := screenA294200Rows08448_08576++screenA294200Rows08576_08704
theorem screenA294200Block08448_08704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08448 screenA294200Boundary08704 screenA294200Rows08448_08704 :=
  screenA294200Block08448_08576.append screenA294200Block08576_08704

def screenA294200Rows08192_08704 : List CellEndpoint := screenA294200Rows08192_08448++screenA294200Rows08448_08704
theorem screenA294200Block08192_08704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary08704 screenA294200Rows08192_08704 :=
  screenA294200Block08192_08448.append screenA294200Block08448_08704

end V8.RealModel.ScreenGrid
