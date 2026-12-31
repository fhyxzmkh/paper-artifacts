import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows08192_08224 : List CellEndpoint := [
  ⟨3382112,3674446⟩,
  ⟨3382044,3674383⟩,
  ⟨3381977,3674321⟩,
  ⟨3381909,3674259⟩,
  ⟨3381841,3674196⟩,
  ⟨3381773,3674134⟩,
  ⟨3381705,3674072⟩,
  ⟨3381637,3674010⟩,
  ⟨3381569,3673947⟩,
  ⟨3381501,3673885⟩,
  ⟨3381433,3673823⟩,
  ⟨3381365,3673760⟩,
  ⟨3381297,3673698⟩,
  ⟨3381230,3673636⟩,
  ⟨3381162,3673574⟩,
  ⟨3381094,3673511⟩,
  ⟨3381026,3673449⟩,
  ⟨3380958,3673387⟩,
  ⟨3380890,3673325⟩,
  ⟨3380822,3673263⟩,
  ⟨3380755,3673200⟩,
  ⟨3380687,3673138⟩,
  ⟨3380619,3673076⟩,
  ⟨3380551,3673014⟩,
  ⟨3380483,3672952⟩,
  ⟨3380416,3672889⟩,
  ⟨3380348,3672827⟩,
  ⟨3380280,3672765⟩,
  ⟨3380212,3672703⟩,
  ⟨3380144,3672641⟩,
  ⟨3380077,3672579⟩,
  ⟨3380009,3672516⟩
]

theorem screenA102700Block08192_08224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08192 screenA102700Boundary08224 screenA102700Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8192 screenA102700Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08224_08256 : List CellEndpoint := [
  ⟨3379941,3672454⟩,
  ⟨3379873,3672392⟩,
  ⟨3379806,3672330⟩,
  ⟨3379738,3672268⟩,
  ⟨3379670,3672206⟩,
  ⟨3379603,3672144⟩,
  ⟨3379535,3672082⟩,
  ⟨3379467,3672020⟩,
  ⟨3379399,3671957⟩,
  ⟨3379332,3671895⟩,
  ⟨3379264,3671833⟩,
  ⟨3379196,3671771⟩,
  ⟨3379129,3671709⟩,
  ⟨3379061,3671647⟩,
  ⟨3378993,3671585⟩,
  ⟨3378926,3671523⟩,
  ⟨3378858,3671461⟩,
  ⟨3378790,3671399⟩,
  ⟨3378723,3671337⟩,
  ⟨3378655,3671275⟩,
  ⟨3378588,3671213⟩,
  ⟨3378520,3671151⟩,
  ⟨3378452,3671089⟩,
  ⟨3378385,3671027⟩,
  ⟨3378317,3670965⟩,
  ⟨3378250,3670903⟩,
  ⟨3378182,3670841⟩,
  ⟨3378114,3670779⟩,
  ⟨3378047,3670717⟩,
  ⟨3377979,3670655⟩,
  ⟨3377912,3670593⟩,
  ⟨3377844,3670532⟩
]

theorem screenA102700Block08224_08256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08224 screenA102700Boundary08256 screenA102700Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8224 screenA102700Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08256_08288 : List CellEndpoint := [
  ⟨3377777,3670470⟩,
  ⟨3377709,3670408⟩,
  ⟨3377642,3670346⟩,
  ⟨3377574,3670284⟩,
  ⟨3377507,3670222⟩,
  ⟨3377439,3670160⟩,
  ⟨3377372,3670098⟩,
  ⟨3377304,3670036⟩,
  ⟨3377237,3669974⟩,
  ⟨3377169,3669913⟩,
  ⟨3377102,3669851⟩,
  ⟨3377034,3669789⟩,
  ⟨3376967,3669727⟩,
  ⟨3376899,3669665⟩,
  ⟨3376832,3669603⟩,
  ⟨3376764,3669542⟩,
  ⟨3376697,3669480⟩,
  ⟨3376630,3669418⟩,
  ⟨3376562,3669356⟩,
  ⟨3376495,3669294⟩,
  ⟨3376427,3669233⟩,
  ⟨3376360,3669171⟩,
  ⟨3376293,3669109⟩,
  ⟨3376225,3669047⟩,
  ⟨3376158,3668985⟩,
  ⟨3376090,3668924⟩,
  ⟨3376023,3668862⟩,
  ⟨3375956,3668800⟩,
  ⟨3375888,3668738⟩,
  ⟨3375821,3668677⟩,
  ⟨3375754,3668615⟩,
  ⟨3375686,3668553⟩
]

theorem screenA102700Block08256_08288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08256 screenA102700Boundary08288 screenA102700Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8256 screenA102700Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08288_08320 : List CellEndpoint := [
  ⟨3375619,3668492⟩,
  ⟨3375552,3668430⟩,
  ⟨3375484,3668368⟩,
  ⟨3375417,3668307⟩,
  ⟨3375350,3668245⟩,
  ⟨3375283,3668183⟩,
  ⟨3375215,3668121⟩,
  ⟨3375148,3668060⟩,
  ⟨3375081,3667998⟩,
  ⟨3375013,3667937⟩,
  ⟨3374946,3667875⟩,
  ⟨3374879,3667813⟩,
  ⟨3374812,3667752⟩,
  ⟨3374744,3667690⟩,
  ⟨3374677,3667628⟩,
  ⟨3374610,3667567⟩,
  ⟨3374543,3667505⟩,
  ⟨3374476,3667444⟩,
  ⟨3374408,3667382⟩,
  ⟨3374341,3667320⟩,
  ⟨3374274,3667259⟩,
  ⟨3374207,3667197⟩,
  ⟨3374140,3667136⟩,
  ⟨3374072,3667074⟩,
  ⟨3374005,3667013⟩,
  ⟨3373938,3666951⟩,
  ⟨3373871,3666889⟩,
  ⟨3373804,3666828⟩,
  ⟨3373737,3666766⟩,
  ⟨3373669,3666705⟩,
  ⟨3373602,3666643⟩,
  ⟨3373535,3666582⟩
]

theorem screenA102700Block08288_08320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08288 screenA102700Boundary08320 screenA102700Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8288 screenA102700Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08320_08352 : List CellEndpoint := [
  ⟨3373468,3666520⟩,
  ⟨3373401,3666459⟩,
  ⟨3373334,3666397⟩,
  ⟨3373267,3666336⟩,
  ⟨3373200,3666274⟩,
  ⟨3373133,3666213⟩,
  ⟨3373065,3666151⟩,
  ⟨3372998,3666090⟩,
  ⟨3372931,3666029⟩,
  ⟨3372864,3665967⟩,
  ⟨3372797,3665906⟩,
  ⟨3372730,3665844⟩,
  ⟨3372663,3665783⟩,
  ⟨3372596,3665721⟩,
  ⟨3372529,3665660⟩,
  ⟨3372462,3665599⟩,
  ⟨3372395,3665537⟩,
  ⟨3372328,3665476⟩,
  ⟨3372261,3665414⟩,
  ⟨3372194,3665353⟩,
  ⟨3372127,3665292⟩,
  ⟨3372060,3665230⟩,
  ⟨3371993,3665169⟩,
  ⟨3371926,3665108⟩,
  ⟨3371859,3665046⟩,
  ⟨3371792,3664985⟩,
  ⟨3371725,3664924⟩,
  ⟨3371658,3664862⟩,
  ⟨3371591,3664801⟩,
  ⟨3371524,3664740⟩,
  ⟨3371457,3664678⟩,
  ⟨3371390,3664617⟩
]

theorem screenA102700Block08320_08352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08320 screenA102700Boundary08352 screenA102700Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8320 screenA102700Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08352_08384 : List CellEndpoint := [
  ⟨3371323,3664556⟩,
  ⟨3371257,3664494⟩,
  ⟨3371190,3664433⟩,
  ⟨3371123,3664372⟩,
  ⟨3371056,3664311⟩,
  ⟨3370989,3664249⟩,
  ⟨3370922,3664188⟩,
  ⟨3370855,3664127⟩,
  ⟨3370788,3664066⟩,
  ⟨3370722,3664004⟩,
  ⟨3370655,3663943⟩,
  ⟨3370588,3663882⟩,
  ⟨3370521,3663821⟩,
  ⟨3370454,3663759⟩,
  ⟨3370387,3663698⟩,
  ⟨3370321,3663637⟩,
  ⟨3370254,3663576⟩,
  ⟨3370187,3663515⟩,
  ⟨3370120,3663453⟩,
  ⟨3370053,3663392⟩,
  ⟨3369987,3663331⟩,
  ⟨3369920,3663270⟩,
  ⟨3369853,3663209⟩,
  ⟨3369786,3663148⟩,
  ⟨3369719,3663086⟩,
  ⟨3369653,3663025⟩,
  ⟨3369586,3662964⟩,
  ⟨3369519,3662903⟩,
  ⟨3369452,3662842⟩,
  ⟨3369386,3662781⟩,
  ⟨3369319,3662720⟩,
  ⟨3369252,3662659⟩
]

theorem screenA102700Block08352_08384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08352 screenA102700Boundary08384 screenA102700Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8352 screenA102700Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08384_08416 : List CellEndpoint := [
  ⟨3369186,3662598⟩,
  ⟨3369119,3662536⟩,
  ⟨3369052,3662475⟩,
  ⟨3368986,3662414⟩,
  ⟨3368919,3662353⟩,
  ⟨3368852,3662292⟩,
  ⟨3368786,3662231⟩,
  ⟨3368719,3662170⟩,
  ⟨3368652,3662109⟩,
  ⟨3368586,3662048⟩,
  ⟨3368519,3661987⟩,
  ⟨3368452,3661926⟩,
  ⟨3368386,3661865⟩,
  ⟨3368319,3661804⟩,
  ⟨3368252,3661743⟩,
  ⟨3368186,3661682⟩,
  ⟨3368119,3661621⟩,
  ⟨3368053,3661560⟩,
  ⟨3367986,3661499⟩,
  ⟨3367920,3661438⟩,
  ⟨3367853,3661377⟩,
  ⟨3367786,3661316⟩,
  ⟨3367720,3661255⟩,
  ⟨3367653,3661194⟩,
  ⟨3367587,3661133⟩,
  ⟨3367520,3661072⟩,
  ⟨3367454,3661011⟩,
  ⟨3367387,3660951⟩,
  ⟨3367321,3660890⟩,
  ⟨3367254,3660829⟩,
  ⟨3367187,3660768⟩,
  ⟨3367121,3660707⟩
]

theorem screenA102700Block08384_08416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08384 screenA102700Boundary08416 screenA102700Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8384 screenA102700Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08416_08448 : List CellEndpoint := [
  ⟨3367054,3660646⟩,
  ⟨3366988,3660585⟩,
  ⟨3366921,3660524⟩,
  ⟨3366855,3660463⟩,
  ⟨3366788,3660403⟩,
  ⟨3366722,3660342⟩,
  ⟨3366656,3660281⟩,
  ⟨3366589,3660220⟩,
  ⟨3366523,3660159⟩,
  ⟨3366456,3660098⟩,
  ⟨3366390,3660037⟩,
  ⟨3366323,3659977⟩,
  ⟨3366257,3659916⟩,
  ⟨3366190,3659855⟩,
  ⟨3366124,3659794⟩,
  ⟨3366058,3659733⟩,
  ⟨3365991,3659673⟩,
  ⟨3365925,3659612⟩,
  ⟨3365858,3659551⟩,
  ⟨3365792,3659490⟩,
  ⟨3365726,3659430⟩,
  ⟨3365659,3659369⟩,
  ⟨3365593,3659308⟩,
  ⟨3365526,3659247⟩,
  ⟨3365460,3659187⟩,
  ⟨3365394,3659126⟩,
  ⟨3365327,3659065⟩,
  ⟨3365261,3659004⟩,
  ⟨3365195,3658944⟩,
  ⟨3365128,3658883⟩,
  ⟨3365062,3658822⟩,
  ⟨3364996,3658762⟩
]

theorem screenA102700Block08416_08448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08416 screenA102700Boundary08448 screenA102700Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8416 screenA102700Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08448_08480 : List CellEndpoint := [
  ⟨3364929,3658701⟩,
  ⟨3364863,3658640⟩,
  ⟨3364797,3658580⟩,
  ⟨3364731,3658519⟩,
  ⟨3364664,3658458⟩,
  ⟨3364598,3658398⟩,
  ⟨3364532,3658337⟩,
  ⟨3364465,3658276⟩,
  ⟨3364399,3658216⟩,
  ⟨3364333,3658155⟩,
  ⟨3364267,3658094⟩,
  ⟨3364200,3658034⟩,
  ⟨3364134,3657973⟩,
  ⟨3364068,3657913⟩,
  ⟨3364002,3657852⟩,
  ⟨3363936,3657791⟩,
  ⟨3363869,3657731⟩,
  ⟨3363803,3657670⟩,
  ⟨3363737,3657610⟩,
  ⟨3363671,3657549⟩,
  ⟨3363605,3657489⟩,
  ⟨3363538,3657428⟩,
  ⟨3363472,3657367⟩,
  ⟨3363406,3657307⟩,
  ⟨3363340,3657246⟩,
  ⟨3363274,3657186⟩,
  ⟨3363208,3657125⟩,
  ⟨3363142,3657065⟩,
  ⟨3363075,3657004⟩,
  ⟨3363009,3656944⟩,
  ⟨3362943,3656883⟩,
  ⟨3362877,3656823⟩
]

theorem screenA102700Block08448_08480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08448 screenA102700Boundary08480 screenA102700Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8448 screenA102700Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08480_08512 : List CellEndpoint := [
  ⟨3362811,3656762⟩,
  ⟨3362745,3656702⟩,
  ⟨3362679,3656641⟩,
  ⟨3362613,3656581⟩,
  ⟨3362547,3656520⟩,
  ⟨3362481,3656460⟩,
  ⟨3362415,3656400⟩,
  ⟨3362348,3656339⟩,
  ⟨3362282,3656279⟩,
  ⟨3362216,3656218⟩,
  ⟨3362150,3656158⟩,
  ⟨3362084,3656097⟩,
  ⟨3362018,3656037⟩,
  ⟨3361952,3655977⟩,
  ⟨3361886,3655916⟩,
  ⟨3361820,3655856⟩,
  ⟨3361754,3655795⟩,
  ⟨3361688,3655735⟩,
  ⟨3361622,3655675⟩,
  ⟨3361556,3655614⟩,
  ⟨3361490,3655554⟩,
  ⟨3361424,3655494⟩,
  ⟨3361358,3655433⟩,
  ⟨3361292,3655373⟩,
  ⟨3361227,3655313⟩,
  ⟨3361161,3655252⟩,
  ⟨3361095,3655192⟩,
  ⟨3361029,3655132⟩,
  ⟨3360963,3655071⟩,
  ⟨3360897,3655011⟩,
  ⟨3360831,3654951⟩,
  ⟨3360765,3654890⟩
]

theorem screenA102700Block08480_08512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08480 screenA102700Boundary08512 screenA102700Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8480 screenA102700Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08512_08544 : List CellEndpoint := [
  ⟨3360699,3654830⟩,
  ⟨3360633,3654770⟩,
  ⟨3360567,3654710⟩,
  ⟨3360501,3654649⟩,
  ⟨3360435,3654589⟩,
  ⟨3360370,3654529⟩,
  ⟨3360304,3654469⟩,
  ⟨3360238,3654408⟩,
  ⟨3360172,3654348⟩,
  ⟨3360106,3654288⟩,
  ⟨3360040,3654228⟩,
  ⟨3359974,3654167⟩,
  ⟨3359909,3654107⟩,
  ⟨3359843,3654047⟩,
  ⟨3359777,3653987⟩,
  ⟨3359711,3653927⟩,
  ⟨3359645,3653866⟩,
  ⟨3359579,3653806⟩,
  ⟨3359514,3653746⟩,
  ⟨3359448,3653686⟩,
  ⟨3359382,3653626⟩,
  ⟨3359316,3653566⟩,
  ⟨3359251,3653505⟩,
  ⟨3359185,3653445⟩,
  ⟨3359119,3653385⟩,
  ⟨3359053,3653325⟩,
  ⟨3358987,3653265⟩,
  ⟨3358922,3653205⟩,
  ⟨3358856,3653145⟩,
  ⟨3358790,3653085⟩,
  ⟨3358725,3653024⟩,
  ⟨3358659,3652964⟩
]

theorem screenA102700Block08512_08544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08512 screenA102700Boundary08544 screenA102700Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8512 screenA102700Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08544_08576 : List CellEndpoint := [
  ⟨3358593,3652904⟩,
  ⟨3358527,3652844⟩,
  ⟨3358462,3652784⟩,
  ⟨3358396,3652724⟩,
  ⟨3358330,3652664⟩,
  ⟨3358265,3652604⟩,
  ⟨3358199,3652544⟩,
  ⟨3358133,3652484⟩,
  ⟨3358068,3652424⟩,
  ⟨3358002,3652364⟩,
  ⟨3357936,3652304⟩,
  ⟨3357871,3652244⟩,
  ⟨3357805,3652184⟩,
  ⟨3357739,3652124⟩,
  ⟨3357674,3652064⟩,
  ⟨3357608,3652004⟩,
  ⟨3357543,3651944⟩,
  ⟨3357477,3651884⟩,
  ⟨3357411,3651824⟩,
  ⟨3357346,3651764⟩,
  ⟨3357280,3651704⟩,
  ⟨3357215,3651644⟩,
  ⟨3357149,3651584⟩,
  ⟨3357083,3651524⟩,
  ⟨3357018,3651464⟩,
  ⟨3356952,3651404⟩,
  ⟨3356887,3651344⟩,
  ⟨3356821,3651284⟩,
  ⟨3356756,3651224⟩,
  ⟨3356690,3651164⟩,
  ⟨3356625,3651104⟩,
  ⟨3356559,3651045⟩
]

theorem screenA102700Block08544_08576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08544 screenA102700Boundary08576 screenA102700Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8544 screenA102700Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08576_08608 : List CellEndpoint := [
  ⟨3356494,3650985⟩,
  ⟨3356428,3650925⟩,
  ⟨3356363,3650865⟩,
  ⟨3356297,3650805⟩,
  ⟨3356232,3650745⟩,
  ⟨3356166,3650685⟩,
  ⟨3356101,3650625⟩,
  ⟨3356035,3650566⟩,
  ⟨3355970,3650506⟩,
  ⟨3355904,3650446⟩,
  ⟨3355839,3650386⟩,
  ⟨3355773,3650326⟩,
  ⟨3355708,3650266⟩,
  ⟨3355643,3650207⟩,
  ⟨3355577,3650147⟩,
  ⟨3355512,3650087⟩,
  ⟨3355446,3650027⟩,
  ⟨3355381,3649967⟩,
  ⟨3355316,3649908⟩,
  ⟨3355250,3649848⟩,
  ⟨3355185,3649788⟩,
  ⟨3355119,3649728⟩,
  ⟨3355054,3649669⟩,
  ⟨3354989,3649609⟩,
  ⟨3354923,3649549⟩,
  ⟨3354858,3649489⟩,
  ⟨3354793,3649430⟩,
  ⟨3354727,3649370⟩,
  ⟨3354662,3649310⟩,
  ⟨3354597,3649250⟩,
  ⟨3354531,3649191⟩,
  ⟨3354466,3649131⟩
]

theorem screenA102700Block08576_08608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08576 screenA102700Boundary08608 screenA102700Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8576 screenA102700Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08608_08640 : List CellEndpoint := [
  ⟨3354401,3649071⟩,
  ⟨3354335,3649012⟩,
  ⟨3354270,3648952⟩,
  ⟨3354205,3648892⟩,
  ⟨3354139,3648833⟩,
  ⟨3354074,3648773⟩,
  ⟨3354009,3648713⟩,
  ⟨3353943,3648654⟩,
  ⟨3353878,3648594⟩,
  ⟨3353813,3648534⟩,
  ⟨3353748,3648475⟩,
  ⟨3353682,3648415⟩,
  ⟨3353617,3648355⟩,
  ⟨3353552,3648296⟩,
  ⟨3353487,3648236⟩,
  ⟨3353421,3648177⟩,
  ⟨3353356,3648117⟩,
  ⟨3353291,3648057⟩,
  ⟨3353226,3647998⟩,
  ⟨3353160,3647938⟩,
  ⟨3353095,3647879⟩,
  ⟨3353030,3647819⟩,
  ⟨3352965,3647760⟩,
  ⟨3352900,3647700⟩,
  ⟨3352834,3647640⟩,
  ⟨3352769,3647581⟩,
  ⟨3352704,3647521⟩,
  ⟨3352639,3647462⟩,
  ⟨3352574,3647402⟩,
  ⟨3352509,3647343⟩,
  ⟨3352444,3647283⟩,
  ⟨3352378,3647224⟩
]

theorem screenA102700Block08608_08640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08608 screenA102700Boundary08640 screenA102700Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8608 screenA102700Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08640_08672 : List CellEndpoint := [
  ⟨3352313,3647164⟩,
  ⟨3352248,3647105⟩,
  ⟨3352183,3647045⟩,
  ⟨3352118,3646986⟩,
  ⟨3352053,3646926⟩,
  ⟨3351988,3646867⟩,
  ⟨3351923,3646807⟩,
  ⟨3351857,3646748⟩,
  ⟨3351792,3646688⟩,
  ⟨3351727,3646629⟩,
  ⟨3351662,3646570⟩,
  ⟨3351597,3646510⟩,
  ⟨3351532,3646451⟩,
  ⟨3351467,3646391⟩,
  ⟨3351402,3646332⟩,
  ⟨3351337,3646272⟩,
  ⟨3351272,3646213⟩,
  ⟨3351207,3646154⟩,
  ⟨3351142,3646094⟩,
  ⟨3351077,3646035⟩,
  ⟨3351012,3645975⟩,
  ⟨3350947,3645916⟩,
  ⟨3350882,3645857⟩,
  ⟨3350817,3645797⟩,
  ⟨3350752,3645738⟩,
  ⟨3350687,3645679⟩,
  ⟨3350622,3645619⟩,
  ⟨3350557,3645560⟩,
  ⟨3350492,3645501⟩,
  ⟨3350427,3645441⟩,
  ⟨3350362,3645382⟩,
  ⟨3350297,3645323⟩
]

theorem screenA102700Block08640_08672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08640 screenA102700Boundary08672 screenA102700Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8640 screenA102700Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08672_08704 : List CellEndpoint := [
  ⟨3350232,3645263⟩,
  ⟨3350167,3645204⟩,
  ⟨3350102,3645145⟩,
  ⟨3350038,3645085⟩,
  ⟨3349973,3645026⟩,
  ⟨3349908,3644967⟩,
  ⟨3349843,3644908⟩,
  ⟨3349778,3644848⟩,
  ⟨3349713,3644789⟩,
  ⟨3349648,3644730⟩,
  ⟨3349583,3644671⟩,
  ⟨3349519,3644611⟩,
  ⟨3349454,3644552⟩,
  ⟨3349389,3644493⟩,
  ⟨3349324,3644434⟩,
  ⟨3349259,3644374⟩,
  ⟨3349194,3644315⟩,
  ⟨3349129,3644256⟩,
  ⟨3349065,3644197⟩,
  ⟨3349000,3644138⟩,
  ⟨3348935,3644078⟩,
  ⟨3348870,3644019⟩,
  ⟨3348805,3643960⟩,
  ⟨3348741,3643901⟩,
  ⟨3348676,3643842⟩,
  ⟨3348611,3643782⟩,
  ⟨3348546,3643723⟩,
  ⟨3348481,3643664⟩,
  ⟨3348417,3643605⟩,
  ⟨3348352,3643546⟩,
  ⟨3348287,3643487⟩,
  ⟨3348222,3643428⟩
]

theorem screenA102700Block08672_08704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08672 screenA102700Boundary08704 screenA102700Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8672 screenA102700Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08192_08256 : List CellEndpoint := screenA102700Rows08192_08224++screenA102700Rows08224_08256
theorem screenA102700Block08192_08256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08192 screenA102700Boundary08256 screenA102700Rows08192_08256 :=
  screenA102700Block08192_08224.append screenA102700Block08224_08256

def screenA102700Rows08256_08320 : List CellEndpoint := screenA102700Rows08256_08288++screenA102700Rows08288_08320
theorem screenA102700Block08256_08320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08256 screenA102700Boundary08320 screenA102700Rows08256_08320 :=
  screenA102700Block08256_08288.append screenA102700Block08288_08320

def screenA102700Rows08192_08320 : List CellEndpoint := screenA102700Rows08192_08256++screenA102700Rows08256_08320
theorem screenA102700Block08192_08320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08192 screenA102700Boundary08320 screenA102700Rows08192_08320 :=
  screenA102700Block08192_08256.append screenA102700Block08256_08320

def screenA102700Rows08320_08384 : List CellEndpoint := screenA102700Rows08320_08352++screenA102700Rows08352_08384
theorem screenA102700Block08320_08384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08320 screenA102700Boundary08384 screenA102700Rows08320_08384 :=
  screenA102700Block08320_08352.append screenA102700Block08352_08384

def screenA102700Rows08384_08448 : List CellEndpoint := screenA102700Rows08384_08416++screenA102700Rows08416_08448
theorem screenA102700Block08384_08448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08384 screenA102700Boundary08448 screenA102700Rows08384_08448 :=
  screenA102700Block08384_08416.append screenA102700Block08416_08448

def screenA102700Rows08320_08448 : List CellEndpoint := screenA102700Rows08320_08384++screenA102700Rows08384_08448
theorem screenA102700Block08320_08448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08320 screenA102700Boundary08448 screenA102700Rows08320_08448 :=
  screenA102700Block08320_08384.append screenA102700Block08384_08448

def screenA102700Rows08192_08448 : List CellEndpoint := screenA102700Rows08192_08320++screenA102700Rows08320_08448
theorem screenA102700Block08192_08448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08192 screenA102700Boundary08448 screenA102700Rows08192_08448 :=
  screenA102700Block08192_08320.append screenA102700Block08320_08448

def screenA102700Rows08448_08512 : List CellEndpoint := screenA102700Rows08448_08480++screenA102700Rows08480_08512
theorem screenA102700Block08448_08512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08448 screenA102700Boundary08512 screenA102700Rows08448_08512 :=
  screenA102700Block08448_08480.append screenA102700Block08480_08512

def screenA102700Rows08512_08576 : List CellEndpoint := screenA102700Rows08512_08544++screenA102700Rows08544_08576
theorem screenA102700Block08512_08576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08512 screenA102700Boundary08576 screenA102700Rows08512_08576 :=
  screenA102700Block08512_08544.append screenA102700Block08544_08576

def screenA102700Rows08448_08576 : List CellEndpoint := screenA102700Rows08448_08512++screenA102700Rows08512_08576
theorem screenA102700Block08448_08576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08448 screenA102700Boundary08576 screenA102700Rows08448_08576 :=
  screenA102700Block08448_08512.append screenA102700Block08512_08576

def screenA102700Rows08576_08640 : List CellEndpoint := screenA102700Rows08576_08608++screenA102700Rows08608_08640
theorem screenA102700Block08576_08640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08576 screenA102700Boundary08640 screenA102700Rows08576_08640 :=
  screenA102700Block08576_08608.append screenA102700Block08608_08640

def screenA102700Rows08640_08704 : List CellEndpoint := screenA102700Rows08640_08672++screenA102700Rows08672_08704
theorem screenA102700Block08640_08704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08640 screenA102700Boundary08704 screenA102700Rows08640_08704 :=
  screenA102700Block08640_08672.append screenA102700Block08672_08704

def screenA102700Rows08576_08704 : List CellEndpoint := screenA102700Rows08576_08640++screenA102700Rows08640_08704
theorem screenA102700Block08576_08704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08576 screenA102700Boundary08704 screenA102700Rows08576_08704 :=
  screenA102700Block08576_08640.append screenA102700Block08640_08704

def screenA102700Rows08448_08704 : List CellEndpoint := screenA102700Rows08448_08576++screenA102700Rows08576_08704
theorem screenA102700Block08448_08704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08448 screenA102700Boundary08704 screenA102700Rows08448_08704 :=
  screenA102700Block08448_08576.append screenA102700Block08576_08704

def screenA102700Rows08192_08704 : List CellEndpoint := screenA102700Rows08192_08448++screenA102700Rows08448_08704
theorem screenA102700Block08192_08704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08192 screenA102700Boundary08704 screenA102700Rows08192_08704 :=
  screenA102700Block08192_08448.append screenA102700Block08448_08704

end V8.RealModel.ScreenGrid
