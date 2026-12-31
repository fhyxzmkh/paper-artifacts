import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows08192_08224 : List CellEndpoint := [
  ⟨3838505,4100801⟩,
  ⟨3838444,4100744⟩,
  ⟨3838384,4100688⟩,
  ⟨3838324,4100631⟩,
  ⟨3838264,4100575⟩,
  ⟨3838203,4100518⟩,
  ⟨3838143,4100462⟩,
  ⟨3838083,4100405⟩,
  ⟨3838022,4100349⟩,
  ⟨3837962,4100292⟩,
  ⟨3837902,4100236⟩,
  ⟨3837841,4100180⟩,
  ⟨3837781,4100123⟩,
  ⟨3837721,4100067⟩,
  ⟨3837661,4100010⟩,
  ⟨3837600,4099954⟩,
  ⟨3837540,4099898⟩,
  ⟨3837480,4099841⟩,
  ⟨3837420,4099785⟩,
  ⟨3837359,4099728⟩,
  ⟨3837299,4099672⟩,
  ⟨3837239,4099616⟩,
  ⟨3837179,4099559⟩,
  ⟨3837119,4099503⟩,
  ⟨3837058,4099447⟩,
  ⟨3836998,4099390⟩,
  ⟨3836938,4099334⟩,
  ⟨3836878,4099278⟩,
  ⟨3836818,4099221⟩,
  ⟨3836757,4099165⟩,
  ⟨3836697,4099109⟩,
  ⟨3836637,4099052⟩
]

theorem screenA537900Block08192_08224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary08224 screenA537900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8192 screenA537900Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08224_08256 : List CellEndpoint := [
  ⟨3836577,4098996⟩,
  ⟨3836517,4098940⟩,
  ⟨3836457,4098883⟩,
  ⟨3836397,4098827⟩,
  ⟨3836337,4098771⟩,
  ⟨3836276,4098715⟩,
  ⟨3836216,4098658⟩,
  ⟨3836156,4098602⟩,
  ⟨3836096,4098546⟩,
  ⟨3836036,4098490⟩,
  ⟨3835976,4098433⟩,
  ⟨3835916,4098377⟩,
  ⟨3835856,4098321⟩,
  ⟨3835796,4098265⟩,
  ⟨3835736,4098209⟩,
  ⟨3835676,4098152⟩,
  ⟨3835616,4098096⟩,
  ⟨3835556,4098040⟩,
  ⟨3835496,4097984⟩,
  ⟨3835435,4097928⟩,
  ⟨3835375,4097871⟩,
  ⟨3835315,4097815⟩,
  ⟨3835255,4097759⟩,
  ⟨3835195,4097703⟩,
  ⟨3835135,4097647⟩,
  ⟨3835075,4097591⟩,
  ⟨3835015,4097534⟩,
  ⟨3834956,4097478⟩,
  ⟨3834896,4097422⟩,
  ⟨3834836,4097366⟩,
  ⟨3834776,4097310⟩,
  ⟨3834716,4097254⟩
]

theorem screenA537900Block08224_08256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08224 screenA537900Boundary08256 screenA537900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8224 screenA537900Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08256_08288 : List CellEndpoint := [
  ⟨3834656,4097198⟩,
  ⟨3834596,4097142⟩,
  ⟨3834536,4097086⟩,
  ⟨3834476,4097030⟩,
  ⟨3834416,4096973⟩,
  ⟨3834356,4096917⟩,
  ⟨3834296,4096861⟩,
  ⟨3834236,4096805⟩,
  ⟨3834176,4096749⟩,
  ⟨3834117,4096693⟩,
  ⟨3834057,4096637⟩,
  ⟨3833997,4096581⟩,
  ⟨3833937,4096525⟩,
  ⟨3833877,4096469⟩,
  ⟨3833817,4096413⟩,
  ⟨3833757,4096357⟩,
  ⟨3833698,4096301⟩,
  ⟨3833638,4096245⟩,
  ⟨3833578,4096189⟩,
  ⟨3833518,4096133⟩,
  ⟨3833458,4096077⟩,
  ⟨3833398,4096021⟩,
  ⟨3833339,4095965⟩,
  ⟨3833279,4095909⟩,
  ⟨3833219,4095853⟩,
  ⟨3833159,4095797⟩,
  ⟨3833100,4095741⟩,
  ⟨3833040,4095685⟩,
  ⟨3832980,4095629⟩,
  ⟨3832920,4095574⟩,
  ⟨3832860,4095518⟩,
  ⟨3832801,4095462⟩
]

theorem screenA537900Block08256_08288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08256 screenA537900Boundary08288 screenA537900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8256 screenA537900Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08288_08320 : List CellEndpoint := [
  ⟨3832741,4095406⟩,
  ⟨3832681,4095350⟩,
  ⟨3832622,4095294⟩,
  ⟨3832562,4095238⟩,
  ⟨3832502,4095182⟩,
  ⟨3832442,4095126⟩,
  ⟨3832383,4095070⟩,
  ⟨3832323,4095015⟩,
  ⟨3832263,4094959⟩,
  ⟨3832204,4094903⟩,
  ⟨3832144,4094847⟩,
  ⟨3832084,4094791⟩,
  ⟨3832025,4094735⟩,
  ⟨3831965,4094680⟩,
  ⟨3831905,4094624⟩,
  ⟨3831846,4094568⟩,
  ⟨3831786,4094512⟩,
  ⟨3831726,4094456⟩,
  ⟨3831667,4094401⟩,
  ⟨3831607,4094345⟩,
  ⟨3831548,4094289⟩,
  ⟨3831488,4094233⟩,
  ⟨3831428,4094177⟩,
  ⟨3831369,4094122⟩,
  ⟨3831309,4094066⟩,
  ⟨3831250,4094010⟩,
  ⟨3831190,4093954⟩,
  ⟨3831130,4093899⟩,
  ⟨3831071,4093843⟩,
  ⟨3831011,4093787⟩,
  ⟨3830952,4093731⟩,
  ⟨3830892,4093676⟩
]

theorem screenA537900Block08288_08320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08288 screenA537900Boundary08320 screenA537900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8288 screenA537900Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08320_08352 : List CellEndpoint := [
  ⟨3830833,4093620⟩,
  ⟨3830773,4093564⟩,
  ⟨3830713,4093509⟩,
  ⟨3830654,4093453⟩,
  ⟨3830594,4093397⟩,
  ⟨3830535,4093342⟩,
  ⟨3830475,4093286⟩,
  ⟨3830416,4093230⟩,
  ⟨3830356,4093174⟩,
  ⟨3830297,4093119⟩,
  ⟨3830237,4093063⟩,
  ⟨3830178,4093008⟩,
  ⟨3830118,4092952⟩,
  ⟨3830059,4092896⟩,
  ⟨3829999,4092841⟩,
  ⟨3829940,4092785⟩,
  ⟨3829880,4092729⟩,
  ⟨3829821,4092674⟩,
  ⟨3829762,4092618⟩,
  ⟨3829702,4092563⟩,
  ⟨3829643,4092507⟩,
  ⟨3829583,4092451⟩,
  ⟨3829524,4092396⟩,
  ⟨3829464,4092340⟩,
  ⟨3829405,4092285⟩,
  ⟨3829346,4092229⟩,
  ⟨3829286,4092174⟩,
  ⟨3829227,4092118⟩,
  ⟨3829167,4092062⟩,
  ⟨3829108,4092007⟩,
  ⟨3829049,4091951⟩,
  ⟨3828989,4091896⟩
]

theorem screenA537900Block08320_08352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08320 screenA537900Boundary08352 screenA537900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8320 screenA537900Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08352_08384 : List CellEndpoint := [
  ⟨3828930,4091840⟩,
  ⟨3828871,4091785⟩,
  ⟨3828811,4091729⟩,
  ⟨3828752,4091674⟩,
  ⟨3828692,4091618⟩,
  ⟨3828633,4091563⟩,
  ⟨3828574,4091507⟩,
  ⟨3828515,4091452⟩,
  ⟨3828455,4091396⟩,
  ⟨3828396,4091341⟩,
  ⟨3828337,4091285⟩,
  ⟨3828277,4091230⟩,
  ⟨3828218,4091175⟩,
  ⟨3828159,4091119⟩,
  ⟨3828099,4091064⟩,
  ⟨3828040,4091008⟩,
  ⟨3827981,4090953⟩,
  ⟨3827922,4090897⟩,
  ⟨3827862,4090842⟩,
  ⟨3827803,4090787⟩,
  ⟨3827744,4090731⟩,
  ⟨3827685,4090676⟩,
  ⟨3827625,4090620⟩,
  ⟨3827566,4090565⟩,
  ⟨3827507,4090510⟩,
  ⟨3827448,4090454⟩,
  ⟨3827389,4090399⟩,
  ⟨3827329,4090344⟩,
  ⟨3827270,4090288⟩,
  ⟨3827211,4090233⟩,
  ⟨3827152,4090177⟩,
  ⟨3827093,4090122⟩
]

theorem screenA537900Block08352_08384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08352 screenA537900Boundary08384 screenA537900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8352 screenA537900Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08384_08416 : List CellEndpoint := [
  ⟨3827034,4090067⟩,
  ⟨3826974,4090011⟩,
  ⟨3826915,4089956⟩,
  ⟨3826856,4089901⟩,
  ⟨3826797,4089846⟩,
  ⟨3826738,4089790⟩,
  ⟨3826679,4089735⟩,
  ⟨3826620,4089680⟩,
  ⟨3826561,4089624⟩,
  ⟨3826501,4089569⟩,
  ⟨3826442,4089514⟩,
  ⟨3826383,4089459⟩,
  ⟨3826324,4089403⟩,
  ⟨3826265,4089348⟩,
  ⟨3826206,4089293⟩,
  ⟨3826147,4089238⟩,
  ⟨3826088,4089182⟩,
  ⟨3826029,4089127⟩,
  ⟨3825970,4089072⟩,
  ⟨3825911,4089017⟩,
  ⟨3825852,4088961⟩,
  ⟨3825793,4088906⟩,
  ⟨3825734,4088851⟩,
  ⟨3825675,4088796⟩,
  ⟨3825616,4088741⟩,
  ⟨3825556,4088685⟩,
  ⟨3825497,4088630⟩,
  ⟨3825438,4088575⟩,
  ⟨3825379,4088520⟩,
  ⟨3825320,4088465⟩,
  ⟨3825262,4088410⟩,
  ⟨3825203,4088354⟩
]

theorem screenA537900Block08384_08416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08384 screenA537900Boundary08416 screenA537900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8384 screenA537900Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08416_08448 : List CellEndpoint := [
  ⟨3825144,4088299⟩,
  ⟨3825085,4088244⟩,
  ⟨3825026,4088189⟩,
  ⟨3824967,4088134⟩,
  ⟨3824908,4088079⟩,
  ⟨3824849,4088024⟩,
  ⟨3824790,4087969⟩,
  ⟨3824731,4087913⟩,
  ⟨3824672,4087858⟩,
  ⟨3824613,4087803⟩,
  ⟨3824554,4087748⟩,
  ⟨3824495,4087693⟩,
  ⟨3824436,4087638⟩,
  ⟨3824377,4087583⟩,
  ⟨3824319,4087528⟩,
  ⟨3824260,4087473⟩,
  ⟨3824201,4087418⟩,
  ⟨3824142,4087363⟩,
  ⟨3824083,4087308⟩,
  ⟨3824024,4087253⟩,
  ⟨3823965,4087198⟩,
  ⟨3823906,4087143⟩,
  ⟨3823848,4087088⟩,
  ⟨3823789,4087033⟩,
  ⟨3823730,4086978⟩,
  ⟨3823671,4086923⟩,
  ⟨3823612,4086868⟩,
  ⟨3823553,4086813⟩,
  ⟨3823495,4086758⟩,
  ⟨3823436,4086703⟩,
  ⟨3823377,4086648⟩,
  ⟨3823318,4086593⟩
]

theorem screenA537900Block08416_08448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08416 screenA537900Boundary08448 screenA537900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8416 screenA537900Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08448_08480 : List CellEndpoint := [
  ⟨3823259,4086538⟩,
  ⟨3823201,4086483⟩,
  ⟨3823142,4086428⟩,
  ⟨3823083,4086373⟩,
  ⟨3823024,4086318⟩,
  ⟨3822966,4086263⟩,
  ⟨3822907,4086208⟩,
  ⟨3822848,4086153⟩,
  ⟨3822789,4086098⟩,
  ⟨3822731,4086044⟩,
  ⟨3822672,4085989⟩,
  ⟨3822613,4085934⟩,
  ⟨3822554,4085879⟩,
  ⟨3822496,4085824⟩,
  ⟨3822437,4085769⟩,
  ⟨3822378,4085714⟩,
  ⟨3822320,4085659⟩,
  ⟨3822261,4085605⟩,
  ⟨3822202,4085550⟩,
  ⟨3822144,4085495⟩,
  ⟨3822085,4085440⟩,
  ⟨3822026,4085385⟩,
  ⟨3821968,4085330⟩,
  ⟨3821909,4085275⟩,
  ⟨3821850,4085221⟩,
  ⟨3821792,4085166⟩,
  ⟨3821733,4085111⟩,
  ⟨3821674,4085056⟩,
  ⟨3821616,4085001⟩,
  ⟨3821557,4084947⟩,
  ⟨3821498,4084892⟩,
  ⟨3821440,4084837⟩
]

theorem screenA537900Block08448_08480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08448 screenA537900Boundary08480 screenA537900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8448 screenA537900Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08480_08512 : List CellEndpoint := [
  ⟨3821381,4084782⟩,
  ⟨3821323,4084728⟩,
  ⟨3821264,4084673⟩,
  ⟨3821206,4084618⟩,
  ⟨3821147,4084563⟩,
  ⟨3821088,4084509⟩,
  ⟨3821030,4084454⟩,
  ⟨3820971,4084399⟩,
  ⟨3820913,4084344⟩,
  ⟨3820854,4084290⟩,
  ⟨3820796,4084235⟩,
  ⟨3820737,4084180⟩,
  ⟨3820679,4084126⟩,
  ⟨3820620,4084071⟩,
  ⟨3820561,4084016⟩,
  ⟨3820503,4083962⟩,
  ⟨3820444,4083907⟩,
  ⟨3820386,4083852⟩,
  ⟨3820327,4083798⟩,
  ⟨3820269,4083743⟩,
  ⟨3820211,4083688⟩,
  ⟨3820152,4083634⟩,
  ⟨3820094,4083579⟩,
  ⟨3820035,4083524⟩,
  ⟨3819977,4083470⟩,
  ⟨3819918,4083415⟩,
  ⟨3819860,4083360⟩,
  ⟨3819801,4083306⟩,
  ⟨3819743,4083251⟩,
  ⟨3819684,4083197⟩,
  ⟨3819626,4083142⟩,
  ⟨3819568,4083087⟩
]

theorem screenA537900Block08480_08512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08480 screenA537900Boundary08512 screenA537900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8480 screenA537900Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08512_08544 : List CellEndpoint := [
  ⟨3819509,4083033⟩,
  ⟨3819451,4082978⟩,
  ⟨3819392,4082924⟩,
  ⟨3819334,4082869⟩,
  ⟨3819276,4082815⟩,
  ⟨3819217,4082760⟩,
  ⟨3819159,4082705⟩,
  ⟨3819100,4082651⟩,
  ⟨3819042,4082596⟩,
  ⟨3818984,4082542⟩,
  ⟨3818925,4082487⟩,
  ⟨3818867,4082433⟩,
  ⟨3818809,4082378⟩,
  ⟨3818750,4082324⟩,
  ⟨3818692,4082269⟩,
  ⟨3818634,4082215⟩,
  ⟨3818575,4082160⟩,
  ⟨3818517,4082106⟩,
  ⟨3818459,4082051⟩,
  ⟨3818400,4081997⟩,
  ⟨3818342,4081942⟩,
  ⟨3818284,4081888⟩,
  ⟨3818226,4081833⟩,
  ⟨3818167,4081779⟩,
  ⟨3818109,4081725⟩,
  ⟨3818051,4081670⟩,
  ⟨3817992,4081616⟩,
  ⟨3817934,4081561⟩,
  ⟨3817876,4081507⟩,
  ⟨3817818,4081452⟩,
  ⟨3817759,4081398⟩,
  ⟨3817701,4081344⟩
]

theorem screenA537900Block08512_08544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08512 screenA537900Boundary08544 screenA537900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8512 screenA537900Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08544_08576 : List CellEndpoint := [
  ⟨3817643,4081289⟩,
  ⟨3817585,4081235⟩,
  ⟨3817527,4081180⟩,
  ⟨3817468,4081126⟩,
  ⟨3817410,4081072⟩,
  ⟨3817352,4081017⟩,
  ⟨3817294,4080963⟩,
  ⟨3817236,4080909⟩,
  ⟨3817177,4080854⟩,
  ⟨3817119,4080800⟩,
  ⟨3817061,4080745⟩,
  ⟨3817003,4080691⟩,
  ⟨3816945,4080637⟩,
  ⟨3816887,4080582⟩,
  ⟨3816828,4080528⟩,
  ⟨3816770,4080474⟩,
  ⟨3816712,4080420⟩,
  ⟨3816654,4080365⟩,
  ⟨3816596,4080311⟩,
  ⟨3816538,4080257⟩,
  ⟨3816480,4080202⟩,
  ⟨3816422,4080148⟩,
  ⟨3816363,4080094⟩,
  ⟨3816305,4080040⟩,
  ⟨3816247,4079985⟩,
  ⟨3816189,4079931⟩,
  ⟨3816131,4079877⟩,
  ⟨3816073,4079822⟩,
  ⟨3816015,4079768⟩,
  ⟨3815957,4079714⟩,
  ⟨3815899,4079660⟩,
  ⟨3815841,4079606⟩
]

theorem screenA537900Block08544_08576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08544 screenA537900Boundary08576 screenA537900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8544 screenA537900Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08576_08608 : List CellEndpoint := [
  ⟨3815783,4079551⟩,
  ⟨3815725,4079497⟩,
  ⟨3815667,4079443⟩,
  ⟨3815609,4079389⟩,
  ⟨3815551,4079335⟩,
  ⟨3815493,4079280⟩,
  ⟨3815435,4079226⟩,
  ⟨3815377,4079172⟩,
  ⟨3815319,4079118⟩,
  ⟨3815261,4079064⟩,
  ⟨3815203,4079009⟩,
  ⟨3815145,4078955⟩,
  ⟨3815087,4078901⟩,
  ⟨3815029,4078847⟩,
  ⟨3814971,4078793⟩,
  ⟨3814913,4078739⟩,
  ⟨3814855,4078685⟩,
  ⟨3814797,4078630⟩,
  ⟨3814739,4078576⟩,
  ⟨3814681,4078522⟩,
  ⟨3814623,4078468⟩,
  ⟨3814565,4078414⟩,
  ⟨3814507,4078360⟩,
  ⟨3814449,4078306⟩,
  ⟨3814391,4078252⟩,
  ⟨3814333,4078198⟩,
  ⟨3814275,4078144⟩,
  ⟨3814218,4078090⟩,
  ⟨3814160,4078036⟩,
  ⟨3814102,4077981⟩,
  ⟨3814044,4077927⟩,
  ⟨3813986,4077873⟩
]

theorem screenA537900Block08576_08608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08576 screenA537900Boundary08608 screenA537900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8576 screenA537900Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08608_08640 : List CellEndpoint := [
  ⟨3813928,4077819⟩,
  ⟨3813870,4077765⟩,
  ⟨3813812,4077711⟩,
  ⟨3813755,4077657⟩,
  ⟨3813697,4077603⟩,
  ⟨3813639,4077549⟩,
  ⟨3813581,4077495⟩,
  ⟨3813523,4077441⟩,
  ⟨3813465,4077387⟩,
  ⟨3813408,4077333⟩,
  ⟨3813350,4077279⟩,
  ⟨3813292,4077225⟩,
  ⟨3813234,4077171⟩,
  ⟨3813176,4077117⟩,
  ⟨3813119,4077063⟩,
  ⟨3813061,4077009⟩,
  ⟨3813003,4076956⟩,
  ⟨3812945,4076902⟩,
  ⟨3812888,4076848⟩,
  ⟨3812830,4076794⟩,
  ⟨3812772,4076740⟩,
  ⟨3812714,4076686⟩,
  ⟨3812657,4076632⟩,
  ⟨3812599,4076578⟩,
  ⟨3812541,4076524⟩,
  ⟨3812483,4076470⟩,
  ⟨3812426,4076416⟩,
  ⟨3812368,4076362⟩,
  ⟨3812310,4076309⟩,
  ⟨3812253,4076255⟩,
  ⟨3812195,4076201⟩,
  ⟨3812137,4076147⟩
]

theorem screenA537900Block08608_08640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08608 screenA537900Boundary08640 screenA537900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8608 screenA537900Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08640_08672 : List CellEndpoint := [
  ⟨3812079,4076093⟩,
  ⟨3812022,4076039⟩,
  ⟨3811964,4075985⟩,
  ⟨3811906,4075932⟩,
  ⟨3811849,4075878⟩,
  ⟨3811791,4075824⟩,
  ⟨3811733,4075770⟩,
  ⟨3811676,4075716⟩,
  ⟨3811618,4075662⟩,
  ⟨3811561,4075609⟩,
  ⟨3811503,4075555⟩,
  ⟨3811445,4075501⟩,
  ⟨3811388,4075447⟩,
  ⟨3811330,4075393⟩,
  ⟨3811272,4075340⟩,
  ⟨3811215,4075286⟩,
  ⟨3811157,4075232⟩,
  ⟨3811100,4075178⟩,
  ⟨3811042,4075125⟩,
  ⟨3810985,4075071⟩,
  ⟨3810927,4075017⟩,
  ⟨3810869,4074963⟩,
  ⟨3810812,4074910⟩,
  ⟨3810754,4074856⟩,
  ⟨3810697,4074802⟩,
  ⟨3810639,4074748⟩,
  ⟨3810582,4074695⟩,
  ⟨3810524,4074641⟩,
  ⟨3810467,4074587⟩,
  ⟨3810409,4074534⟩,
  ⟨3810352,4074480⟩,
  ⟨3810294,4074426⟩
]

theorem screenA537900Block08640_08672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08640 screenA537900Boundary08672 screenA537900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8640 screenA537900Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08672_08704 : List CellEndpoint := [
  ⟨3810236,4074373⟩,
  ⟨3810179,4074319⟩,
  ⟨3810121,4074265⟩,
  ⟨3810064,4074212⟩,
  ⟨3810007,4074158⟩,
  ⟨3809949,4074104⟩,
  ⟨3809892,4074051⟩,
  ⟨3809834,4073997⟩,
  ⟨3809777,4073943⟩,
  ⟨3809719,4073890⟩,
  ⟨3809662,4073836⟩,
  ⟨3809604,4073782⟩,
  ⟨3809547,4073729⟩,
  ⟨3809489,4073675⟩,
  ⟨3809432,4073622⟩,
  ⟨3809375,4073568⟩,
  ⟨3809317,4073514⟩,
  ⟨3809260,4073461⟩,
  ⟨3809202,4073407⟩,
  ⟨3809145,4073354⟩,
  ⟨3809088,4073300⟩,
  ⟨3809030,4073247⟩,
  ⟨3808973,4073193⟩,
  ⟨3808915,4073139⟩,
  ⟨3808858,4073086⟩,
  ⟨3808801,4073032⟩,
  ⟨3808743,4072979⟩,
  ⟨3808686,4072925⟩,
  ⟨3808629,4072872⟩,
  ⟨3808571,4072818⟩,
  ⟨3808514,4072765⟩,
  ⟨3808457,4072711⟩
]

theorem screenA537900Block08672_08704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08672 screenA537900Boundary08704 screenA537900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8672 screenA537900Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08192_08256 : List CellEndpoint := screenA537900Rows08192_08224++screenA537900Rows08224_08256
theorem screenA537900Block08192_08256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary08256 screenA537900Rows08192_08256 :=
  screenA537900Block08192_08224.append screenA537900Block08224_08256

def screenA537900Rows08256_08320 : List CellEndpoint := screenA537900Rows08256_08288++screenA537900Rows08288_08320
theorem screenA537900Block08256_08320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08256 screenA537900Boundary08320 screenA537900Rows08256_08320 :=
  screenA537900Block08256_08288.append screenA537900Block08288_08320

def screenA537900Rows08192_08320 : List CellEndpoint := screenA537900Rows08192_08256++screenA537900Rows08256_08320
theorem screenA537900Block08192_08320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary08320 screenA537900Rows08192_08320 :=
  screenA537900Block08192_08256.append screenA537900Block08256_08320

def screenA537900Rows08320_08384 : List CellEndpoint := screenA537900Rows08320_08352++screenA537900Rows08352_08384
theorem screenA537900Block08320_08384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08320 screenA537900Boundary08384 screenA537900Rows08320_08384 :=
  screenA537900Block08320_08352.append screenA537900Block08352_08384

def screenA537900Rows08384_08448 : List CellEndpoint := screenA537900Rows08384_08416++screenA537900Rows08416_08448
theorem screenA537900Block08384_08448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08384 screenA537900Boundary08448 screenA537900Rows08384_08448 :=
  screenA537900Block08384_08416.append screenA537900Block08416_08448

def screenA537900Rows08320_08448 : List CellEndpoint := screenA537900Rows08320_08384++screenA537900Rows08384_08448
theorem screenA537900Block08320_08448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08320 screenA537900Boundary08448 screenA537900Rows08320_08448 :=
  screenA537900Block08320_08384.append screenA537900Block08384_08448

def screenA537900Rows08192_08448 : List CellEndpoint := screenA537900Rows08192_08320++screenA537900Rows08320_08448
theorem screenA537900Block08192_08448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary08448 screenA537900Rows08192_08448 :=
  screenA537900Block08192_08320.append screenA537900Block08320_08448

def screenA537900Rows08448_08512 : List CellEndpoint := screenA537900Rows08448_08480++screenA537900Rows08480_08512
theorem screenA537900Block08448_08512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08448 screenA537900Boundary08512 screenA537900Rows08448_08512 :=
  screenA537900Block08448_08480.append screenA537900Block08480_08512

def screenA537900Rows08512_08576 : List CellEndpoint := screenA537900Rows08512_08544++screenA537900Rows08544_08576
theorem screenA537900Block08512_08576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08512 screenA537900Boundary08576 screenA537900Rows08512_08576 :=
  screenA537900Block08512_08544.append screenA537900Block08544_08576

def screenA537900Rows08448_08576 : List CellEndpoint := screenA537900Rows08448_08512++screenA537900Rows08512_08576
theorem screenA537900Block08448_08576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08448 screenA537900Boundary08576 screenA537900Rows08448_08576 :=
  screenA537900Block08448_08512.append screenA537900Block08512_08576

def screenA537900Rows08576_08640 : List CellEndpoint := screenA537900Rows08576_08608++screenA537900Rows08608_08640
theorem screenA537900Block08576_08640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08576 screenA537900Boundary08640 screenA537900Rows08576_08640 :=
  screenA537900Block08576_08608.append screenA537900Block08608_08640

def screenA537900Rows08640_08704 : List CellEndpoint := screenA537900Rows08640_08672++screenA537900Rows08672_08704
theorem screenA537900Block08640_08704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08640 screenA537900Boundary08704 screenA537900Rows08640_08704 :=
  screenA537900Block08640_08672.append screenA537900Block08672_08704

def screenA537900Rows08576_08704 : List CellEndpoint := screenA537900Rows08576_08640++screenA537900Rows08640_08704
theorem screenA537900Block08576_08704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08576 screenA537900Boundary08704 screenA537900Rows08576_08704 :=
  screenA537900Block08576_08640.append screenA537900Block08640_08704

def screenA537900Rows08448_08704 : List CellEndpoint := screenA537900Rows08448_08576++screenA537900Rows08576_08704
theorem screenA537900Block08448_08704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08448 screenA537900Boundary08704 screenA537900Rows08448_08704 :=
  screenA537900Block08448_08576.append screenA537900Block08576_08704

def screenA537900Rows08192_08704 : List CellEndpoint := screenA537900Rows08192_08448++screenA537900Rows08448_08704
theorem screenA537900Block08192_08704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary08704 screenA537900Rows08192_08704 :=
  screenA537900Block08192_08448.append screenA537900Block08448_08704

end V8.RealModel.ScreenGrid
