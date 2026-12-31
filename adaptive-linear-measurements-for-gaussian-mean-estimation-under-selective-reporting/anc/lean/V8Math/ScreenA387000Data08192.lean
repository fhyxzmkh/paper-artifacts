import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows08192_08224 : List CellEndpoint := [
  ⟨3751572,4019030⟩,
  ⟨3751510,4018973⟩,
  ⟨3751449,4018915⟩,
  ⟨3751387,4018858⟩,
  ⟨3751326,4018800⟩,
  ⟨3751264,4018743⟩,
  ⟨3751203,4018685⟩,
  ⟨3751141,4018628⟩,
  ⟨3751080,4018570⟩,
  ⟨3751018,4018513⟩,
  ⟨3750956,4018455⟩,
  ⟨3750895,4018398⟩,
  ⟨3750833,4018340⟩,
  ⟨3750772,4018283⟩,
  ⟨3750710,4018226⟩,
  ⟨3750649,4018168⟩,
  ⟨3750587,4018111⟩,
  ⟨3750526,4018053⟩,
  ⟨3750464,4017996⟩,
  ⟨3750403,4017938⟩,
  ⟨3750342,4017881⟩,
  ⟨3750280,4017824⟩,
  ⟨3750219,4017766⟩,
  ⟨3750157,4017709⟩,
  ⟨3750096,4017651⟩,
  ⟨3750034,4017594⟩,
  ⟨3749973,4017537⟩,
  ⟨3749911,4017479⟩,
  ⟨3749850,4017422⟩,
  ⟨3749789,4017365⟩,
  ⟨3749727,4017307⟩,
  ⟨3749666,4017250⟩
]

theorem screenA387000Block08192_08224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary08224 screenA387000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8192 screenA387000Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08224_08256 : List CellEndpoint := [
  ⟨3749604,4017193⟩,
  ⟨3749543,4017135⟩,
  ⟨3749482,4017078⟩,
  ⟨3749420,4017021⟩,
  ⟨3749359,4016963⟩,
  ⟨3749298,4016906⟩,
  ⟨3749236,4016849⟩,
  ⟨3749175,4016791⟩,
  ⟨3749114,4016734⟩,
  ⟨3749052,4016677⟩,
  ⟨3748991,4016620⟩,
  ⟨3748930,4016562⟩,
  ⟨3748868,4016505⟩,
  ⟨3748807,4016448⟩,
  ⟨3748746,4016391⟩,
  ⟨3748684,4016333⟩,
  ⟨3748623,4016276⟩,
  ⟨3748562,4016219⟩,
  ⟨3748501,4016162⟩,
  ⟨3748439,4016104⟩,
  ⟨3748378,4016047⟩,
  ⟨3748317,4015990⟩,
  ⟨3748256,4015933⟩,
  ⟨3748194,4015876⟩,
  ⟨3748133,4015818⟩,
  ⟨3748072,4015761⟩,
  ⟨3748011,4015704⟩,
  ⟨3747950,4015647⟩,
  ⟨3747888,4015590⟩,
  ⟨3747827,4015533⟩,
  ⟨3747766,4015476⟩,
  ⟨3747705,4015418⟩
]

theorem screenA387000Block08224_08256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08224 screenA387000Boundary08256 screenA387000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8224 screenA387000Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08256_08288 : List CellEndpoint := [
  ⟨3747644,4015361⟩,
  ⟨3747582,4015304⟩,
  ⟨3747521,4015247⟩,
  ⟨3747460,4015190⟩,
  ⟨3747399,4015133⟩,
  ⟨3747338,4015076⟩,
  ⟨3747277,4015019⟩,
  ⟨3747216,4014961⟩,
  ⟨3747154,4014904⟩,
  ⟨3747093,4014847⟩,
  ⟨3747032,4014790⟩,
  ⟨3746971,4014733⟩,
  ⟨3746910,4014676⟩,
  ⟨3746849,4014619⟩,
  ⟨3746788,4014562⟩,
  ⟨3746727,4014505⟩,
  ⟨3746666,4014448⟩,
  ⟨3746605,4014391⟩,
  ⟨3746543,4014334⟩,
  ⟨3746482,4014277⟩,
  ⟨3746421,4014220⟩,
  ⟨3746360,4014163⟩,
  ⟨3746299,4014106⟩,
  ⟨3746238,4014049⟩,
  ⟨3746177,4013992⟩,
  ⟨3746116,4013935⟩,
  ⟨3746055,4013878⟩,
  ⟨3745994,4013821⟩,
  ⟨3745933,4013764⟩,
  ⟨3745872,4013707⟩,
  ⟨3745811,4013650⟩,
  ⟨3745750,4013593⟩
]

theorem screenA387000Block08256_08288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08256 screenA387000Boundary08288 screenA387000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8256 screenA387000Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08288_08320 : List CellEndpoint := [
  ⟨3745689,4013536⟩,
  ⟨3745628,4013479⟩,
  ⟨3745567,4013422⟩,
  ⟨3745506,4013365⟩,
  ⟨3745445,4013309⟩,
  ⟨3745384,4013252⟩,
  ⟨3745323,4013195⟩,
  ⟨3745263,4013138⟩,
  ⟨3745202,4013081⟩,
  ⟨3745141,4013024⟩,
  ⟨3745080,4012967⟩,
  ⟨3745019,4012910⟩,
  ⟨3744958,4012853⟩,
  ⟨3744897,4012797⟩,
  ⟨3744836,4012740⟩,
  ⟨3744775,4012683⟩,
  ⟨3744714,4012626⟩,
  ⟨3744653,4012569⟩,
  ⟨3744593,4012512⟩,
  ⟨3744532,4012456⟩,
  ⟨3744471,4012399⟩,
  ⟨3744410,4012342⟩,
  ⟨3744349,4012285⟩,
  ⟨3744288,4012228⟩,
  ⟨3744227,4012172⟩,
  ⟨3744167,4012115⟩,
  ⟨3744106,4012058⟩,
  ⟨3744045,4012001⟩,
  ⟨3743984,4011944⟩,
  ⟨3743923,4011888⟩,
  ⟨3743863,4011831⟩,
  ⟨3743802,4011774⟩
]

theorem screenA387000Block08288_08320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08288 screenA387000Boundary08320 screenA387000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8288 screenA387000Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08320_08352 : List CellEndpoint := [
  ⟨3743741,4011717⟩,
  ⟨3743680,4011661⟩,
  ⟨3743619,4011604⟩,
  ⟨3743559,4011547⟩,
  ⟨3743498,4011491⟩,
  ⟨3743437,4011434⟩,
  ⟨3743376,4011377⟩,
  ⟨3743316,4011320⟩,
  ⟨3743255,4011264⟩,
  ⟨3743194,4011207⟩,
  ⟨3743133,4011150⟩,
  ⟨3743073,4011094⟩,
  ⟨3743012,4011037⟩,
  ⟨3742951,4010980⟩,
  ⟨3742891,4010924⟩,
  ⟨3742830,4010867⟩,
  ⟨3742769,4010810⟩,
  ⟨3742709,4010754⟩,
  ⟨3742648,4010697⟩,
  ⟨3742587,4010641⟩,
  ⟨3742527,4010584⟩,
  ⟨3742466,4010527⟩,
  ⟨3742405,4010471⟩,
  ⟨3742345,4010414⟩,
  ⟨3742284,4010358⟩,
  ⟨3742223,4010301⟩,
  ⟨3742163,4010244⟩,
  ⟨3742102,4010188⟩,
  ⟨3742041,4010131⟩,
  ⟨3741981,4010075⟩,
  ⟨3741920,4010018⟩,
  ⟨3741860,4009962⟩
]

theorem screenA387000Block08320_08352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08320 screenA387000Boundary08352 screenA387000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8320 screenA387000Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08352_08384 : List CellEndpoint := [
  ⟨3741799,4009905⟩,
  ⟨3741739,4009848⟩,
  ⟨3741678,4009792⟩,
  ⟨3741617,4009735⟩,
  ⟨3741557,4009679⟩,
  ⟨3741496,4009622⟩,
  ⟨3741436,4009566⟩,
  ⟨3741375,4009509⟩,
  ⟨3741315,4009453⟩,
  ⟨3741254,4009396⟩,
  ⟨3741194,4009340⟩,
  ⟨3741133,4009283⟩,
  ⟨3741073,4009227⟩,
  ⟨3741012,4009170⟩,
  ⟨3740952,4009114⟩,
  ⟨3740891,4009058⟩,
  ⟨3740831,4009001⟩,
  ⟨3740770,4008945⟩,
  ⟨3740710,4008888⟩,
  ⟨3740649,4008832⟩,
  ⟨3740589,4008775⟩,
  ⟨3740528,4008719⟩,
  ⟨3740468,4008663⟩,
  ⟨3740407,4008606⟩,
  ⟨3740347,4008550⟩,
  ⟨3740286,4008493⟩,
  ⟨3740226,4008437⟩,
  ⟨3740166,4008381⟩,
  ⟨3740105,4008324⟩,
  ⟨3740045,4008268⟩,
  ⟨3739984,4008211⟩,
  ⟨3739924,4008155⟩
]

theorem screenA387000Block08352_08384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08352 screenA387000Boundary08384 screenA387000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8352 screenA387000Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08384_08416 : List CellEndpoint := [
  ⟨3739864,4008099⟩,
  ⟨3739803,4008042⟩,
  ⟨3739743,4007986⟩,
  ⟨3739683,4007930⟩,
  ⟨3739622,4007873⟩,
  ⟨3739562,4007817⟩,
  ⟨3739501,4007761⟩,
  ⟨3739441,4007704⟩,
  ⟨3739381,4007648⟩,
  ⟨3739320,4007592⟩,
  ⟨3739260,4007535⟩,
  ⟨3739200,4007479⟩,
  ⟨3739140,4007423⟩,
  ⟨3739079,4007367⟩,
  ⟨3739019,4007310⟩,
  ⟨3738959,4007254⟩,
  ⟨3738898,4007198⟩,
  ⟨3738838,4007142⟩,
  ⟨3738778,4007085⟩,
  ⟨3738718,4007029⟩,
  ⟨3738657,4006973⟩,
  ⟨3738597,4006917⟩,
  ⟨3738537,4006860⟩,
  ⟨3738476,4006804⟩,
  ⟨3738416,4006748⟩,
  ⟨3738356,4006692⟩,
  ⟨3738296,4006636⟩,
  ⟨3738236,4006579⟩,
  ⟨3738175,4006523⟩,
  ⟨3738115,4006467⟩,
  ⟨3738055,4006411⟩,
  ⟨3737995,4006355⟩
]

theorem screenA387000Block08384_08416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08384 screenA387000Boundary08416 screenA387000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8384 screenA387000Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08416_08448 : List CellEndpoint := [
  ⟨3737934,4006299⟩,
  ⟨3737874,4006242⟩,
  ⟨3737814,4006186⟩,
  ⟨3737754,4006130⟩,
  ⟨3737694,4006074⟩,
  ⟨3737634,4006018⟩,
  ⟨3737573,4005962⟩,
  ⟨3737513,4005906⟩,
  ⟨3737453,4005849⟩,
  ⟨3737393,4005793⟩,
  ⟨3737333,4005737⟩,
  ⟨3737273,4005681⟩,
  ⟨3737212,4005625⟩,
  ⟨3737152,4005569⟩,
  ⟨3737092,4005513⟩,
  ⟨3737032,4005457⟩,
  ⟨3736972,4005401⟩,
  ⟨3736912,4005345⟩,
  ⟨3736852,4005289⟩,
  ⟨3736792,4005233⟩,
  ⟨3736732,4005177⟩,
  ⟨3736672,4005121⟩,
  ⟨3736611,4005064⟩,
  ⟨3736551,4005008⟩,
  ⟨3736491,4004952⟩,
  ⟨3736431,4004896⟩,
  ⟨3736371,4004840⟩,
  ⟨3736311,4004784⟩,
  ⟨3736251,4004728⟩,
  ⟨3736191,4004672⟩,
  ⟨3736131,4004616⟩,
  ⟨3736071,4004560⟩
]

theorem screenA387000Block08416_08448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08416 screenA387000Boundary08448 screenA387000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8416 screenA387000Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08448_08480 : List CellEndpoint := [
  ⟨3736011,4004505⟩,
  ⟨3735951,4004449⟩,
  ⟨3735891,4004393⟩,
  ⟨3735831,4004337⟩,
  ⟨3735771,4004281⟩,
  ⟨3735711,4004225⟩,
  ⟨3735651,4004169⟩,
  ⟨3735591,4004113⟩,
  ⟨3735531,4004057⟩,
  ⟨3735471,4004001⟩,
  ⟨3735411,4003945⟩,
  ⟨3735351,4003889⟩,
  ⟨3735291,4003833⟩,
  ⟨3735232,4003777⟩,
  ⟨3735172,4003722⟩,
  ⟨3735112,4003666⟩,
  ⟨3735052,4003610⟩,
  ⟨3734992,4003554⟩,
  ⟨3734932,4003498⟩,
  ⟨3734872,4003442⟩,
  ⟨3734812,4003386⟩,
  ⟨3734752,4003330⟩,
  ⟨3734692,4003275⟩,
  ⟨3734633,4003219⟩,
  ⟨3734573,4003163⟩,
  ⟨3734513,4003107⟩,
  ⟨3734453,4003051⟩,
  ⟨3734393,4002996⟩,
  ⟨3734333,4002940⟩,
  ⟨3734274,4002884⟩,
  ⟨3734214,4002828⟩,
  ⟨3734154,4002772⟩
]

theorem screenA387000Block08448_08480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08448 screenA387000Boundary08480 screenA387000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8448 screenA387000Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08480_08512 : List CellEndpoint := [
  ⟨3734094,4002717⟩,
  ⟨3734034,4002661⟩,
  ⟨3733974,4002605⟩,
  ⟨3733915,4002549⟩,
  ⟨3733855,4002493⟩,
  ⟨3733795,4002438⟩,
  ⟨3733735,4002382⟩,
  ⟨3733676,4002326⟩,
  ⟨3733616,4002270⟩,
  ⟨3733556,4002215⟩,
  ⟨3733496,4002159⟩,
  ⟨3733437,4002103⟩,
  ⟨3733377,4002048⟩,
  ⟨3733317,4001992⟩,
  ⟨3733257,4001936⟩,
  ⟨3733198,4001880⟩,
  ⟨3733138,4001825⟩,
  ⟨3733078,4001769⟩,
  ⟨3733019,4001713⟩,
  ⟨3732959,4001658⟩,
  ⟨3732899,4001602⟩,
  ⟨3732839,4001546⟩,
  ⟨3732780,4001491⟩,
  ⟨3732720,4001435⟩,
  ⟨3732660,4001380⟩,
  ⟨3732601,4001324⟩,
  ⟨3732541,4001268⟩,
  ⟨3732481,4001213⟩,
  ⟨3732422,4001157⟩,
  ⟨3732362,4001101⟩,
  ⟨3732303,4001046⟩,
  ⟨3732243,4000990⟩
]

theorem screenA387000Block08480_08512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08480 screenA387000Boundary08512 screenA387000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8480 screenA387000Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08512_08544 : List CellEndpoint := [
  ⟨3732183,4000935⟩,
  ⟨3732124,4000879⟩,
  ⟨3732064,4000823⟩,
  ⟨3732005,4000768⟩,
  ⟨3731945,4000712⟩,
  ⟨3731885,4000657⟩,
  ⟨3731826,4000601⟩,
  ⟨3731766,4000546⟩,
  ⟨3731707,4000490⟩,
  ⟨3731647,4000434⟩,
  ⟨3731587,4000379⟩,
  ⟨3731528,4000323⟩,
  ⟨3731468,4000268⟩,
  ⟨3731409,4000212⟩,
  ⟨3731349,4000157⟩,
  ⟨3731290,4000101⟩,
  ⟨3731230,4000046⟩,
  ⟨3731171,3999990⟩,
  ⟨3731111,3999935⟩,
  ⟨3731052,3999879⟩,
  ⟨3730992,3999824⟩,
  ⟨3730933,3999768⟩,
  ⟨3730873,3999713⟩,
  ⟨3730814,3999657⟩,
  ⟨3730754,3999602⟩,
  ⟨3730695,3999547⟩,
  ⟨3730635,3999491⟩,
  ⟨3730576,3999436⟩,
  ⟨3730516,3999380⟩,
  ⟨3730457,3999325⟩,
  ⟨3730397,3999269⟩,
  ⟨3730338,3999214⟩
]

theorem screenA387000Block08512_08544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08512 screenA387000Boundary08544 screenA387000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8512 screenA387000Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08544_08576 : List CellEndpoint := [
  ⟨3730278,3999159⟩,
  ⟨3730219,3999103⟩,
  ⟨3730160,3999048⟩,
  ⟨3730100,3998992⟩,
  ⟨3730041,3998937⟩,
  ⟨3729981,3998882⟩,
  ⟨3729922,3998826⟩,
  ⟨3729863,3998771⟩,
  ⟨3729803,3998716⟩,
  ⟨3729744,3998660⟩,
  ⟨3729684,3998605⟩,
  ⟨3729625,3998549⟩,
  ⟨3729566,3998494⟩,
  ⟨3729506,3998439⟩,
  ⟨3729447,3998383⟩,
  ⟨3729387,3998328⟩,
  ⟨3729328,3998273⟩,
  ⟨3729269,3998218⟩,
  ⟨3729209,3998162⟩,
  ⟨3729150,3998107⟩,
  ⟨3729091,3998052⟩,
  ⟨3729031,3997996⟩,
  ⟨3728972,3997941⟩,
  ⟨3728913,3997886⟩,
  ⟨3728854,3997830⟩,
  ⟨3728794,3997775⟩,
  ⟨3728735,3997720⟩,
  ⟨3728676,3997665⟩,
  ⟨3728616,3997609⟩,
  ⟨3728557,3997554⟩,
  ⟨3728498,3997499⟩,
  ⟨3728439,3997444⟩
]

theorem screenA387000Block08544_08576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08544 screenA387000Boundary08576 screenA387000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8544 screenA387000Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08576_08608 : List CellEndpoint := [
  ⟨3728379,3997389⟩,
  ⟨3728320,3997333⟩,
  ⟨3728261,3997278⟩,
  ⟨3728202,3997223⟩,
  ⟨3728142,3997168⟩,
  ⟨3728083,3997112⟩,
  ⟨3728024,3997057⟩,
  ⟨3727965,3997002⟩,
  ⟨3727906,3996947⟩,
  ⟨3727846,3996892⟩,
  ⟨3727787,3996837⟩,
  ⟨3727728,3996781⟩,
  ⟨3727669,3996726⟩,
  ⟨3727610,3996671⟩,
  ⟨3727550,3996616⟩,
  ⟨3727491,3996561⟩,
  ⟨3727432,3996506⟩,
  ⟨3727373,3996451⟩,
  ⟨3727314,3996395⟩,
  ⟨3727255,3996340⟩,
  ⟨3727196,3996285⟩,
  ⟨3727136,3996230⟩,
  ⟨3727077,3996175⟩,
  ⟨3727018,3996120⟩,
  ⟨3726959,3996065⟩,
  ⟨3726900,3996010⟩,
  ⟨3726841,3995955⟩,
  ⟨3726782,3995900⟩,
  ⟨3726723,3995845⟩,
  ⟨3726664,3995790⟩,
  ⟨3726605,3995734⟩,
  ⟨3726546,3995679⟩
]

theorem screenA387000Block08576_08608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08576 screenA387000Boundary08608 screenA387000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8576 screenA387000Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08608_08640 : List CellEndpoint := [
  ⟨3726486,3995624⟩,
  ⟨3726427,3995569⟩,
  ⟨3726368,3995514⟩,
  ⟨3726309,3995459⟩,
  ⟨3726250,3995404⟩,
  ⟨3726191,3995349⟩,
  ⟨3726132,3995294⟩,
  ⟨3726073,3995239⟩,
  ⟨3726014,3995184⟩,
  ⟨3725955,3995129⟩,
  ⟨3725896,3995074⟩,
  ⟨3725837,3995019⟩,
  ⟨3725778,3994964⟩,
  ⟨3725719,3994909⟩,
  ⟨3725660,3994854⟩,
  ⟨3725601,3994799⟩,
  ⟨3725542,3994744⟩,
  ⟨3725483,3994690⟩,
  ⟨3725424,3994635⟩,
  ⟨3725365,3994580⟩,
  ⟨3725306,3994525⟩,
  ⟨3725247,3994470⟩,
  ⟨3725189,3994415⟩,
  ⟨3725130,3994360⟩,
  ⟨3725071,3994305⟩,
  ⟨3725012,3994250⟩,
  ⟨3724953,3994195⟩,
  ⟨3724894,3994140⟩,
  ⟨3724835,3994086⟩,
  ⟨3724776,3994031⟩,
  ⟨3724717,3993976⟩,
  ⟨3724658,3993921⟩
]

theorem screenA387000Block08608_08640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08608 screenA387000Boundary08640 screenA387000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8608 screenA387000Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08640_08672 : List CellEndpoint := [
  ⟨3724599,3993866⟩,
  ⟨3724541,3993811⟩,
  ⟨3724482,3993756⟩,
  ⟨3724423,3993701⟩,
  ⟨3724364,3993647⟩,
  ⟨3724305,3993592⟩,
  ⟨3724246,3993537⟩,
  ⟨3724187,3993482⟩,
  ⟨3724129,3993427⟩,
  ⟨3724070,3993373⟩,
  ⟨3724011,3993318⟩,
  ⟨3723952,3993263⟩,
  ⟨3723893,3993208⟩,
  ⟨3723835,3993153⟩,
  ⟨3723776,3993099⟩,
  ⟨3723717,3993044⟩,
  ⟨3723658,3992989⟩,
  ⟨3723599,3992934⟩,
  ⟨3723541,3992880⟩,
  ⟨3723482,3992825⟩,
  ⟨3723423,3992770⟩,
  ⟨3723364,3992715⟩,
  ⟨3723306,3992661⟩,
  ⟨3723247,3992606⟩,
  ⟨3723188,3992551⟩,
  ⟨3723129,3992496⟩,
  ⟨3723071,3992442⟩,
  ⟨3723012,3992387⟩,
  ⟨3722953,3992332⟩,
  ⟨3722894,3992278⟩,
  ⟨3722836,3992223⟩,
  ⟨3722777,3992168⟩
]

theorem screenA387000Block08640_08672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08640 screenA387000Boundary08672 screenA387000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8640 screenA387000Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08672_08704 : List CellEndpoint := [
  ⟨3722718,3992114⟩,
  ⟨3722660,3992059⟩,
  ⟨3722601,3992004⟩,
  ⟨3722542,3991950⟩,
  ⟨3722484,3991895⟩,
  ⟨3722425,3991840⟩,
  ⟨3722366,3991786⟩,
  ⟨3722308,3991731⟩,
  ⟨3722249,3991676⟩,
  ⟨3722190,3991622⟩,
  ⟨3722132,3991567⟩,
  ⟨3722073,3991512⟩,
  ⟨3722014,3991458⟩,
  ⟨3721956,3991403⟩,
  ⟨3721897,3991349⟩,
  ⟨3721838,3991294⟩,
  ⟨3721780,3991239⟩,
  ⟨3721721,3991185⟩,
  ⟨3721663,3991130⟩,
  ⟨3721604,3991076⟩,
  ⟨3721545,3991021⟩,
  ⟨3721487,3990967⟩,
  ⟨3721428,3990912⟩,
  ⟨3721370,3990857⟩,
  ⟨3721311,3990803⟩,
  ⟨3721253,3990748⟩,
  ⟨3721194,3990694⟩,
  ⟨3721135,3990639⟩,
  ⟨3721077,3990585⟩,
  ⟨3721018,3990530⟩,
  ⟨3720960,3990476⟩,
  ⟨3720901,3990421⟩
]

theorem screenA387000Block08672_08704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08672 screenA387000Boundary08704 screenA387000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8672 screenA387000Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08192_08256 : List CellEndpoint := screenA387000Rows08192_08224++screenA387000Rows08224_08256
theorem screenA387000Block08192_08256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary08256 screenA387000Rows08192_08256 :=
  screenA387000Block08192_08224.append screenA387000Block08224_08256

def screenA387000Rows08256_08320 : List CellEndpoint := screenA387000Rows08256_08288++screenA387000Rows08288_08320
theorem screenA387000Block08256_08320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08256 screenA387000Boundary08320 screenA387000Rows08256_08320 :=
  screenA387000Block08256_08288.append screenA387000Block08288_08320

def screenA387000Rows08192_08320 : List CellEndpoint := screenA387000Rows08192_08256++screenA387000Rows08256_08320
theorem screenA387000Block08192_08320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary08320 screenA387000Rows08192_08320 :=
  screenA387000Block08192_08256.append screenA387000Block08256_08320

def screenA387000Rows08320_08384 : List CellEndpoint := screenA387000Rows08320_08352++screenA387000Rows08352_08384
theorem screenA387000Block08320_08384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08320 screenA387000Boundary08384 screenA387000Rows08320_08384 :=
  screenA387000Block08320_08352.append screenA387000Block08352_08384

def screenA387000Rows08384_08448 : List CellEndpoint := screenA387000Rows08384_08416++screenA387000Rows08416_08448
theorem screenA387000Block08384_08448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08384 screenA387000Boundary08448 screenA387000Rows08384_08448 :=
  screenA387000Block08384_08416.append screenA387000Block08416_08448

def screenA387000Rows08320_08448 : List CellEndpoint := screenA387000Rows08320_08384++screenA387000Rows08384_08448
theorem screenA387000Block08320_08448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08320 screenA387000Boundary08448 screenA387000Rows08320_08448 :=
  screenA387000Block08320_08384.append screenA387000Block08384_08448

def screenA387000Rows08192_08448 : List CellEndpoint := screenA387000Rows08192_08320++screenA387000Rows08320_08448
theorem screenA387000Block08192_08448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary08448 screenA387000Rows08192_08448 :=
  screenA387000Block08192_08320.append screenA387000Block08320_08448

def screenA387000Rows08448_08512 : List CellEndpoint := screenA387000Rows08448_08480++screenA387000Rows08480_08512
theorem screenA387000Block08448_08512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08448 screenA387000Boundary08512 screenA387000Rows08448_08512 :=
  screenA387000Block08448_08480.append screenA387000Block08480_08512

def screenA387000Rows08512_08576 : List CellEndpoint := screenA387000Rows08512_08544++screenA387000Rows08544_08576
theorem screenA387000Block08512_08576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08512 screenA387000Boundary08576 screenA387000Rows08512_08576 :=
  screenA387000Block08512_08544.append screenA387000Block08544_08576

def screenA387000Rows08448_08576 : List CellEndpoint := screenA387000Rows08448_08512++screenA387000Rows08512_08576
theorem screenA387000Block08448_08576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08448 screenA387000Boundary08576 screenA387000Rows08448_08576 :=
  screenA387000Block08448_08512.append screenA387000Block08512_08576

def screenA387000Rows08576_08640 : List CellEndpoint := screenA387000Rows08576_08608++screenA387000Rows08608_08640
theorem screenA387000Block08576_08640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08576 screenA387000Boundary08640 screenA387000Rows08576_08640 :=
  screenA387000Block08576_08608.append screenA387000Block08608_08640

def screenA387000Rows08640_08704 : List CellEndpoint := screenA387000Rows08640_08672++screenA387000Rows08672_08704
theorem screenA387000Block08640_08704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08640 screenA387000Boundary08704 screenA387000Rows08640_08704 :=
  screenA387000Block08640_08672.append screenA387000Block08672_08704

def screenA387000Rows08576_08704 : List CellEndpoint := screenA387000Rows08576_08640++screenA387000Rows08640_08704
theorem screenA387000Block08576_08704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08576 screenA387000Boundary08704 screenA387000Rows08576_08704 :=
  screenA387000Block08576_08640.append screenA387000Block08640_08704

def screenA387000Rows08448_08704 : List CellEndpoint := screenA387000Rows08448_08576++screenA387000Rows08576_08704
theorem screenA387000Block08448_08704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08448 screenA387000Boundary08704 screenA387000Rows08448_08704 :=
  screenA387000Block08448_08576.append screenA387000Block08576_08704

def screenA387000Rows08192_08704 : List CellEndpoint := screenA387000Rows08192_08448++screenA387000Rows08448_08704
theorem screenA387000Block08192_08704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary08704 screenA387000Rows08192_08704 :=
  screenA387000Block08192_08448.append screenA387000Block08448_08704

end V8.RealModel.ScreenGrid
