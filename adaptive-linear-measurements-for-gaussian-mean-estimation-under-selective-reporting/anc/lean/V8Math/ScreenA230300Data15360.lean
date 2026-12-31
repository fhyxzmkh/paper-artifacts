import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows15360_15392 : List CellEndpoint := [
  ⟨3260906,3569399⟩,
  ⟨3260867,3569365⟩,
  ⟨3260828,3569331⟩,
  ⟨3260789,3569297⟩,
  ⟨3260750,3569263⟩,
  ⟨3260712,3569229⟩,
  ⟨3260673,3569195⟩,
  ⟨3260634,3569161⟩,
  ⟨3260595,3569127⟩,
  ⟨3260556,3569092⟩,
  ⟨3260517,3569058⟩,
  ⟨3260479,3569024⟩,
  ⟨3260440,3568990⟩,
  ⟨3260401,3568956⟩,
  ⟨3260362,3568922⟩,
  ⟨3260323,3568888⟩,
  ⟨3260285,3568854⟩,
  ⟨3260246,3568820⟩,
  ⟨3260207,3568786⟩,
  ⟨3260168,3568752⟩,
  ⟨3260129,3568718⟩,
  ⟨3260091,3568683⟩,
  ⟨3260052,3568649⟩,
  ⟨3260013,3568615⟩,
  ⟨3259974,3568581⟩,
  ⟨3259935,3568547⟩,
  ⟨3259897,3568513⟩,
  ⟨3259858,3568479⟩,
  ⟨3259819,3568445⟩,
  ⟨3259780,3568411⟩,
  ⟨3259742,3568377⟩,
  ⟨3259703,3568343⟩
]

theorem screenA230300Block15360_15392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary15392 screenA230300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15360 screenA230300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15392_15424 : List CellEndpoint := [
  ⟨3259664,3568309⟩,
  ⟨3259625,3568275⟩,
  ⟨3259587,3568241⟩,
  ⟨3259548,3568207⟩,
  ⟨3259509,3568173⟩,
  ⟨3259470,3568139⟩,
  ⟨3259431,3568105⟩,
  ⟨3259393,3568070⟩,
  ⟨3259354,3568036⟩,
  ⟨3259315,3568002⟩,
  ⟨3259276,3567968⟩,
  ⟨3259238,3567934⟩,
  ⟨3259199,3567900⟩,
  ⟨3259160,3567866⟩,
  ⟨3259121,3567832⟩,
  ⟨3259083,3567798⟩,
  ⟨3259044,3567764⟩,
  ⟨3259005,3567730⟩,
  ⟨3258967,3567696⟩,
  ⟨3258928,3567662⟩,
  ⟨3258889,3567628⟩,
  ⟨3258850,3567594⟩,
  ⟨3258812,3567560⟩,
  ⟨3258773,3567526⟩,
  ⟨3258734,3567492⟩,
  ⟨3258695,3567458⟩,
  ⟨3258657,3567424⟩,
  ⟨3258618,3567390⟩,
  ⟨3258579,3567356⟩,
  ⟨3258541,3567322⟩,
  ⟨3258502,3567288⟩,
  ⟨3258463,3567254⟩
]

theorem screenA230300Block15392_15424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15392 screenA230300Boundary15424 screenA230300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15392 screenA230300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15424_15456 : List CellEndpoint := [
  ⟨3258424,3567220⟩,
  ⟨3258386,3567186⟩,
  ⟨3258347,3567152⟩,
  ⟨3258308,3567118⟩,
  ⟨3258270,3567084⟩,
  ⟨3258231,3567050⟩,
  ⟨3258192,3567016⟩,
  ⟨3258154,3566982⟩,
  ⟨3258115,3566948⟩,
  ⟨3258076,3566914⟩,
  ⟨3258037,3566880⟩,
  ⟨3257999,3566846⟩,
  ⟨3257960,3566812⟩,
  ⟨3257921,3566778⟩,
  ⟨3257883,3566744⟩,
  ⟨3257844,3566710⟩,
  ⟨3257805,3566677⟩,
  ⟨3257767,3566643⟩,
  ⟨3257728,3566609⟩,
  ⟨3257689,3566575⟩,
  ⟨3257651,3566541⟩,
  ⟨3257612,3566507⟩,
  ⟨3257573,3566473⟩,
  ⟨3257535,3566439⟩,
  ⟨3257496,3566405⟩,
  ⟨3257457,3566371⟩,
  ⟨3257419,3566337⟩,
  ⟨3257380,3566303⟩,
  ⟨3257341,3566269⟩,
  ⟨3257303,3566235⟩,
  ⟨3257264,3566201⟩,
  ⟨3257225,3566167⟩
]

theorem screenA230300Block15424_15456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15424 screenA230300Boundary15456 screenA230300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15424 screenA230300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15456_15488 : List CellEndpoint := [
  ⟨3257187,3566133⟩,
  ⟨3257148,3566099⟩,
  ⟨3257110,3566066⟩,
  ⟨3257071,3566032⟩,
  ⟨3257032,3565998⟩,
  ⟨3256994,3565964⟩,
  ⟨3256955,3565930⟩,
  ⟨3256916,3565896⟩,
  ⟨3256878,3565862⟩,
  ⟨3256839,3565828⟩,
  ⟨3256800,3565794⟩,
  ⟨3256762,3565760⟩,
  ⟨3256723,3565726⟩,
  ⟨3256685,3565692⟩,
  ⟨3256646,3565659⟩,
  ⟨3256607,3565625⟩,
  ⟨3256569,3565591⟩,
  ⟨3256530,3565557⟩,
  ⟨3256492,3565523⟩,
  ⟨3256453,3565489⟩,
  ⟨3256414,3565455⟩,
  ⟨3256376,3565421⟩,
  ⟨3256337,3565387⟩,
  ⟨3256299,3565354⟩,
  ⟨3256260,3565320⟩,
  ⟨3256221,3565286⟩,
  ⟨3256183,3565252⟩,
  ⟨3256144,3565218⟩,
  ⟨3256106,3565184⟩,
  ⟨3256067,3565150⟩,
  ⟨3256028,3565116⟩,
  ⟨3255990,3565083⟩
]

theorem screenA230300Block15456_15488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15456 screenA230300Boundary15488 screenA230300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15456 screenA230300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15488_15520 : List CellEndpoint := [
  ⟨3255951,3565049⟩,
  ⟨3255913,3565015⟩,
  ⟨3255874,3564981⟩,
  ⟨3255835,3564947⟩,
  ⟨3255797,3564913⟩,
  ⟨3255758,3564879⟩,
  ⟨3255720,3564845⟩,
  ⟨3255681,3564812⟩,
  ⟨3255643,3564778⟩,
  ⟨3255604,3564744⟩,
  ⟨3255565,3564710⟩,
  ⟨3255527,3564676⟩,
  ⟨3255488,3564642⟩,
  ⟨3255450,3564609⟩,
  ⟨3255411,3564575⟩,
  ⟨3255373,3564541⟩,
  ⟨3255334,3564507⟩,
  ⟨3255295,3564473⟩,
  ⟨3255257,3564439⟩,
  ⟨3255218,3564405⟩,
  ⟨3255180,3564372⟩,
  ⟨3255141,3564338⟩,
  ⟨3255103,3564304⟩,
  ⟨3255064,3564270⟩,
  ⟨3255026,3564236⟩,
  ⟨3254987,3564203⟩,
  ⟨3254948,3564169⟩,
  ⟨3254910,3564135⟩,
  ⟨3254871,3564101⟩,
  ⟨3254833,3564067⟩,
  ⟨3254794,3564033⟩,
  ⟨3254756,3564000⟩
]

theorem screenA230300Block15488_15520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15488 screenA230300Boundary15520 screenA230300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15488 screenA230300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15520_15552 : List CellEndpoint := [
  ⟨3254717,3563966⟩,
  ⟨3254679,3563932⟩,
  ⟨3254640,3563898⟩,
  ⟨3254602,3563864⟩,
  ⟨3254563,3563831⟩,
  ⟨3254525,3563797⟩,
  ⟨3254486,3563763⟩,
  ⟨3254448,3563729⟩,
  ⟨3254409,3563695⟩,
  ⟨3254371,3563662⟩,
  ⟨3254332,3563628⟩,
  ⟨3254294,3563594⟩,
  ⟨3254255,3563560⟩,
  ⟨3254216,3563526⟩,
  ⟨3254178,3563493⟩,
  ⟨3254139,3563459⟩,
  ⟨3254101,3563425⟩,
  ⟨3254062,3563391⟩,
  ⟨3254024,3563358⟩,
  ⟨3253985,3563324⟩,
  ⟨3253947,3563290⟩,
  ⟨3253909,3563256⟩,
  ⟨3253870,3563223⟩,
  ⟨3253832,3563189⟩,
  ⟨3253793,3563155⟩,
  ⟨3253755,3563121⟩,
  ⟨3253716,3563087⟩,
  ⟨3253678,3563054⟩,
  ⟨3253639,3563020⟩,
  ⟨3253601,3562986⟩,
  ⟨3253562,3562952⟩,
  ⟨3253524,3562919⟩
]

theorem screenA230300Block15520_15552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15520 screenA230300Boundary15552 screenA230300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15520 screenA230300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15552_15584 : List CellEndpoint := [
  ⟨3253485,3562885⟩,
  ⟨3253447,3562851⟩,
  ⟨3253408,3562817⟩,
  ⟨3253370,3562784⟩,
  ⟨3253331,3562750⟩,
  ⟨3253293,3562716⟩,
  ⟨3253254,3562683⟩,
  ⟨3253216,3562649⟩,
  ⟨3253178,3562615⟩,
  ⟨3253139,3562581⟩,
  ⟨3253101,3562548⟩,
  ⟨3253062,3562514⟩,
  ⟨3253024,3562480⟩,
  ⟨3252985,3562446⟩,
  ⟨3252947,3562413⟩,
  ⟨3252908,3562379⟩,
  ⟨3252870,3562345⟩,
  ⟨3252832,3562312⟩,
  ⟨3252793,3562278⟩,
  ⟨3252755,3562244⟩,
  ⟨3252716,3562210⟩,
  ⟨3252678,3562177⟩,
  ⟨3252639,3562143⟩,
  ⟨3252601,3562109⟩,
  ⟨3252563,3562076⟩,
  ⟨3252524,3562042⟩,
  ⟨3252486,3562008⟩,
  ⟨3252447,3561974⟩,
  ⟨3252409,3561941⟩,
  ⟨3252370,3561907⟩,
  ⟨3252332,3561873⟩,
  ⟨3252294,3561840⟩
]

theorem screenA230300Block15552_15584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15552 screenA230300Boundary15584 screenA230300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15552 screenA230300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15584_15616 : List CellEndpoint := [
  ⟨3252255,3561806⟩,
  ⟨3252217,3561772⟩,
  ⟨3252178,3561739⟩,
  ⟨3252140,3561705⟩,
  ⟨3252102,3561671⟩,
  ⟨3252063,3561638⟩,
  ⟨3252025,3561604⟩,
  ⟨3251986,3561570⟩,
  ⟨3251948,3561537⟩,
  ⟨3251910,3561503⟩,
  ⟨3251871,3561469⟩,
  ⟨3251833,3561436⟩,
  ⟨3251794,3561402⟩,
  ⟨3251756,3561368⟩,
  ⟨3251718,3561335⟩,
  ⟨3251679,3561301⟩,
  ⟨3251641,3561267⟩,
  ⟨3251602,3561234⟩,
  ⟨3251564,3561200⟩,
  ⟨3251526,3561166⟩,
  ⟨3251487,3561133⟩,
  ⟨3251449,3561099⟩,
  ⟨3251411,3561065⟩,
  ⟨3251372,3561032⟩,
  ⟨3251334,3560998⟩,
  ⟨3251295,3560964⟩,
  ⟨3251257,3560931⟩,
  ⟨3251219,3560897⟩,
  ⟨3251180,3560864⟩,
  ⟨3251142,3560830⟩,
  ⟨3251104,3560796⟩,
  ⟨3251065,3560763⟩
]

theorem screenA230300Block15584_15616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15584 screenA230300Boundary15616 screenA230300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15584 screenA230300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15616_15648 : List CellEndpoint := [
  ⟨3251027,3560729⟩,
  ⟨3250989,3560695⟩,
  ⟨3250950,3560662⟩,
  ⟨3250912,3560628⟩,
  ⟨3250874,3560595⟩,
  ⟨3250835,3560561⟩,
  ⟨3250797,3560527⟩,
  ⟨3250759,3560494⟩,
  ⟨3250720,3560460⟩,
  ⟨3250682,3560426⟩,
  ⟨3250644,3560393⟩,
  ⟨3250605,3560359⟩,
  ⟨3250567,3560326⟩,
  ⟨3250529,3560292⟩,
  ⟨3250490,3560258⟩,
  ⟨3250452,3560225⟩,
  ⟨3250414,3560191⟩,
  ⟨3250375,3560158⟩,
  ⟨3250337,3560124⟩,
  ⟨3250299,3560090⟩,
  ⟨3250260,3560057⟩,
  ⟨3250222,3560023⟩,
  ⟨3250184,3559990⟩,
  ⟨3250145,3559956⟩,
  ⟨3250107,3559923⟩,
  ⟨3250069,3559889⟩,
  ⟨3250030,3559855⟩,
  ⟨3249992,3559822⟩,
  ⟨3249954,3559788⟩,
  ⟨3249915,3559755⟩,
  ⟨3249877,3559721⟩,
  ⟨3249839,3559687⟩
]

theorem screenA230300Block15616_15648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15616 screenA230300Boundary15648 screenA230300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15616 screenA230300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15648_15680 : List CellEndpoint := [
  ⟨3249801,3559654⟩,
  ⟨3249762,3559620⟩,
  ⟨3249724,3559587⟩,
  ⟨3249686,3559553⟩,
  ⟨3249647,3559520⟩,
  ⟨3249609,3559486⟩,
  ⟨3249571,3559453⟩,
  ⟨3249532,3559419⟩,
  ⟨3249494,3559385⟩,
  ⟨3249456,3559352⟩,
  ⟨3249418,3559318⟩,
  ⟨3249379,3559285⟩,
  ⟨3249341,3559251⟩,
  ⟨3249303,3559218⟩,
  ⟨3249265,3559184⟩,
  ⟨3249226,3559151⟩,
  ⟨3249188,3559117⟩,
  ⟨3249150,3559084⟩,
  ⟨3249111,3559050⟩,
  ⟨3249073,3559016⟩,
  ⟨3249035,3558983⟩,
  ⟨3248997,3558949⟩,
  ⟨3248958,3558916⟩,
  ⟨3248920,3558882⟩,
  ⟨3248882,3558849⟩,
  ⟨3248844,3558815⟩,
  ⟨3248805,3558782⟩,
  ⟨3248767,3558748⟩,
  ⟨3248729,3558715⟩,
  ⟨3248691,3558681⟩,
  ⟨3248652,3558648⟩,
  ⟨3248614,3558614⟩
]

theorem screenA230300Block15648_15680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15648 screenA230300Boundary15680 screenA230300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15648 screenA230300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15680_15712 : List CellEndpoint := [
  ⟨3248576,3558581⟩,
  ⟨3248538,3558547⟩,
  ⟨3248499,3558514⟩,
  ⟨3248461,3558480⟩,
  ⟨3248423,3558447⟩,
  ⟨3248385,3558413⟩,
  ⟨3248347,3558380⟩,
  ⟨3248308,3558346⟩,
  ⟨3248270,3558313⟩,
  ⟨3248232,3558279⟩,
  ⟨3248194,3558246⟩,
  ⟨3248155,3558212⟩,
  ⟨3248117,3558179⟩,
  ⟨3248079,3558145⟩,
  ⟨3248041,3558112⟩,
  ⟨3248003,3558078⟩,
  ⟨3247964,3558045⟩,
  ⟨3247926,3558011⟩,
  ⟨3247888,3557978⟩,
  ⟨3247850,3557944⟩,
  ⟨3247812,3557911⟩,
  ⟨3247773,3557877⟩,
  ⟨3247735,3557844⟩,
  ⟨3247697,3557811⟩,
  ⟨3247659,3557777⟩,
  ⟨3247621,3557744⟩,
  ⟨3247582,3557710⟩,
  ⟨3247544,3557677⟩,
  ⟨3247506,3557643⟩,
  ⟨3247468,3557610⟩,
  ⟨3247430,3557576⟩,
  ⟨3247391,3557543⟩
]

theorem screenA230300Block15680_15712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15680 screenA230300Boundary15712 screenA230300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15680 screenA230300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15712_15744 : List CellEndpoint := [
  ⟨3247353,3557509⟩,
  ⟨3247315,3557476⟩,
  ⟨3247277,3557443⟩,
  ⟨3247239,3557409⟩,
  ⟨3247201,3557376⟩,
  ⟨3247162,3557342⟩,
  ⟨3247124,3557309⟩,
  ⟨3247086,3557275⟩,
  ⟨3247048,3557242⟩,
  ⟨3247010,3557208⟩,
  ⟨3246972,3557175⟩,
  ⟨3246933,3557142⟩,
  ⟨3246895,3557108⟩,
  ⟨3246857,3557075⟩,
  ⟨3246819,3557041⟩,
  ⟨3246781,3557008⟩,
  ⟨3246743,3556975⟩,
  ⟨3246705,3556941⟩,
  ⟨3246666,3556908⟩,
  ⟨3246628,3556874⟩,
  ⟨3246590,3556841⟩,
  ⟨3246552,3556807⟩,
  ⟨3246514,3556774⟩,
  ⟨3246476,3556741⟩,
  ⟨3246438,3556707⟩,
  ⟨3246399,3556674⟩,
  ⟨3246361,3556640⟩,
  ⟨3246323,3556607⟩,
  ⟨3246285,3556574⟩,
  ⟨3246247,3556540⟩,
  ⟨3246209,3556507⟩,
  ⟨3246171,3556473⟩
]

theorem screenA230300Block15712_15744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15712 screenA230300Boundary15744 screenA230300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15712 screenA230300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15744_15776 : List CellEndpoint := [
  ⟨3246133,3556440⟩,
  ⟨3246094,3556407⟩,
  ⟨3246056,3556373⟩,
  ⟨3246018,3556340⟩,
  ⟨3245980,3556307⟩,
  ⟨3245942,3556273⟩,
  ⟨3245904,3556240⟩,
  ⟨3245866,3556206⟩,
  ⟨3245828,3556173⟩,
  ⟨3245790,3556140⟩,
  ⟨3245751,3556106⟩,
  ⟨3245713,3556073⟩,
  ⟨3245675,3556040⟩,
  ⟨3245637,3556006⟩,
  ⟨3245599,3555973⟩,
  ⟨3245561,3555939⟩,
  ⟨3245523,3555906⟩,
  ⟨3245485,3555873⟩,
  ⟨3245447,3555839⟩,
  ⟨3245409,3555806⟩,
  ⟨3245370,3555773⟩,
  ⟨3245332,3555739⟩,
  ⟨3245294,3555706⟩,
  ⟨3245256,3555673⟩,
  ⟨3245218,3555639⟩,
  ⟨3245180,3555606⟩,
  ⟨3245142,3555573⟩,
  ⟨3245104,3555539⟩,
  ⟨3245066,3555506⟩,
  ⟨3245028,3555473⟩,
  ⟨3244990,3555439⟩,
  ⟨3244952,3555406⟩
]

theorem screenA230300Block15744_15776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15744 screenA230300Boundary15776 screenA230300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15744 screenA230300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15776_15808 : List CellEndpoint := [
  ⟨3244914,3555373⟩,
  ⟨3244876,3555339⟩,
  ⟨3244837,3555306⟩,
  ⟨3244799,3555273⟩,
  ⟨3244761,3555239⟩,
  ⟨3244723,3555206⟩,
  ⟨3244685,3555173⟩,
  ⟨3244647,3555139⟩,
  ⟨3244609,3555106⟩,
  ⟨3244571,3555073⟩,
  ⟨3244533,3555039⟩,
  ⟨3244495,3555006⟩,
  ⟨3244457,3554973⟩,
  ⟨3244419,3554939⟩,
  ⟨3244381,3554906⟩,
  ⟨3244343,3554873⟩,
  ⟨3244305,3554840⟩,
  ⟨3244267,3554806⟩,
  ⟨3244229,3554773⟩,
  ⟨3244191,3554740⟩,
  ⟨3244153,3554706⟩,
  ⟨3244115,3554673⟩,
  ⟨3244076,3554640⟩,
  ⟨3244038,3554606⟩,
  ⟨3244000,3554573⟩,
  ⟨3243962,3554540⟩,
  ⟨3243924,3554507⟩,
  ⟨3243886,3554473⟩,
  ⟨3243848,3554440⟩,
  ⟨3243810,3554407⟩,
  ⟨3243772,3554374⟩,
  ⟨3243734,3554340⟩
]

theorem screenA230300Block15776_15808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15776 screenA230300Boundary15808 screenA230300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15776 screenA230300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15808_15840 : List CellEndpoint := [
  ⟨3243696,3554307⟩,
  ⟨3243658,3554274⟩,
  ⟨3243620,3554240⟩,
  ⟨3243582,3554207⟩,
  ⟨3243544,3554174⟩,
  ⟨3243506,3554141⟩,
  ⟨3243468,3554107⟩,
  ⟨3243430,3554074⟩,
  ⟨3243392,3554041⟩,
  ⟨3243354,3554008⟩,
  ⟨3243316,3553974⟩,
  ⟨3243278,3553941⟩,
  ⟨3243240,3553908⟩,
  ⟨3243202,3553875⟩,
  ⟨3243164,3553841⟩,
  ⟨3243126,3553808⟩,
  ⟨3243088,3553775⟩,
  ⟨3243050,3553742⟩,
  ⟨3243012,3553708⟩,
  ⟨3242974,3553675⟩,
  ⟨3242936,3553642⟩,
  ⟨3242898,3553609⟩,
  ⟨3242860,3553575⟩,
  ⟨3242823,3553542⟩,
  ⟨3242785,3553509⟩,
  ⟨3242747,3553476⟩,
  ⟨3242709,3553443⟩,
  ⟨3242671,3553409⟩,
  ⟨3242633,3553376⟩,
  ⟨3242595,3553343⟩,
  ⟨3242557,3553310⟩,
  ⟨3242519,3553276⟩
]

theorem screenA230300Block15808_15840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15808 screenA230300Boundary15840 screenA230300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15808 screenA230300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15840_15872 : List CellEndpoint := [
  ⟨3242481,3553243⟩,
  ⟨3242443,3553210⟩,
  ⟨3242405,3553177⟩,
  ⟨3242367,3553144⟩,
  ⟨3242329,3553110⟩,
  ⟨3242291,3553077⟩,
  ⟨3242253,3553044⟩,
  ⟨3242215,3553011⟩,
  ⟨3242177,3552978⟩,
  ⟨3242139,3552944⟩,
  ⟨3242101,3552911⟩,
  ⟨3242063,3552878⟩,
  ⟨3242026,3552845⟩,
  ⟨3241988,3552812⟩,
  ⟨3241950,3552778⟩,
  ⟨3241912,3552745⟩,
  ⟨3241874,3552712⟩,
  ⟨3241836,3552679⟩,
  ⟨3241798,3552646⟩,
  ⟨3241760,3552613⟩,
  ⟨3241722,3552579⟩,
  ⟨3241684,3552546⟩,
  ⟨3241646,3552513⟩,
  ⟨3241608,3552480⟩,
  ⟨3241571,3552447⟩,
  ⟨3241533,3552413⟩,
  ⟨3241495,3552380⟩,
  ⟨3241457,3552347⟩,
  ⟨3241419,3552314⟩,
  ⟨3241381,3552281⟩,
  ⟨3241343,3552248⟩,
  ⟨3241305,3552214⟩
]

theorem screenA230300Block15840_15872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15840 screenA230300Boundary15872 screenA230300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15840 screenA230300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15360_15424 : List CellEndpoint := screenA230300Rows15360_15392++screenA230300Rows15392_15424
theorem screenA230300Block15360_15424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary15424 screenA230300Rows15360_15424 :=
  screenA230300Block15360_15392.append screenA230300Block15392_15424

def screenA230300Rows15424_15488 : List CellEndpoint := screenA230300Rows15424_15456++screenA230300Rows15456_15488
theorem screenA230300Block15424_15488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15424 screenA230300Boundary15488 screenA230300Rows15424_15488 :=
  screenA230300Block15424_15456.append screenA230300Block15456_15488

def screenA230300Rows15360_15488 : List CellEndpoint := screenA230300Rows15360_15424++screenA230300Rows15424_15488
theorem screenA230300Block15360_15488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary15488 screenA230300Rows15360_15488 :=
  screenA230300Block15360_15424.append screenA230300Block15424_15488

def screenA230300Rows15488_15552 : List CellEndpoint := screenA230300Rows15488_15520++screenA230300Rows15520_15552
theorem screenA230300Block15488_15552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15488 screenA230300Boundary15552 screenA230300Rows15488_15552 :=
  screenA230300Block15488_15520.append screenA230300Block15520_15552

def screenA230300Rows15552_15616 : List CellEndpoint := screenA230300Rows15552_15584++screenA230300Rows15584_15616
theorem screenA230300Block15552_15616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15552 screenA230300Boundary15616 screenA230300Rows15552_15616 :=
  screenA230300Block15552_15584.append screenA230300Block15584_15616

def screenA230300Rows15488_15616 : List CellEndpoint := screenA230300Rows15488_15552++screenA230300Rows15552_15616
theorem screenA230300Block15488_15616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15488 screenA230300Boundary15616 screenA230300Rows15488_15616 :=
  screenA230300Block15488_15552.append screenA230300Block15552_15616

def screenA230300Rows15360_15616 : List CellEndpoint := screenA230300Rows15360_15488++screenA230300Rows15488_15616
theorem screenA230300Block15360_15616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary15616 screenA230300Rows15360_15616 :=
  screenA230300Block15360_15488.append screenA230300Block15488_15616

def screenA230300Rows15616_15680 : List CellEndpoint := screenA230300Rows15616_15648++screenA230300Rows15648_15680
theorem screenA230300Block15616_15680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15616 screenA230300Boundary15680 screenA230300Rows15616_15680 :=
  screenA230300Block15616_15648.append screenA230300Block15648_15680

def screenA230300Rows15680_15744 : List CellEndpoint := screenA230300Rows15680_15712++screenA230300Rows15712_15744
theorem screenA230300Block15680_15744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15680 screenA230300Boundary15744 screenA230300Rows15680_15744 :=
  screenA230300Block15680_15712.append screenA230300Block15712_15744

def screenA230300Rows15616_15744 : List CellEndpoint := screenA230300Rows15616_15680++screenA230300Rows15680_15744
theorem screenA230300Block15616_15744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15616 screenA230300Boundary15744 screenA230300Rows15616_15744 :=
  screenA230300Block15616_15680.append screenA230300Block15680_15744

def screenA230300Rows15744_15808 : List CellEndpoint := screenA230300Rows15744_15776++screenA230300Rows15776_15808
theorem screenA230300Block15744_15808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15744 screenA230300Boundary15808 screenA230300Rows15744_15808 :=
  screenA230300Block15744_15776.append screenA230300Block15776_15808

def screenA230300Rows15808_15872 : List CellEndpoint := screenA230300Rows15808_15840++screenA230300Rows15840_15872
theorem screenA230300Block15808_15872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15808 screenA230300Boundary15872 screenA230300Rows15808_15872 :=
  screenA230300Block15808_15840.append screenA230300Block15840_15872

def screenA230300Rows15744_15872 : List CellEndpoint := screenA230300Rows15744_15808++screenA230300Rows15808_15872
theorem screenA230300Block15744_15872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15744 screenA230300Boundary15872 screenA230300Rows15744_15872 :=
  screenA230300Block15744_15808.append screenA230300Block15808_15872

def screenA230300Rows15616_15872 : List CellEndpoint := screenA230300Rows15616_15744++screenA230300Rows15744_15872
theorem screenA230300Block15616_15872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15616 screenA230300Boundary15872 screenA230300Rows15616_15872 :=
  screenA230300Block15616_15744.append screenA230300Block15744_15872

def screenA230300Rows15360_15872 : List CellEndpoint := screenA230300Rows15360_15616++screenA230300Rows15616_15872
theorem screenA230300Block15360_15872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary15872 screenA230300Rows15360_15872 :=
  screenA230300Block15360_15616.append screenA230300Block15616_15872

end V8.RealModel.ScreenGrid
