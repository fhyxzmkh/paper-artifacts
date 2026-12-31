import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows08192_08224 : List CellEndpoint := [
  ⟨3610095,3886322⟩,
  ⟨3610031,3886263⟩,
  ⟨3609968,3886204⟩,
  ⟨3609904,3886145⟩,
  ⟨3609840,3886085⟩,
  ⟨3609777,3886026⟩,
  ⟨3609713,3885967⟩,
  ⟨3609649,3885907⟩,
  ⟨3609586,3885848⟩,
  ⟨3609522,3885789⟩,
  ⟨3609458,3885730⟩,
  ⟨3609395,3885671⟩,
  ⟨3609331,3885611⟩,
  ⟨3609267,3885552⟩,
  ⟨3609204,3885493⟩,
  ⟨3609140,3885434⟩,
  ⟨3609076,3885374⟩,
  ⟨3609013,3885315⟩,
  ⟨3608949,3885256⟩,
  ⟨3608886,3885197⟩,
  ⟨3608822,3885138⟩,
  ⟨3608758,3885079⟩,
  ⟨3608695,3885019⟩,
  ⟨3608631,3884960⟩,
  ⟨3608568,3884901⟩,
  ⟨3608504,3884842⟩,
  ⟨3608440,3884783⟩,
  ⟨3608377,3884724⟩,
  ⟨3608313,3884665⟩,
  ⟨3608250,3884606⟩,
  ⟨3608186,3884546⟩,
  ⟨3608123,3884487⟩
]

theorem screenA230300Block08192_08224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary08224 screenA230300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8192 screenA230300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08224_08256 : List CellEndpoint := [
  ⟨3608059,3884428⟩,
  ⟨3607996,3884369⟩,
  ⟨3607932,3884310⟩,
  ⟨3607869,3884251⟩,
  ⟨3607805,3884192⟩,
  ⟨3607742,3884133⟩,
  ⟨3607678,3884074⟩,
  ⟨3607615,3884015⟩,
  ⟨3607551,3883956⟩,
  ⟨3607488,3883897⟩,
  ⟨3607424,3883838⟩,
  ⟨3607361,3883779⟩,
  ⟨3607297,3883720⟩,
  ⟨3607234,3883661⟩,
  ⟨3607170,3883602⟩,
  ⟨3607107,3883543⟩,
  ⟨3607044,3883484⟩,
  ⟨3606980,3883425⟩,
  ⟨3606917,3883366⟩,
  ⟨3606853,3883307⟩,
  ⟨3606790,3883248⟩,
  ⟨3606727,3883189⟩,
  ⟨3606663,3883130⟩,
  ⟨3606600,3883071⟩,
  ⟨3606536,3883012⟩,
  ⟨3606473,3882953⟩,
  ⟨3606410,3882894⟩,
  ⟨3606346,3882835⟩,
  ⟨3606283,3882776⟩,
  ⟨3606220,3882717⟩,
  ⟨3606156,3882658⟩,
  ⟨3606093,3882599⟩
]

theorem screenA230300Block08224_08256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08224 screenA230300Boundary08256 screenA230300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8224 screenA230300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08256_08288 : List CellEndpoint := [
  ⟨3606030,3882541⟩,
  ⟨3605966,3882482⟩,
  ⟨3605903,3882423⟩,
  ⟨3605840,3882364⟩,
  ⟨3605777,3882305⟩,
  ⟨3605713,3882246⟩,
  ⟨3605650,3882187⟩,
  ⟨3605587,3882129⟩,
  ⟨3605523,3882070⟩,
  ⟨3605460,3882011⟩,
  ⟨3605397,3881952⟩,
  ⟨3605334,3881893⟩,
  ⟨3605270,3881834⟩,
  ⟨3605207,3881776⟩,
  ⟨3605144,3881717⟩,
  ⟨3605081,3881658⟩,
  ⟨3605018,3881599⟩,
  ⟨3604954,3881540⟩,
  ⟨3604891,3881482⟩,
  ⟨3604828,3881423⟩,
  ⟨3604765,3881364⟩,
  ⟨3604702,3881305⟩,
  ⟨3604638,3881247⟩,
  ⟨3604575,3881188⟩,
  ⟨3604512,3881129⟩,
  ⟨3604449,3881070⟩,
  ⟨3604386,3881012⟩,
  ⟨3604323,3880953⟩,
  ⟨3604259,3880894⟩,
  ⟨3604196,3880835⟩,
  ⟨3604133,3880777⟩,
  ⟨3604070,3880718⟩
]

theorem screenA230300Block08256_08288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08256 screenA230300Boundary08288 screenA230300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8256 screenA230300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08288_08320 : List CellEndpoint := [
  ⟨3604007,3880659⟩,
  ⟨3603944,3880601⟩,
  ⟨3603881,3880542⟩,
  ⟨3603818,3880483⟩,
  ⟨3603755,3880425⟩,
  ⟨3603692,3880366⟩,
  ⟨3603628,3880307⟩,
  ⟨3603565,3880249⟩,
  ⟨3603502,3880190⟩,
  ⟨3603439,3880131⟩,
  ⟨3603376,3880073⟩,
  ⟨3603313,3880014⟩,
  ⟨3603250,3879956⟩,
  ⟨3603187,3879897⟩,
  ⟨3603124,3879838⟩,
  ⟨3603061,3879780⟩,
  ⟨3602998,3879721⟩,
  ⟨3602935,3879663⟩,
  ⟨3602872,3879604⟩,
  ⟨3602809,3879546⟩,
  ⟨3602746,3879487⟩,
  ⟨3602683,3879428⟩,
  ⟨3602620,3879370⟩,
  ⟨3602557,3879311⟩,
  ⟨3602494,3879253⟩,
  ⟨3602431,3879194⟩,
  ⟨3602368,3879136⟩,
  ⟨3602305,3879077⟩,
  ⟨3602242,3879019⟩,
  ⟨3602180,3878960⟩,
  ⟨3602117,3878902⟩,
  ⟨3602054,3878843⟩
]

theorem screenA230300Block08288_08320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08288 screenA230300Boundary08320 screenA230300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8288 screenA230300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08320_08352 : List CellEndpoint := [
  ⟨3601991,3878785⟩,
  ⟨3601928,3878726⟩,
  ⟨3601865,3878668⟩,
  ⟨3601802,3878609⟩,
  ⟨3601739,3878551⟩,
  ⟨3601676,3878492⟩,
  ⟨3601614,3878434⟩,
  ⟨3601551,3878375⟩,
  ⟨3601488,3878317⟩,
  ⟨3601425,3878259⟩,
  ⟨3601362,3878200⟩,
  ⟨3601299,3878142⟩,
  ⟨3601236,3878083⟩,
  ⟨3601174,3878025⟩,
  ⟨3601111,3877967⟩,
  ⟨3601048,3877908⟩,
  ⟨3600985,3877850⟩,
  ⟨3600922,3877791⟩,
  ⟨3600859,3877733⟩,
  ⟨3600797,3877675⟩,
  ⟨3600734,3877616⟩,
  ⟨3600671,3877558⟩,
  ⟨3600608,3877500⟩,
  ⟨3600546,3877441⟩,
  ⟨3600483,3877383⟩,
  ⟨3600420,3877324⟩,
  ⟨3600357,3877266⟩,
  ⟨3600295,3877208⟩,
  ⟨3600232,3877150⟩,
  ⟨3600169,3877091⟩,
  ⟨3600106,3877033⟩,
  ⟨3600044,3876975⟩
]

theorem screenA230300Block08320_08352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08320 screenA230300Boundary08352 screenA230300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8320 screenA230300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08352_08384 : List CellEndpoint := [
  ⟨3599981,3876916⟩,
  ⟨3599918,3876858⟩,
  ⟨3599856,3876800⟩,
  ⟨3599793,3876742⟩,
  ⟨3599730,3876683⟩,
  ⟨3599667,3876625⟩,
  ⟨3599605,3876567⟩,
  ⟨3599542,3876508⟩,
  ⟨3599479,3876450⟩,
  ⟨3599417,3876392⟩,
  ⟨3599354,3876334⟩,
  ⟨3599292,3876276⟩,
  ⟨3599229,3876217⟩,
  ⟨3599166,3876159⟩,
  ⟨3599104,3876101⟩,
  ⟨3599041,3876043⟩,
  ⟨3598978,3875985⟩,
  ⟨3598916,3875926⟩,
  ⟨3598853,3875868⟩,
  ⟨3598791,3875810⟩,
  ⟨3598728,3875752⟩,
  ⟨3598665,3875694⟩,
  ⟨3598603,3875636⟩,
  ⟨3598540,3875577⟩,
  ⟨3598478,3875519⟩,
  ⟨3598415,3875461⟩,
  ⟨3598353,3875403⟩,
  ⟨3598290,3875345⟩,
  ⟨3598228,3875287⟩,
  ⟨3598165,3875229⟩,
  ⟨3598103,3875171⟩,
  ⟨3598040,3875112⟩
]

theorem screenA230300Block08352_08384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08352 screenA230300Boundary08384 screenA230300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8352 screenA230300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08384_08416 : List CellEndpoint := [
  ⟨3597978,3875054⟩,
  ⟨3597915,3874996⟩,
  ⟨3597853,3874938⟩,
  ⟨3597790,3874880⟩,
  ⟨3597728,3874822⟩,
  ⟨3597665,3874764⟩,
  ⟨3597603,3874706⟩,
  ⟨3597540,3874648⟩,
  ⟨3597478,3874590⟩,
  ⟨3597415,3874532⟩,
  ⟨3597353,3874474⟩,
  ⟨3597290,3874416⟩,
  ⟨3597228,3874358⟩,
  ⟨3597166,3874300⟩,
  ⟨3597103,3874242⟩,
  ⟨3597041,3874184⟩,
  ⟨3596978,3874126⟩,
  ⟨3596916,3874068⟩,
  ⟨3596854,3874010⟩,
  ⟨3596791,3873952⟩,
  ⟨3596729,3873894⟩,
  ⟨3596666,3873836⟩,
  ⟨3596604,3873778⟩,
  ⟨3596542,3873720⟩,
  ⟨3596479,3873662⟩,
  ⟨3596417,3873604⟩,
  ⟨3596355,3873546⟩,
  ⟨3596292,3873488⟩,
  ⟨3596230,3873430⟩,
  ⟨3596168,3873372⟩,
  ⟨3596105,3873314⟩,
  ⟨3596043,3873257⟩
]

theorem screenA230300Block08384_08416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08384 screenA230300Boundary08416 screenA230300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8384 screenA230300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08416_08448 : List CellEndpoint := [
  ⟨3595981,3873199⟩,
  ⟨3595918,3873141⟩,
  ⟨3595856,3873083⟩,
  ⟨3595794,3873025⟩,
  ⟨3595732,3872967⟩,
  ⟨3595669,3872909⟩,
  ⟨3595607,3872851⟩,
  ⟨3595545,3872794⟩,
  ⟨3595483,3872736⟩,
  ⟨3595420,3872678⟩,
  ⟨3595358,3872620⟩,
  ⟨3595296,3872562⟩,
  ⟨3595234,3872504⟩,
  ⟨3595171,3872447⟩,
  ⟨3595109,3872389⟩,
  ⟨3595047,3872331⟩,
  ⟨3594985,3872273⟩,
  ⟨3594923,3872215⟩,
  ⟨3594860,3872158⟩,
  ⟨3594798,3872100⟩,
  ⟨3594736,3872042⟩,
  ⟨3594674,3871984⟩,
  ⟨3594612,3871926⟩,
  ⟨3594549,3871869⟩,
  ⟨3594487,3871811⟩,
  ⟨3594425,3871753⟩,
  ⟨3594363,3871695⟩,
  ⟨3594301,3871638⟩,
  ⟨3594239,3871580⟩,
  ⟨3594176,3871522⟩,
  ⟨3594114,3871465⟩,
  ⟨3594052,3871407⟩
]

theorem screenA230300Block08416_08448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08416 screenA230300Boundary08448 screenA230300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8416 screenA230300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08448_08480 : List CellEndpoint := [
  ⟨3593990,3871349⟩,
  ⟨3593928,3871291⟩,
  ⟨3593866,3871234⟩,
  ⟨3593804,3871176⟩,
  ⟨3593742,3871118⟩,
  ⟨3593680,3871061⟩,
  ⟨3593618,3871003⟩,
  ⟨3593555,3870945⟩,
  ⟨3593493,3870888⟩,
  ⟨3593431,3870830⟩,
  ⟨3593369,3870773⟩,
  ⟨3593307,3870715⟩,
  ⟨3593245,3870657⟩,
  ⟨3593183,3870600⟩,
  ⟨3593121,3870542⟩,
  ⟨3593059,3870484⟩,
  ⟨3592997,3870427⟩,
  ⟨3592935,3870369⟩,
  ⟨3592873,3870312⟩,
  ⟨3592811,3870254⟩,
  ⟨3592749,3870196⟩,
  ⟨3592687,3870139⟩,
  ⟨3592625,3870081⟩,
  ⟨3592563,3870024⟩,
  ⟨3592501,3869966⟩,
  ⟨3592439,3869909⟩,
  ⟨3592377,3869851⟩,
  ⟨3592315,3869794⟩,
  ⟨3592253,3869736⟩,
  ⟨3592191,3869678⟩,
  ⟨3592129,3869621⟩,
  ⟨3592068,3869563⟩
]

theorem screenA230300Block08448_08480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08448 screenA230300Boundary08480 screenA230300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8448 screenA230300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08480_08512 : List CellEndpoint := [
  ⟨3592006,3869506⟩,
  ⟨3591944,3869448⟩,
  ⟨3591882,3869391⟩,
  ⟨3591820,3869333⟩,
  ⟨3591758,3869276⟩,
  ⟨3591696,3869218⟩,
  ⟨3591634,3869161⟩,
  ⟨3591572,3869104⟩,
  ⟨3591511,3869046⟩,
  ⟨3591449,3868989⟩,
  ⟨3591387,3868931⟩,
  ⟨3591325,3868874⟩,
  ⟨3591263,3868816⟩,
  ⟨3591201,3868759⟩,
  ⟨3591139,3868701⟩,
  ⟨3591078,3868644⟩,
  ⟨3591016,3868587⟩,
  ⟨3590954,3868529⟩,
  ⟨3590892,3868472⟩,
  ⟨3590830,3868414⟩,
  ⟨3590769,3868357⟩,
  ⟨3590707,3868300⟩,
  ⟨3590645,3868242⟩,
  ⟨3590583,3868185⟩,
  ⟨3590522,3868128⟩,
  ⟨3590460,3868070⟩,
  ⟨3590398,3868013⟩,
  ⟨3590336,3867955⟩,
  ⟨3590275,3867898⟩,
  ⟨3590213,3867841⟩,
  ⟨3590151,3867783⟩,
  ⟨3590089,3867726⟩
]

theorem screenA230300Block08480_08512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08480 screenA230300Boundary08512 screenA230300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8480 screenA230300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08512_08544 : List CellEndpoint := [
  ⟨3590028,3867669⟩,
  ⟨3589966,3867612⟩,
  ⟨3589904,3867554⟩,
  ⟨3589843,3867497⟩,
  ⟨3589781,3867440⟩,
  ⟨3589719,3867382⟩,
  ⟨3589657,3867325⟩,
  ⟨3589596,3867268⟩,
  ⟨3589534,3867211⟩,
  ⟨3589472,3867153⟩,
  ⟨3589411,3867096⟩,
  ⟨3589349,3867039⟩,
  ⟨3589288,3866982⟩,
  ⟨3589226,3866924⟩,
  ⟨3589164,3866867⟩,
  ⟨3589103,3866810⟩,
  ⟨3589041,3866753⟩,
  ⟨3588979,3866695⟩,
  ⟨3588918,3866638⟩,
  ⟨3588856,3866581⟩,
  ⟨3588795,3866524⟩,
  ⟨3588733,3866467⟩,
  ⟨3588671,3866409⟩,
  ⟨3588610,3866352⟩,
  ⟨3588548,3866295⟩,
  ⟨3588487,3866238⟩,
  ⟨3588425,3866181⟩,
  ⟨3588364,3866124⟩,
  ⟨3588302,3866066⟩,
  ⟨3588241,3866009⟩,
  ⟨3588179,3865952⟩,
  ⟨3588117,3865895⟩
]

theorem screenA230300Block08512_08544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08512 screenA230300Boundary08544 screenA230300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8512 screenA230300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08544_08576 : List CellEndpoint := [
  ⟨3588056,3865838⟩,
  ⟨3587994,3865781⟩,
  ⟨3587933,3865724⟩,
  ⟨3587871,3865667⟩,
  ⟨3587810,3865609⟩,
  ⟨3587748,3865552⟩,
  ⟨3587687,3865495⟩,
  ⟨3587625,3865438⟩,
  ⟨3587564,3865381⟩,
  ⟨3587502,3865324⟩,
  ⟨3587441,3865267⟩,
  ⟨3587379,3865210⟩,
  ⟨3587318,3865153⟩,
  ⟨3587256,3865096⟩,
  ⟨3587195,3865039⟩,
  ⟨3587134,3864982⟩,
  ⟨3587072,3864925⟩,
  ⟨3587011,3864868⟩,
  ⟨3586949,3864811⟩,
  ⟨3586888,3864754⟩,
  ⟨3586826,3864697⟩,
  ⟨3586765,3864640⟩,
  ⟨3586704,3864583⟩,
  ⟨3586642,3864526⟩,
  ⟨3586581,3864469⟩,
  ⟨3586519,3864412⟩,
  ⟨3586458,3864355⟩,
  ⟨3586397,3864298⟩,
  ⟨3586335,3864241⟩,
  ⟨3586274,3864184⟩,
  ⟨3586213,3864127⟩,
  ⟨3586151,3864070⟩
]

theorem screenA230300Block08544_08576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08544 screenA230300Boundary08576 screenA230300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8544 screenA230300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08576_08608 : List CellEndpoint := [
  ⟨3586090,3864013⟩,
  ⟨3586029,3863956⟩,
  ⟨3585967,3863899⟩,
  ⟨3585906,3863842⟩,
  ⟨3585845,3863785⟩,
  ⟨3585783,3863728⟩,
  ⟨3585722,3863671⟩,
  ⟨3585661,3863615⟩,
  ⟨3585599,3863558⟩,
  ⟨3585538,3863501⟩,
  ⟨3585477,3863444⟩,
  ⟨3585416,3863387⟩,
  ⟨3585354,3863330⟩,
  ⟨3585293,3863273⟩,
  ⟨3585232,3863216⟩,
  ⟨3585171,3863160⟩,
  ⟨3585109,3863103⟩,
  ⟨3585048,3863046⟩,
  ⟨3584987,3862989⟩,
  ⟨3584926,3862932⟩,
  ⟨3584864,3862875⟩,
  ⟨3584803,3862819⟩,
  ⟨3584742,3862762⟩,
  ⟨3584681,3862705⟩,
  ⟨3584620,3862648⟩,
  ⟨3584558,3862591⟩,
  ⟨3584497,3862535⟩,
  ⟨3584436,3862478⟩,
  ⟨3584375,3862421⟩,
  ⟨3584314,3862364⟩,
  ⟨3584253,3862308⟩,
  ⟨3584191,3862251⟩
]

theorem screenA230300Block08576_08608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08576 screenA230300Boundary08608 screenA230300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8576 screenA230300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08608_08640 : List CellEndpoint := [
  ⟨3584130,3862194⟩,
  ⟨3584069,3862137⟩,
  ⟨3584008,3862081⟩,
  ⟨3583947,3862024⟩,
  ⟨3583886,3861967⟩,
  ⟨3583825,3861910⟩,
  ⟨3583763,3861854⟩,
  ⟨3583702,3861797⟩,
  ⟨3583641,3861740⟩,
  ⟨3583580,3861684⟩,
  ⟨3583519,3861627⟩,
  ⟨3583458,3861570⟩,
  ⟨3583397,3861514⟩,
  ⟨3583336,3861457⟩,
  ⟨3583275,3861400⟩,
  ⟨3583214,3861344⟩,
  ⟨3583153,3861287⟩,
  ⟨3583092,3861230⟩,
  ⟨3583031,3861174⟩,
  ⟨3582970,3861117⟩,
  ⟨3582909,3861060⟩,
  ⟨3582848,3861004⟩,
  ⟨3582787,3860947⟩,
  ⟨3582726,3860890⟩,
  ⟨3582665,3860834⟩,
  ⟨3582604,3860777⟩,
  ⟨3582543,3860721⟩,
  ⟨3582482,3860664⟩,
  ⟨3582421,3860607⟩,
  ⟨3582360,3860551⟩,
  ⟨3582299,3860494⟩,
  ⟨3582238,3860438⟩
]

theorem screenA230300Block08608_08640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08608 screenA230300Boundary08640 screenA230300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8608 screenA230300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08640_08672 : List CellEndpoint := [
  ⟨3582177,3860381⟩,
  ⟨3582116,3860325⟩,
  ⟨3582055,3860268⟩,
  ⟨3581994,3860212⟩,
  ⟨3581933,3860155⟩,
  ⟨3581872,3860098⟩,
  ⟨3581811,3860042⟩,
  ⟨3581750,3859985⟩,
  ⟨3581689,3859929⟩,
  ⟨3581628,3859872⟩,
  ⟨3581568,3859816⟩,
  ⟨3581507,3859759⟩,
  ⟨3581446,3859703⟩,
  ⟨3581385,3859646⟩,
  ⟨3581324,3859590⟩,
  ⟨3581263,3859533⟩,
  ⟨3581202,3859477⟩,
  ⟨3581141,3859421⟩,
  ⟨3581081,3859364⟩,
  ⟨3581020,3859308⟩,
  ⟨3580959,3859251⟩,
  ⟨3580898,3859195⟩,
  ⟨3580837,3859138⟩,
  ⟨3580776,3859082⟩,
  ⟨3580716,3859025⟩,
  ⟨3580655,3858969⟩,
  ⟨3580594,3858913⟩,
  ⟨3580533,3858856⟩,
  ⟨3580472,3858800⟩,
  ⟨3580412,3858743⟩,
  ⟨3580351,3858687⟩,
  ⟨3580290,3858631⟩
]

theorem screenA230300Block08640_08672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08640 screenA230300Boundary08672 screenA230300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8640 screenA230300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08672_08704 : List CellEndpoint := [
  ⟨3580229,3858574⟩,
  ⟨3580168,3858518⟩,
  ⟨3580108,3858462⟩,
  ⟨3580047,3858405⟩,
  ⟨3579986,3858349⟩,
  ⟨3579925,3858292⟩,
  ⟨3579865,3858236⟩,
  ⟨3579804,3858180⟩,
  ⟨3579743,3858123⟩,
  ⟨3579682,3858067⟩,
  ⟨3579622,3858011⟩,
  ⟨3579561,3857954⟩,
  ⟨3579500,3857898⟩,
  ⟨3579440,3857842⟩,
  ⟨3579379,3857786⟩,
  ⟨3579318,3857729⟩,
  ⟨3579258,3857673⟩,
  ⟨3579197,3857617⟩,
  ⟨3579136,3857560⟩,
  ⟨3579076,3857504⟩,
  ⟨3579015,3857448⟩,
  ⟨3578954,3857392⟩,
  ⟨3578894,3857335⟩,
  ⟨3578833,3857279⟩,
  ⟨3578772,3857223⟩,
  ⟨3578712,3857167⟩,
  ⟨3578651,3857110⟩,
  ⟨3578590,3857054⟩,
  ⟨3578530,3856998⟩,
  ⟨3578469,3856942⟩,
  ⟨3578409,3856886⟩,
  ⟨3578348,3856829⟩
]

theorem screenA230300Block08672_08704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08672 screenA230300Boundary08704 screenA230300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8672 screenA230300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08192_08256 : List CellEndpoint := screenA230300Rows08192_08224++screenA230300Rows08224_08256
theorem screenA230300Block08192_08256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary08256 screenA230300Rows08192_08256 :=
  screenA230300Block08192_08224.append screenA230300Block08224_08256

def screenA230300Rows08256_08320 : List CellEndpoint := screenA230300Rows08256_08288++screenA230300Rows08288_08320
theorem screenA230300Block08256_08320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08256 screenA230300Boundary08320 screenA230300Rows08256_08320 :=
  screenA230300Block08256_08288.append screenA230300Block08288_08320

def screenA230300Rows08192_08320 : List CellEndpoint := screenA230300Rows08192_08256++screenA230300Rows08256_08320
theorem screenA230300Block08192_08320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary08320 screenA230300Rows08192_08320 :=
  screenA230300Block08192_08256.append screenA230300Block08256_08320

def screenA230300Rows08320_08384 : List CellEndpoint := screenA230300Rows08320_08352++screenA230300Rows08352_08384
theorem screenA230300Block08320_08384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08320 screenA230300Boundary08384 screenA230300Rows08320_08384 :=
  screenA230300Block08320_08352.append screenA230300Block08352_08384

def screenA230300Rows08384_08448 : List CellEndpoint := screenA230300Rows08384_08416++screenA230300Rows08416_08448
theorem screenA230300Block08384_08448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08384 screenA230300Boundary08448 screenA230300Rows08384_08448 :=
  screenA230300Block08384_08416.append screenA230300Block08416_08448

def screenA230300Rows08320_08448 : List CellEndpoint := screenA230300Rows08320_08384++screenA230300Rows08384_08448
theorem screenA230300Block08320_08448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08320 screenA230300Boundary08448 screenA230300Rows08320_08448 :=
  screenA230300Block08320_08384.append screenA230300Block08384_08448

def screenA230300Rows08192_08448 : List CellEndpoint := screenA230300Rows08192_08320++screenA230300Rows08320_08448
theorem screenA230300Block08192_08448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary08448 screenA230300Rows08192_08448 :=
  screenA230300Block08192_08320.append screenA230300Block08320_08448

def screenA230300Rows08448_08512 : List CellEndpoint := screenA230300Rows08448_08480++screenA230300Rows08480_08512
theorem screenA230300Block08448_08512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08448 screenA230300Boundary08512 screenA230300Rows08448_08512 :=
  screenA230300Block08448_08480.append screenA230300Block08480_08512

def screenA230300Rows08512_08576 : List CellEndpoint := screenA230300Rows08512_08544++screenA230300Rows08544_08576
theorem screenA230300Block08512_08576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08512 screenA230300Boundary08576 screenA230300Rows08512_08576 :=
  screenA230300Block08512_08544.append screenA230300Block08544_08576

def screenA230300Rows08448_08576 : List CellEndpoint := screenA230300Rows08448_08512++screenA230300Rows08512_08576
theorem screenA230300Block08448_08576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08448 screenA230300Boundary08576 screenA230300Rows08448_08576 :=
  screenA230300Block08448_08512.append screenA230300Block08512_08576

def screenA230300Rows08576_08640 : List CellEndpoint := screenA230300Rows08576_08608++screenA230300Rows08608_08640
theorem screenA230300Block08576_08640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08576 screenA230300Boundary08640 screenA230300Rows08576_08640 :=
  screenA230300Block08576_08608.append screenA230300Block08608_08640

def screenA230300Rows08640_08704 : List CellEndpoint := screenA230300Rows08640_08672++screenA230300Rows08672_08704
theorem screenA230300Block08640_08704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08640 screenA230300Boundary08704 screenA230300Rows08640_08704 :=
  screenA230300Block08640_08672.append screenA230300Block08672_08704

def screenA230300Rows08576_08704 : List CellEndpoint := screenA230300Rows08576_08640++screenA230300Rows08640_08704
theorem screenA230300Block08576_08704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08576 screenA230300Boundary08704 screenA230300Rows08576_08704 :=
  screenA230300Block08576_08640.append screenA230300Block08640_08704

def screenA230300Rows08448_08704 : List CellEndpoint := screenA230300Rows08448_08576++screenA230300Rows08576_08704
theorem screenA230300Block08448_08704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08448 screenA230300Boundary08704 screenA230300Rows08448_08704 :=
  screenA230300Block08448_08576.append screenA230300Block08576_08704

def screenA230300Rows08192_08704 : List CellEndpoint := screenA230300Rows08192_08448++screenA230300Rows08448_08704
theorem screenA230300Block08192_08704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary08704 screenA230300Rows08192_08704 :=
  screenA230300Block08192_08448.append screenA230300Block08448_08704

end V8.RealModel.ScreenGrid
