import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows10752_10784 : List CellEndpoint := [
  ⟨3324228,3622599⟩,
  ⟨3324175,3622551⟩,
  ⟨3324122,3622503⟩,
  ⟨3324068,3622455⟩,
  ⟨3324015,3622407⟩,
  ⟨3323962,3622359⟩,
  ⟨3323909,3622311⟩,
  ⟨3323856,3622263⟩,
  ⟨3323802,3622215⟩,
  ⟨3323749,3622166⟩,
  ⟨3323696,3622118⟩,
  ⟨3323643,3622070⟩,
  ⟨3323590,3622022⟩,
  ⟨3323537,3621974⟩,
  ⟨3323483,3621926⟩,
  ⟨3323430,3621878⟩,
  ⟨3323377,3621830⟩,
  ⟨3323324,3621782⟩,
  ⟨3323271,3621734⟩,
  ⟨3323218,3621686⟩,
  ⟨3323165,3621638⟩,
  ⟨3323111,3621590⟩,
  ⟨3323058,3621542⟩,
  ⟨3323005,3621494⟩,
  ⟨3322952,3621446⟩,
  ⟨3322899,3621398⟩,
  ⟨3322846,3621350⟩,
  ⟨3322793,3621302⟩,
  ⟨3322740,3621254⟩,
  ⟨3322687,3621206⟩,
  ⟨3322633,3621158⟩,
  ⟨3322580,3621110⟩
]

theorem screenA142000Block10752_10784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10752 screenA142000Boundary10784 screenA142000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10752 screenA142000Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10784_10816 : List CellEndpoint := [
  ⟨3322527,3621062⟩,
  ⟨3322474,3621014⟩,
  ⟨3322421,3620966⟩,
  ⟨3322368,3620918⟩,
  ⟨3322315,3620870⟩,
  ⟨3322262,3620822⟩,
  ⟨3322209,3620774⟩,
  ⟨3322156,3620726⟩,
  ⟨3322103,3620678⟩,
  ⟨3322050,3620630⟩,
  ⟨3321997,3620582⟩,
  ⟨3321944,3620534⟩,
  ⟨3321891,3620487⟩,
  ⟨3321838,3620439⟩,
  ⟨3321785,3620391⟩,
  ⟨3321732,3620343⟩,
  ⟨3321679,3620295⟩,
  ⟨3321625,3620247⟩,
  ⟨3321572,3620199⟩,
  ⟨3321519,3620151⟩,
  ⟨3321466,3620103⟩,
  ⟨3321413,3620055⟩,
  ⟨3321360,3620007⟩,
  ⟨3321307,3619960⟩,
  ⟨3321254,3619912⟩,
  ⟨3321201,3619864⟩,
  ⟨3321148,3619816⟩,
  ⟨3321095,3619768⟩,
  ⟨3321043,3619720⟩,
  ⟨3320990,3619672⟩,
  ⟨3320937,3619624⟩,
  ⟨3320884,3619577⟩
]

theorem screenA142000Block10784_10816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10784 screenA142000Boundary10816 screenA142000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10784 screenA142000Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10816_10848 : List CellEndpoint := [
  ⟨3320831,3619529⟩,
  ⟨3320778,3619481⟩,
  ⟨3320725,3619433⟩,
  ⟨3320672,3619385⟩,
  ⟨3320619,3619337⟩,
  ⟨3320566,3619290⟩,
  ⟨3320513,3619242⟩,
  ⟨3320460,3619194⟩,
  ⟨3320407,3619146⟩,
  ⟨3320354,3619098⟩,
  ⟨3320301,3619050⟩,
  ⟨3320248,3619003⟩,
  ⟨3320195,3618955⟩,
  ⟨3320142,3618907⟩,
  ⟨3320089,3618859⟩,
  ⟨3320037,3618811⟩,
  ⟨3319984,3618764⟩,
  ⟨3319931,3618716⟩,
  ⟨3319878,3618668⟩,
  ⟨3319825,3618620⟩,
  ⟨3319772,3618572⟩,
  ⟨3319719,3618525⟩,
  ⟨3319666,3618477⟩,
  ⟨3319613,3618429⟩,
  ⟨3319560,3618381⟩,
  ⟨3319508,3618334⟩,
  ⟨3319455,3618286⟩,
  ⟨3319402,3618238⟩,
  ⟨3319349,3618190⟩,
  ⟨3319296,3618143⟩,
  ⟨3319243,3618095⟩,
  ⟨3319190,3618047⟩
]

theorem screenA142000Block10816_10848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10816 screenA142000Boundary10848 screenA142000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10816 screenA142000Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10848_10880 : List CellEndpoint := [
  ⟨3319138,3617999⟩,
  ⟨3319085,3617952⟩,
  ⟨3319032,3617904⟩,
  ⟨3318979,3617856⟩,
  ⟨3318926,3617809⟩,
  ⟨3318873,3617761⟩,
  ⟨3318821,3617713⟩,
  ⟨3318768,3617665⟩,
  ⟨3318715,3617618⟩,
  ⟨3318662,3617570⟩,
  ⟨3318609,3617522⟩,
  ⟨3318557,3617475⟩,
  ⟨3318504,3617427⟩,
  ⟨3318451,3617379⟩,
  ⟨3318398,3617332⟩,
  ⟨3318345,3617284⟩,
  ⟨3318293,3617236⟩,
  ⟨3318240,3617189⟩,
  ⟨3318187,3617141⟩,
  ⟨3318134,3617093⟩,
  ⟨3318082,3617046⟩,
  ⟨3318029,3616998⟩,
  ⟨3317976,3616950⟩,
  ⟨3317923,3616903⟩,
  ⟨3317870,3616855⟩,
  ⟨3317818,3616807⟩,
  ⟨3317765,3616760⟩,
  ⟨3317712,3616712⟩,
  ⟨3317660,3616665⟩,
  ⟨3317607,3616617⟩,
  ⟨3317554,3616569⟩,
  ⟨3317501,3616522⟩
]

theorem screenA142000Block10848_10880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10848 screenA142000Boundary10880 screenA142000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10848 screenA142000Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10880_10912 : List CellEndpoint := [
  ⟨3317449,3616474⟩,
  ⟨3317396,3616427⟩,
  ⟨3317343,3616379⟩,
  ⟨3317290,3616331⟩,
  ⟨3317238,3616284⟩,
  ⟨3317185,3616236⟩,
  ⟨3317132,3616189⟩,
  ⟨3317080,3616141⟩,
  ⟨3317027,3616093⟩,
  ⟨3316974,3616046⟩,
  ⟨3316922,3615998⟩,
  ⟨3316869,3615951⟩,
  ⟨3316816,3615903⟩,
  ⟨3316764,3615856⟩,
  ⟨3316711,3615808⟩,
  ⟨3316658,3615760⟩,
  ⟨3316606,3615713⟩,
  ⟨3316553,3615665⟩,
  ⟨3316500,3615618⟩,
  ⟨3316448,3615570⟩,
  ⟨3316395,3615523⟩,
  ⟨3316342,3615475⟩,
  ⟨3316290,3615428⟩,
  ⟨3316237,3615380⟩,
  ⟨3316184,3615333⟩,
  ⟨3316132,3615285⟩,
  ⟨3316079,3615238⟩,
  ⟨3316027,3615190⟩,
  ⟨3315974,3615143⟩,
  ⟨3315921,3615095⟩,
  ⟨3315869,3615048⟩,
  ⟨3315816,3615000⟩
]

theorem screenA142000Block10880_10912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10880 screenA142000Boundary10912 screenA142000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10880 screenA142000Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10912_10944 : List CellEndpoint := [
  ⟨3315763,3614953⟩,
  ⟨3315711,3614905⟩,
  ⟨3315658,3614858⟩,
  ⟨3315606,3614810⟩,
  ⟨3315553,3614763⟩,
  ⟨3315500,3614715⟩,
  ⟨3315448,3614668⟩,
  ⟨3315395,3614620⟩,
  ⟨3315343,3614573⟩,
  ⟨3315290,3614526⟩,
  ⟨3315238,3614478⟩,
  ⟨3315185,3614431⟩,
  ⟨3315132,3614383⟩,
  ⟨3315080,3614336⟩,
  ⟨3315027,3614288⟩,
  ⟨3314975,3614241⟩,
  ⟨3314922,3614193⟩,
  ⟨3314870,3614146⟩,
  ⟨3314817,3614099⟩,
  ⟨3314765,3614051⟩,
  ⟨3314712,3614004⟩,
  ⟨3314660,3613956⟩,
  ⟨3314607,3613909⟩,
  ⟨3314554,3613862⟩,
  ⟨3314502,3613814⟩,
  ⟨3314449,3613767⟩,
  ⟨3314397,3613719⟩,
  ⟨3314344,3613672⟩,
  ⟨3314292,3613625⟩,
  ⟨3314239,3613577⟩,
  ⟨3314187,3613530⟩,
  ⟨3314134,3613483⟩
]

theorem screenA142000Block10912_10944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10912 screenA142000Boundary10944 screenA142000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10912 screenA142000Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10944_10976 : List CellEndpoint := [
  ⟨3314082,3613435⟩,
  ⟨3314029,3613388⟩,
  ⟨3313977,3613340⟩,
  ⟨3313924,3613293⟩,
  ⟨3313872,3613246⟩,
  ⟨3313820,3613198⟩,
  ⟨3313767,3613151⟩,
  ⟨3313715,3613104⟩,
  ⟨3313662,3613056⟩,
  ⟨3313610,3613009⟩,
  ⟨3313557,3612962⟩,
  ⟨3313505,3612914⟩,
  ⟨3313452,3612867⟩,
  ⟨3313400,3612820⟩,
  ⟨3313347,3612772⟩,
  ⟨3313295,3612725⟩,
  ⟨3313243,3612678⟩,
  ⟨3313190,3612631⟩,
  ⟨3313138,3612583⟩,
  ⟨3313085,3612536⟩,
  ⟨3313033,3612489⟩,
  ⟨3312981,3612441⟩,
  ⟨3312928,3612394⟩,
  ⟨3312876,3612347⟩,
  ⟨3312823,3612300⟩,
  ⟨3312771,3612252⟩,
  ⟨3312719,3612205⟩,
  ⟨3312666,3612158⟩,
  ⟨3312614,3612111⟩,
  ⟨3312561,3612063⟩,
  ⟨3312509,3612016⟩,
  ⟨3312457,3611969⟩
]

theorem screenA142000Block10944_10976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10944 screenA142000Boundary10976 screenA142000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10944 screenA142000Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10976_11008 : List CellEndpoint := [
  ⟨3312404,3611922⟩,
  ⟨3312352,3611874⟩,
  ⟨3312300,3611827⟩,
  ⟨3312247,3611780⟩,
  ⟨3312195,3611733⟩,
  ⟨3312143,3611685⟩,
  ⟨3312090,3611638⟩,
  ⟨3312038,3611591⟩,
  ⟨3311986,3611544⟩,
  ⟨3311933,3611496⟩,
  ⟨3311881,3611449⟩,
  ⟨3311829,3611402⟩,
  ⟨3311776,3611355⟩,
  ⟨3311724,3611308⟩,
  ⟨3311672,3611261⟩,
  ⟨3311619,3611213⟩,
  ⟨3311567,3611166⟩,
  ⟨3311515,3611119⟩,
  ⟨3311462,3611072⟩,
  ⟨3311410,3611025⟩,
  ⟨3311358,3610977⟩,
  ⟨3311306,3610930⟩,
  ⟨3311253,3610883⟩,
  ⟨3311201,3610836⟩,
  ⟨3311149,3610789⟩,
  ⟨3311096,3610742⟩,
  ⟨3311044,3610694⟩,
  ⟨3310992,3610647⟩,
  ⟨3310940,3610600⟩,
  ⟨3310887,3610553⟩,
  ⟨3310835,3610506⟩,
  ⟨3310783,3610459⟩
]

theorem screenA142000Block10976_11008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10976 screenA142000Boundary11008 screenA142000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10976 screenA142000Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11008_11040 : List CellEndpoint := [
  ⟨3310731,3610412⟩,
  ⟨3310678,3610365⟩,
  ⟨3310626,3610317⟩,
  ⟨3310574,3610270⟩,
  ⟨3310522,3610223⟩,
  ⟨3310469,3610176⟩,
  ⟨3310417,3610129⟩,
  ⟨3310365,3610082⟩,
  ⟨3310313,3610035⟩,
  ⟨3310261,3609988⟩,
  ⟨3310208,3609941⟩,
  ⟨3310156,3609894⟩,
  ⟨3310104,3609847⟩,
  ⟨3310052,3609799⟩,
  ⟨3309999,3609752⟩,
  ⟨3309947,3609705⟩,
  ⟨3309895,3609658⟩,
  ⟨3309843,3609611⟩,
  ⟨3309791,3609564⟩,
  ⟨3309739,3609517⟩,
  ⟨3309686,3609470⟩,
  ⟨3309634,3609423⟩,
  ⟨3309582,3609376⟩,
  ⟨3309530,3609329⟩,
  ⟨3309478,3609282⟩,
  ⟨3309426,3609235⟩,
  ⟨3309373,3609188⟩,
  ⟨3309321,3609141⟩,
  ⟨3309269,3609094⟩,
  ⟨3309217,3609047⟩,
  ⟨3309165,3609000⟩,
  ⟨3309113,3608953⟩
]

theorem screenA142000Block11008_11040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11008 screenA142000Boundary11040 screenA142000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11008 screenA142000Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11040_11072 : List CellEndpoint := [
  ⟨3309060,3608906⟩,
  ⟨3309008,3608859⟩,
  ⟨3308956,3608812⟩,
  ⟨3308904,3608765⟩,
  ⟨3308852,3608718⟩,
  ⟨3308800,3608671⟩,
  ⟨3308748,3608624⟩,
  ⟨3308696,3608577⟩,
  ⟨3308643,3608530⟩,
  ⟨3308591,3608483⟩,
  ⟨3308539,3608436⟩,
  ⟨3308487,3608389⟩,
  ⟨3308435,3608342⟩,
  ⟨3308383,3608295⟩,
  ⟨3308331,3608248⟩,
  ⟨3308279,3608201⟩,
  ⟨3308227,3608154⟩,
  ⟨3308175,3608107⟩,
  ⟨3308123,3608060⟩,
  ⟨3308070,3608013⟩,
  ⟨3308018,3607966⟩,
  ⟨3307966,3607919⟩,
  ⟨3307914,3607873⟩,
  ⟨3307862,3607826⟩,
  ⟨3307810,3607779⟩,
  ⟨3307758,3607732⟩,
  ⟨3307706,3607685⟩,
  ⟨3307654,3607638⟩,
  ⟨3307602,3607591⟩,
  ⟨3307550,3607544⟩,
  ⟨3307498,3607497⟩,
  ⟨3307446,3607450⟩
]

theorem screenA142000Block11040_11072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11040 screenA142000Boundary11072 screenA142000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11040 screenA142000Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11072_11104 : List CellEndpoint := [
  ⟨3307394,3607404⟩,
  ⟨3307342,3607357⟩,
  ⟨3307290,3607310⟩,
  ⟨3307238,3607263⟩,
  ⟨3307186,3607216⟩,
  ⟨3307134,3607169⟩,
  ⟨3307082,3607122⟩,
  ⟨3307030,3607075⟩,
  ⟨3306978,3607029⟩,
  ⟨3306926,3606982⟩,
  ⟨3306874,3606935⟩,
  ⟨3306822,3606888⟩,
  ⟨3306770,3606841⟩,
  ⟨3306718,3606794⟩,
  ⟨3306666,3606748⟩,
  ⟨3306614,3606701⟩,
  ⟨3306562,3606654⟩,
  ⟨3306510,3606607⟩,
  ⟨3306458,3606560⟩,
  ⟨3306406,3606513⟩,
  ⟨3306354,3606467⟩,
  ⟨3306302,3606420⟩,
  ⟨3306250,3606373⟩,
  ⟨3306199,3606326⟩,
  ⟨3306147,3606279⟩,
  ⟨3306095,3606233⟩,
  ⟨3306043,3606186⟩,
  ⟨3305991,3606139⟩,
  ⟨3305939,3606092⟩,
  ⟨3305887,3606045⟩,
  ⟨3305835,3605999⟩,
  ⟨3305783,3605952⟩
]

theorem screenA142000Block11072_11104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11072 screenA142000Boundary11104 screenA142000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11072 screenA142000Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11104_11136 : List CellEndpoint := [
  ⟨3305731,3605905⟩,
  ⟨3305679,3605858⟩,
  ⟨3305627,3605812⟩,
  ⟨3305576,3605765⟩,
  ⟨3305524,3605718⟩,
  ⟨3305472,3605671⟩,
  ⟨3305420,3605625⟩,
  ⟨3305368,3605578⟩,
  ⟨3305316,3605531⟩,
  ⟨3305264,3605484⟩,
  ⟨3305212,3605438⟩,
  ⟨3305161,3605391⟩,
  ⟨3305109,3605344⟩,
  ⟨3305057,3605297⟩,
  ⟨3305005,3605251⟩,
  ⟨3304953,3605204⟩,
  ⟨3304901,3605157⟩,
  ⟨3304849,3605111⟩,
  ⟨3304798,3605064⟩,
  ⟨3304746,3605017⟩,
  ⟨3304694,3604971⟩,
  ⟨3304642,3604924⟩,
  ⟨3304590,3604877⟩,
  ⟨3304539,3604830⟩,
  ⟨3304487,3604784⟩,
  ⟨3304435,3604737⟩,
  ⟨3304383,3604690⟩,
  ⟨3304331,3604644⟩,
  ⟨3304279,3604597⟩,
  ⟨3304228,3604550⟩,
  ⟨3304176,3604504⟩,
  ⟨3304124,3604457⟩
]

theorem screenA142000Block11104_11136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11104 screenA142000Boundary11136 screenA142000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11104 screenA142000Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11136_11168 : List CellEndpoint := [
  ⟨3304072,3604410⟩,
  ⟨3304021,3604364⟩,
  ⟨3303969,3604317⟩,
  ⟨3303917,3604271⟩,
  ⟨3303865,3604224⟩,
  ⟨3303813,3604177⟩,
  ⟨3303762,3604131⟩,
  ⟨3303710,3604084⟩,
  ⟨3303658,3604037⟩,
  ⟨3303606,3603991⟩,
  ⟨3303555,3603944⟩,
  ⟨3303503,3603898⟩,
  ⟨3303451,3603851⟩,
  ⟨3303400,3603804⟩,
  ⟨3303348,3603758⟩,
  ⟨3303296,3603711⟩,
  ⟨3303244,3603665⟩,
  ⟨3303193,3603618⟩,
  ⟨3303141,3603571⟩,
  ⟨3303089,3603525⟩,
  ⟨3303037,3603478⟩,
  ⟨3302986,3603432⟩,
  ⟨3302934,3603385⟩,
  ⟨3302882,3603339⟩,
  ⟨3302831,3603292⟩,
  ⟨3302779,3603245⟩,
  ⟨3302727,3603199⟩,
  ⟨3302675,3603152⟩,
  ⟨3302624,3603106⟩,
  ⟨3302572,3603059⟩,
  ⟨3302520,3603013⟩,
  ⟨3302469,3602966⟩
]

theorem screenA142000Block11136_11168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11136 screenA142000Boundary11168 screenA142000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11136 screenA142000Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11168_11200 : List CellEndpoint := [
  ⟨3302417,3602920⟩,
  ⟨3302365,3602873⟩,
  ⟨3302314,3602827⟩,
  ⟨3302262,3602780⟩,
  ⟨3302210,3602733⟩,
  ⟨3302159,3602687⟩,
  ⟨3302107,3602640⟩,
  ⟨3302055,3602594⟩,
  ⟨3302004,3602547⟩,
  ⟨3301952,3602501⟩,
  ⟨3301900,3602454⟩,
  ⟨3301849,3602408⟩,
  ⟨3301797,3602361⟩,
  ⟨3301746,3602315⟩,
  ⟨3301694,3602268⟩,
  ⟨3301642,3602222⟩,
  ⟨3301591,3602176⟩,
  ⟨3301539,3602129⟩,
  ⟨3301487,3602083⟩,
  ⟨3301436,3602036⟩,
  ⟨3301384,3601990⟩,
  ⟨3301333,3601943⟩,
  ⟨3301281,3601897⟩,
  ⟨3301229,3601850⟩,
  ⟨3301178,3601804⟩,
  ⟨3301126,3601757⟩,
  ⟨3301075,3601711⟩,
  ⟨3301023,3601665⟩,
  ⟨3300971,3601618⟩,
  ⟨3300920,3601572⟩,
  ⟨3300868,3601525⟩,
  ⟨3300817,3601479⟩
]

theorem screenA142000Block11168_11200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11168 screenA142000Boundary11200 screenA142000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11168 screenA142000Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11200_11232 : List CellEndpoint := [
  ⟨3300765,3601432⟩,
  ⟨3300714,3601386⟩,
  ⟨3300662,3601340⟩,
  ⟨3300611,3601293⟩,
  ⟨3300559,3601247⟩,
  ⟨3300507,3601200⟩,
  ⟨3300456,3601154⟩,
  ⟨3300404,3601108⟩,
  ⟨3300353,3601061⟩,
  ⟨3300301,3601015⟩,
  ⟨3300250,3600968⟩,
  ⟨3300198,3600922⟩,
  ⟨3300147,3600876⟩,
  ⟨3300095,3600829⟩,
  ⟨3300044,3600783⟩,
  ⟨3299992,3600737⟩,
  ⟨3299941,3600690⟩,
  ⟨3299889,3600644⟩,
  ⟨3299838,3600597⟩,
  ⟨3299786,3600551⟩,
  ⟨3299735,3600505⟩,
  ⟨3299683,3600458⟩,
  ⟨3299632,3600412⟩,
  ⟨3299580,3600366⟩,
  ⟨3299529,3600319⟩,
  ⟨3299477,3600273⟩,
  ⟨3299426,3600227⟩,
  ⟨3299374,3600180⟩,
  ⟨3299323,3600134⟩,
  ⟨3299271,3600088⟩,
  ⟨3299220,3600042⟩,
  ⟨3299169,3599995⟩
]

theorem screenA142000Block11200_11232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11200 screenA142000Boundary11232 screenA142000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11200 screenA142000Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows11232_11264 : List CellEndpoint := [
  ⟨3299117,3599949⟩,
  ⟨3299066,3599903⟩,
  ⟨3299014,3599856⟩,
  ⟨3298963,3599810⟩,
  ⟨3298911,3599764⟩,
  ⟨3298860,3599717⟩,
  ⟨3298808,3599671⟩,
  ⟨3298757,3599625⟩,
  ⟨3298706,3599579⟩,
  ⟨3298654,3599532⟩,
  ⟨3298603,3599486⟩,
  ⟨3298551,3599440⟩,
  ⟨3298500,3599394⟩,
  ⟨3298449,3599347⟩,
  ⟨3298397,3599301⟩,
  ⟨3298346,3599255⟩,
  ⟨3298294,3599209⟩,
  ⟨3298243,3599162⟩,
  ⟨3298192,3599116⟩,
  ⟨3298140,3599070⟩,
  ⟨3298089,3599024⟩,
  ⟨3298038,3598977⟩,
  ⟨3297986,3598931⟩,
  ⟨3297935,3598885⟩,
  ⟨3297883,3598839⟩,
  ⟨3297832,3598793⟩,
  ⟨3297781,3598746⟩,
  ⟨3297729,3598700⟩,
  ⟨3297678,3598654⟩,
  ⟨3297627,3598608⟩,
  ⟨3297575,3598562⟩,
  ⟨3297524,3598515⟩
]

theorem screenA142000Block11232_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11232 screenA142000Boundary11264 screenA142000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 11232 screenA142000Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10752_10816 : List CellEndpoint := screenA142000Rows10752_10784++screenA142000Rows10784_10816
theorem screenA142000Block10752_10816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10752 screenA142000Boundary10816 screenA142000Rows10752_10816 :=
  screenA142000Block10752_10784.append screenA142000Block10784_10816

def screenA142000Rows10816_10880 : List CellEndpoint := screenA142000Rows10816_10848++screenA142000Rows10848_10880
theorem screenA142000Block10816_10880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10816 screenA142000Boundary10880 screenA142000Rows10816_10880 :=
  screenA142000Block10816_10848.append screenA142000Block10848_10880

def screenA142000Rows10752_10880 : List CellEndpoint := screenA142000Rows10752_10816++screenA142000Rows10816_10880
theorem screenA142000Block10752_10880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10752 screenA142000Boundary10880 screenA142000Rows10752_10880 :=
  screenA142000Block10752_10816.append screenA142000Block10816_10880

def screenA142000Rows10880_10944 : List CellEndpoint := screenA142000Rows10880_10912++screenA142000Rows10912_10944
theorem screenA142000Block10880_10944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10880 screenA142000Boundary10944 screenA142000Rows10880_10944 :=
  screenA142000Block10880_10912.append screenA142000Block10912_10944

def screenA142000Rows10944_11008 : List CellEndpoint := screenA142000Rows10944_10976++screenA142000Rows10976_11008
theorem screenA142000Block10944_11008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10944 screenA142000Boundary11008 screenA142000Rows10944_11008 :=
  screenA142000Block10944_10976.append screenA142000Block10976_11008

def screenA142000Rows10880_11008 : List CellEndpoint := screenA142000Rows10880_10944++screenA142000Rows10944_11008
theorem screenA142000Block10880_11008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10880 screenA142000Boundary11008 screenA142000Rows10880_11008 :=
  screenA142000Block10880_10944.append screenA142000Block10944_11008

def screenA142000Rows10752_11008 : List CellEndpoint := screenA142000Rows10752_10880++screenA142000Rows10880_11008
theorem screenA142000Block10752_11008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10752 screenA142000Boundary11008 screenA142000Rows10752_11008 :=
  screenA142000Block10752_10880.append screenA142000Block10880_11008

def screenA142000Rows11008_11072 : List CellEndpoint := screenA142000Rows11008_11040++screenA142000Rows11040_11072
theorem screenA142000Block11008_11072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11008 screenA142000Boundary11072 screenA142000Rows11008_11072 :=
  screenA142000Block11008_11040.append screenA142000Block11040_11072

def screenA142000Rows11072_11136 : List CellEndpoint := screenA142000Rows11072_11104++screenA142000Rows11104_11136
theorem screenA142000Block11072_11136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11072 screenA142000Boundary11136 screenA142000Rows11072_11136 :=
  screenA142000Block11072_11104.append screenA142000Block11104_11136

def screenA142000Rows11008_11136 : List CellEndpoint := screenA142000Rows11008_11072++screenA142000Rows11072_11136
theorem screenA142000Block11008_11136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11008 screenA142000Boundary11136 screenA142000Rows11008_11136 :=
  screenA142000Block11008_11072.append screenA142000Block11072_11136

def screenA142000Rows11136_11200 : List CellEndpoint := screenA142000Rows11136_11168++screenA142000Rows11168_11200
theorem screenA142000Block11136_11200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11136 screenA142000Boundary11200 screenA142000Rows11136_11200 :=
  screenA142000Block11136_11168.append screenA142000Block11168_11200

def screenA142000Rows11200_11264 : List CellEndpoint := screenA142000Rows11200_11232++screenA142000Rows11232_11264
theorem screenA142000Block11200_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11200 screenA142000Boundary11264 screenA142000Rows11200_11264 :=
  screenA142000Block11200_11232.append screenA142000Block11232_11264

def screenA142000Rows11136_11264 : List CellEndpoint := screenA142000Rows11136_11200++screenA142000Rows11200_11264
theorem screenA142000Block11136_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11136 screenA142000Boundary11264 screenA142000Rows11136_11264 :=
  screenA142000Block11136_11200.append screenA142000Block11200_11264

def screenA142000Rows11008_11264 : List CellEndpoint := screenA142000Rows11008_11136++screenA142000Rows11136_11264
theorem screenA142000Block11008_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11008 screenA142000Boundary11264 screenA142000Rows11008_11264 :=
  screenA142000Block11008_11136.append screenA142000Block11136_11264

def screenA142000Rows10752_11264 : List CellEndpoint := screenA142000Rows10752_11008++screenA142000Rows11008_11264
theorem screenA142000Block10752_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10752 screenA142000Boundary11264 screenA142000Rows10752_11264 :=
  screenA142000Block10752_11008.append screenA142000Block11008_11264

end V8.RealModel.ScreenGrid
