import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows11264_11296 : List CellEndpoint := [
  ⟨3586491,3866332⟩,
  ⟨3586444,3866288⟩,
  ⟨3586396,3866245⟩,
  ⟨3586349,3866202⟩,
  ⟨3586301,3866158⟩,
  ⟨3586254,3866115⟩,
  ⟨3586207,3866072⟩,
  ⟨3586159,3866029⟩,
  ⟨3586112,3865985⟩,
  ⟨3586065,3865942⟩,
  ⟨3586017,3865899⟩,
  ⟨3585970,3865855⟩,
  ⟨3585922,3865812⟩,
  ⟨3585875,3865769⟩,
  ⟨3585828,3865725⟩,
  ⟨3585780,3865682⟩,
  ⟨3585733,3865639⟩,
  ⟨3585686,3865596⟩,
  ⟨3585638,3865552⟩,
  ⟨3585591,3865509⟩,
  ⟨3585544,3865466⟩,
  ⟨3585496,3865423⟩,
  ⟨3585449,3865379⟩,
  ⟨3585402,3865336⟩,
  ⟨3585354,3865293⟩,
  ⟨3585307,3865250⟩,
  ⟨3585260,3865206⟩,
  ⟨3585212,3865163⟩,
  ⟨3585165,3865120⟩,
  ⟨3585118,3865077⟩,
  ⟨3585070,3865033⟩,
  ⟨3585023,3864990⟩
]

theorem screenA387000Block11264_11296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary11296 screenA387000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11264 screenA387000Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11296_11328 : List CellEndpoint := [
  ⟨3584976,3864947⟩,
  ⟨3584929,3864904⟩,
  ⟨3584881,3864861⟩,
  ⟨3584834,3864817⟩,
  ⟨3584787,3864774⟩,
  ⟨3584739,3864731⟩,
  ⟨3584692,3864688⟩,
  ⟨3584645,3864645⟩,
  ⟨3584598,3864601⟩,
  ⟨3584550,3864558⟩,
  ⟨3584503,3864515⟩,
  ⟨3584456,3864472⟩,
  ⟨3584408,3864429⟩,
  ⟨3584361,3864386⟩,
  ⟨3584314,3864342⟩,
  ⟨3584267,3864299⟩,
  ⟨3584219,3864256⟩,
  ⟨3584172,3864213⟩,
  ⟨3584125,3864170⟩,
  ⟨3584078,3864127⟩,
  ⟨3584030,3864083⟩,
  ⟨3583983,3864040⟩,
  ⟨3583936,3863997⟩,
  ⟨3583889,3863954⟩,
  ⟨3583842,3863911⟩,
  ⟨3583794,3863868⟩,
  ⟨3583747,3863825⟩,
  ⟨3583700,3863781⟩,
  ⟨3583653,3863738⟩,
  ⟨3583606,3863695⟩,
  ⟨3583558,3863652⟩,
  ⟨3583511,3863609⟩
]

theorem screenA387000Block11296_11328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11296 screenA387000Boundary11328 screenA387000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11296 screenA387000Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11328_11360 : List CellEndpoint := [
  ⟨3583464,3863566⟩,
  ⟨3583417,3863523⟩,
  ⟨3583370,3863480⟩,
  ⟨3583322,3863437⟩,
  ⟨3583275,3863394⟩,
  ⟨3583228,3863350⟩,
  ⟨3583181,3863307⟩,
  ⟨3583134,3863264⟩,
  ⟨3583087,3863221⟩,
  ⟨3583039,3863178⟩,
  ⟨3582992,3863135⟩,
  ⟨3582945,3863092⟩,
  ⟨3582898,3863049⟩,
  ⟨3582851,3863006⟩,
  ⟨3582804,3862963⟩,
  ⟨3582756,3862920⟩,
  ⟨3582709,3862877⟩,
  ⟨3582662,3862834⟩,
  ⟨3582615,3862791⟩,
  ⟨3582568,3862747⟩,
  ⟨3582521,3862704⟩,
  ⟨3582474,3862661⟩,
  ⟨3582427,3862618⟩,
  ⟨3582379,3862575⟩,
  ⟨3582332,3862532⟩,
  ⟨3582285,3862489⟩,
  ⟨3582238,3862446⟩,
  ⟨3582191,3862403⟩,
  ⟨3582144,3862360⟩,
  ⟨3582097,3862317⟩,
  ⟨3582050,3862274⟩,
  ⟨3582003,3862231⟩
]

theorem screenA387000Block11328_11360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11328 screenA387000Boundary11360 screenA387000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11328 screenA387000Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11360_11392 : List CellEndpoint := [
  ⟨3581956,3862188⟩,
  ⟨3581908,3862145⟩,
  ⟨3581861,3862102⟩,
  ⟨3581814,3862059⟩,
  ⟨3581767,3862016⟩,
  ⟨3581720,3861973⟩,
  ⟨3581673,3861930⟩,
  ⟨3581626,3861887⟩,
  ⟨3581579,3861844⟩,
  ⟨3581532,3861801⟩,
  ⟨3581485,3861758⟩,
  ⟨3581438,3861715⟩,
  ⟨3581391,3861672⟩,
  ⟨3581344,3861629⟩,
  ⟨3581297,3861587⟩,
  ⟨3581250,3861544⟩,
  ⟨3581202,3861501⟩,
  ⟨3581155,3861458⟩,
  ⟨3581108,3861415⟩,
  ⟨3581061,3861372⟩,
  ⟨3581014,3861329⟩,
  ⟨3580967,3861286⟩,
  ⟨3580920,3861243⟩,
  ⟨3580873,3861200⟩,
  ⟨3580826,3861157⟩,
  ⟨3580779,3861114⟩,
  ⟨3580732,3861071⟩,
  ⟨3580685,3861028⟩,
  ⟨3580638,3860986⟩,
  ⟨3580591,3860943⟩,
  ⟨3580544,3860900⟩,
  ⟨3580497,3860857⟩
]

theorem screenA387000Block11360_11392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11360 screenA387000Boundary11392 screenA387000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11360 screenA387000Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11392_11424 : List CellEndpoint := [
  ⟨3580450,3860814⟩,
  ⟨3580403,3860771⟩,
  ⟨3580356,3860728⟩,
  ⟨3580309,3860685⟩,
  ⟨3580262,3860642⟩,
  ⟨3580215,3860600⟩,
  ⟨3580168,3860557⟩,
  ⟨3580121,3860514⟩,
  ⟨3580075,3860471⟩,
  ⟨3580028,3860428⟩,
  ⟨3579981,3860385⟩,
  ⟨3579934,3860342⟩,
  ⟨3579887,3860299⟩,
  ⟨3579840,3860257⟩,
  ⟨3579793,3860214⟩,
  ⟨3579746,3860171⟩,
  ⟨3579699,3860128⟩,
  ⟨3579652,3860085⟩,
  ⟨3579605,3860042⟩,
  ⟨3579558,3860000⟩,
  ⟨3579511,3859957⟩,
  ⟨3579464,3859914⟩,
  ⟨3579417,3859871⟩,
  ⟨3579371,3859828⟩,
  ⟨3579324,3859785⟩,
  ⟨3579277,3859743⟩,
  ⟨3579230,3859700⟩,
  ⟨3579183,3859657⟩,
  ⟨3579136,3859614⟩,
  ⟨3579089,3859571⟩,
  ⟨3579042,3859529⟩,
  ⟨3578995,3859486⟩
]

theorem screenA387000Block11392_11424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11392 screenA387000Boundary11424 screenA387000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11392 screenA387000Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11424_11456 : List CellEndpoint := [
  ⟨3578949,3859443⟩,
  ⟨3578902,3859400⟩,
  ⟨3578855,3859358⟩,
  ⟨3578808,3859315⟩,
  ⟨3578761,3859272⟩,
  ⟨3578714,3859229⟩,
  ⟨3578667,3859186⟩,
  ⟨3578620,3859144⟩,
  ⟨3578574,3859101⟩,
  ⟨3578527,3859058⟩,
  ⟨3578480,3859015⟩,
  ⟨3578433,3858973⟩,
  ⟨3578386,3858930⟩,
  ⟨3578339,3858887⟩,
  ⟨3578293,3858844⟩,
  ⟨3578246,3858802⟩,
  ⟨3578199,3858759⟩,
  ⟨3578152,3858716⟩,
  ⟨3578105,3858673⟩,
  ⟨3578058,3858631⟩,
  ⟨3578012,3858588⟩,
  ⟨3577965,3858545⟩,
  ⟨3577918,3858503⟩,
  ⟨3577871,3858460⟩,
  ⟨3577824,3858417⟩,
  ⟨3577778,3858374⟩,
  ⟨3577731,3858332⟩,
  ⟨3577684,3858289⟩,
  ⟨3577637,3858246⟩,
  ⟨3577590,3858204⟩,
  ⟨3577544,3858161⟩,
  ⟨3577497,3858118⟩
]

theorem screenA387000Block11424_11456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11424 screenA387000Boundary11456 screenA387000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11424 screenA387000Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11456_11488 : List CellEndpoint := [
  ⟨3577450,3858076⟩,
  ⟨3577403,3858033⟩,
  ⟨3577357,3857990⟩,
  ⟨3577310,3857948⟩,
  ⟨3577263,3857905⟩,
  ⟨3577216,3857862⟩,
  ⟨3577170,3857820⟩,
  ⟨3577123,3857777⟩,
  ⟨3577076,3857734⟩,
  ⟨3577029,3857692⟩,
  ⟨3576983,3857649⟩,
  ⟨3576936,3857606⟩,
  ⟨3576889,3857564⟩,
  ⟨3576842,3857521⟩,
  ⟨3576796,3857478⟩,
  ⟨3576749,3857436⟩,
  ⟨3576702,3857393⟩,
  ⟨3576656,3857351⟩,
  ⟨3576609,3857308⟩,
  ⟨3576562,3857265⟩,
  ⟨3576515,3857223⟩,
  ⟨3576469,3857180⟩,
  ⟨3576422,3857137⟩,
  ⟨3576375,3857095⟩,
  ⟨3576329,3857052⟩,
  ⟨3576282,3857010⟩,
  ⟨3576235,3856967⟩,
  ⟨3576189,3856925⟩,
  ⟨3576142,3856882⟩,
  ⟨3576095,3856839⟩,
  ⟨3576049,3856797⟩,
  ⟨3576002,3856754⟩
]

theorem screenA387000Block11456_11488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11456 screenA387000Boundary11488 screenA387000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11456 screenA387000Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11488_11520 : List CellEndpoint := [
  ⟨3575955,3856712⟩,
  ⟨3575908,3856669⟩,
  ⟨3575862,3856626⟩,
  ⟨3575815,3856584⟩,
  ⟨3575769,3856541⟩,
  ⟨3575722,3856499⟩,
  ⟨3575675,3856456⟩,
  ⟨3575629,3856414⟩,
  ⟨3575582,3856371⟩,
  ⟨3575535,3856329⟩,
  ⟨3575489,3856286⟩,
  ⟨3575442,3856243⟩,
  ⟨3575395,3856201⟩,
  ⟨3575349,3856158⟩,
  ⟨3575302,3856116⟩,
  ⟨3575255,3856073⟩,
  ⟨3575209,3856031⟩,
  ⟨3575162,3855988⟩,
  ⟨3575116,3855946⟩,
  ⟨3575069,3855903⟩,
  ⟨3575022,3855861⟩,
  ⟨3574976,3855818⟩,
  ⟨3574929,3855776⟩,
  ⟨3574883,3855733⟩,
  ⟨3574836,3855691⟩,
  ⟨3574789,3855648⟩,
  ⟨3574743,3855606⟩,
  ⟨3574696,3855563⟩,
  ⟨3574650,3855521⟩,
  ⟨3574603,3855478⟩,
  ⟨3574556,3855436⟩,
  ⟨3574510,3855393⟩
]

theorem screenA387000Block11488_11520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11488 screenA387000Boundary11520 screenA387000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11488 screenA387000Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11520_11552 : List CellEndpoint := [
  ⟨3574463,3855351⟩,
  ⟨3574417,3855308⟩,
  ⟨3574370,3855266⟩,
  ⟨3574324,3855223⟩,
  ⟨3574277,3855181⟩,
  ⟨3574230,3855139⟩,
  ⟨3574184,3855096⟩,
  ⟨3574137,3855054⟩,
  ⟨3574091,3855011⟩,
  ⟨3574044,3854969⟩,
  ⟨3573998,3854926⟩,
  ⟨3573951,3854884⟩,
  ⟨3573905,3854841⟩,
  ⟨3573858,3854799⟩,
  ⟨3573812,3854757⟩,
  ⟨3573765,3854714⟩,
  ⟨3573719,3854672⟩,
  ⟨3573672,3854629⟩,
  ⟨3573626,3854587⟩,
  ⟨3573579,3854545⟩,
  ⟨3573533,3854502⟩,
  ⟨3573486,3854460⟩,
  ⟨3573440,3854417⟩,
  ⟨3573393,3854375⟩,
  ⟨3573347,3854333⟩,
  ⟨3573300,3854290⟩,
  ⟨3573254,3854248⟩,
  ⟨3573207,3854205⟩,
  ⟨3573161,3854163⟩,
  ⟨3573114,3854121⟩,
  ⟨3573068,3854078⟩,
  ⟨3573021,3854036⟩
]

theorem screenA387000Block11520_11552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11520 screenA387000Boundary11552 screenA387000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11520 screenA387000Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11552_11584 : List CellEndpoint := [
  ⟨3572975,3853994⟩,
  ⟨3572928,3853951⟩,
  ⟨3572882,3853909⟩,
  ⟨3572835,3853866⟩,
  ⟨3572789,3853824⟩,
  ⟨3572742,3853782⟩,
  ⟨3572696,3853739⟩,
  ⟨3572650,3853697⟩,
  ⟨3572603,3853655⟩,
  ⟨3572557,3853612⟩,
  ⟨3572510,3853570⟩,
  ⟨3572464,3853528⟩,
  ⟨3572417,3853485⟩,
  ⟨3572371,3853443⟩,
  ⟨3572325,3853401⟩,
  ⟨3572278,3853358⟩,
  ⟨3572232,3853316⟩,
  ⟨3572185,3853274⟩,
  ⟨3572139,3853231⟩,
  ⟨3572093,3853189⟩,
  ⟨3572046,3853147⟩,
  ⟨3572000,3853105⟩,
  ⟨3571953,3853062⟩,
  ⟨3571907,3853020⟩,
  ⟨3571861,3852978⟩,
  ⟨3571814,3852935⟩,
  ⟨3571768,3852893⟩,
  ⟨3571721,3852851⟩,
  ⟨3571675,3852809⟩,
  ⟨3571629,3852766⟩,
  ⟨3571582,3852724⟩,
  ⟨3571536,3852682⟩
]

theorem screenA387000Block11552_11584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11552 screenA387000Boundary11584 screenA387000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11552 screenA387000Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11584_11616 : List CellEndpoint := [
  ⟨3571490,3852640⟩,
  ⟨3571443,3852597⟩,
  ⟨3571397,3852555⟩,
  ⟨3571351,3852513⟩,
  ⟨3571304,3852470⟩,
  ⟨3571258,3852428⟩,
  ⟨3571211,3852386⟩,
  ⟨3571165,3852344⟩,
  ⟨3571119,3852302⟩,
  ⟨3571072,3852259⟩,
  ⟨3571026,3852217⟩,
  ⟨3570980,3852175⟩,
  ⟨3570933,3852133⟩,
  ⟨3570887,3852090⟩,
  ⟨3570841,3852048⟩,
  ⟨3570795,3852006⟩,
  ⟨3570748,3851964⟩,
  ⟨3570702,3851922⟩,
  ⟨3570656,3851879⟩,
  ⟨3570609,3851837⟩,
  ⟨3570563,3851795⟩,
  ⟨3570517,3851753⟩,
  ⟨3570470,3851711⟩,
  ⟨3570424,3851668⟩,
  ⟨3570378,3851626⟩,
  ⟨3570331,3851584⟩,
  ⟨3570285,3851542⟩,
  ⟨3570239,3851500⟩,
  ⟨3570193,3851457⟩,
  ⟨3570146,3851415⟩,
  ⟨3570100,3851373⟩,
  ⟨3570054,3851331⟩
]

theorem screenA387000Block11584_11616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11584 screenA387000Boundary11616 screenA387000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11584 screenA387000Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11616_11648 : List CellEndpoint := [
  ⟨3570008,3851289⟩,
  ⟨3569961,3851247⟩,
  ⟨3569915,3851204⟩,
  ⟨3569869,3851162⟩,
  ⟨3569823,3851120⟩,
  ⟨3569776,3851078⟩,
  ⟨3569730,3851036⟩,
  ⟨3569684,3850994⟩,
  ⟨3569638,3850952⟩,
  ⟨3569591,3850909⟩,
  ⟨3569545,3850867⟩,
  ⟨3569499,3850825⟩,
  ⟨3569453,3850783⟩,
  ⟨3569406,3850741⟩,
  ⟨3569360,3850699⟩,
  ⟨3569314,3850657⟩,
  ⟨3569268,3850615⟩,
  ⟨3569222,3850573⟩,
  ⟨3569175,3850530⟩,
  ⟨3569129,3850488⟩,
  ⟨3569083,3850446⟩,
  ⟨3569037,3850404⟩,
  ⟨3568990,3850362⟩,
  ⟨3568944,3850320⟩,
  ⟨3568898,3850278⟩,
  ⟨3568852,3850236⟩,
  ⟨3568806,3850194⟩,
  ⟨3568760,3850152⟩,
  ⟨3568713,3850110⟩,
  ⟨3568667,3850068⟩,
  ⟨3568621,3850025⟩,
  ⟨3568575,3849983⟩
]

theorem screenA387000Block11616_11648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11616 screenA387000Boundary11648 screenA387000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11616 screenA387000Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11648_11680 : List CellEndpoint := [
  ⟨3568529,3849941⟩,
  ⟨3568483,3849899⟩,
  ⟨3568436,3849857⟩,
  ⟨3568390,3849815⟩,
  ⟨3568344,3849773⟩,
  ⟨3568298,3849731⟩,
  ⟨3568252,3849689⟩,
  ⟨3568206,3849647⟩,
  ⟨3568160,3849605⟩,
  ⟨3568113,3849563⟩,
  ⟨3568067,3849521⟩,
  ⟨3568021,3849479⟩,
  ⟨3567975,3849437⟩,
  ⟨3567929,3849395⟩,
  ⟨3567883,3849353⟩,
  ⟨3567837,3849311⟩,
  ⟨3567791,3849269⟩,
  ⟨3567744,3849227⟩,
  ⟨3567698,3849185⟩,
  ⟨3567652,3849143⟩,
  ⟨3567606,3849101⟩,
  ⟨3567560,3849059⟩,
  ⟨3567514,3849017⟩,
  ⟨3567468,3848975⟩,
  ⟨3567422,3848933⟩,
  ⟨3567376,3848891⟩,
  ⟨3567330,3848849⟩,
  ⟨3567284,3848807⟩,
  ⟨3567237,3848765⟩,
  ⟨3567191,3848723⟩,
  ⟨3567145,3848681⟩,
  ⟨3567099,3848639⟩
]

theorem screenA387000Block11648_11680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11648 screenA387000Boundary11680 screenA387000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11648 screenA387000Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11680_11712 : List CellEndpoint := [
  ⟨3567053,3848597⟩,
  ⟨3567007,3848555⟩,
  ⟨3566961,3848513⟩,
  ⟨3566915,3848471⟩,
  ⟨3566869,3848429⟩,
  ⟨3566823,3848387⟩,
  ⟨3566777,3848346⟩,
  ⟨3566731,3848304⟩,
  ⟨3566685,3848262⟩,
  ⟨3566639,3848220⟩,
  ⟨3566593,3848178⟩,
  ⟨3566547,3848136⟩,
  ⟨3566501,3848094⟩,
  ⟨3566455,3848052⟩,
  ⟨3566409,3848010⟩,
  ⟨3566363,3847968⟩,
  ⟨3566317,3847926⟩,
  ⟨3566271,3847884⟩,
  ⟨3566225,3847843⟩,
  ⟨3566179,3847801⟩,
  ⟨3566133,3847759⟩,
  ⟨3566087,3847717⟩,
  ⟨3566041,3847675⟩,
  ⟨3565995,3847633⟩,
  ⟨3565949,3847591⟩,
  ⟨3565903,3847549⟩,
  ⟨3565857,3847507⟩,
  ⟨3565811,3847466⟩,
  ⟨3565765,3847424⟩,
  ⟨3565719,3847382⟩,
  ⟨3565673,3847340⟩,
  ⟨3565627,3847298⟩
]

theorem screenA387000Block11680_11712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11680 screenA387000Boundary11712 screenA387000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11680 screenA387000Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11712_11744 : List CellEndpoint := [
  ⟨3565581,3847256⟩,
  ⟨3565535,3847214⟩,
  ⟨3565489,3847173⟩,
  ⟨3565443,3847131⟩,
  ⟨3565397,3847089⟩,
  ⟨3565351,3847047⟩,
  ⟨3565305,3847005⟩,
  ⟨3565259,3846963⟩,
  ⟨3565213,3846922⟩,
  ⟨3565167,3846880⟩,
  ⟨3565121,3846838⟩,
  ⟨3565076,3846796⟩,
  ⟨3565030,3846754⟩,
  ⟨3564984,3846713⟩,
  ⟨3564938,3846671⟩,
  ⟨3564892,3846629⟩,
  ⟨3564846,3846587⟩,
  ⟨3564800,3846545⟩,
  ⟨3564754,3846504⟩,
  ⟨3564708,3846462⟩,
  ⟨3564662,3846420⟩,
  ⟨3564616,3846378⟩,
  ⟨3564570,3846336⟩,
  ⟨3564525,3846295⟩,
  ⟨3564479,3846253⟩,
  ⟨3564433,3846211⟩,
  ⟨3564387,3846169⟩,
  ⟨3564341,3846127⟩,
  ⟨3564295,3846086⟩,
  ⟨3564249,3846044⟩,
  ⟨3564203,3846002⟩,
  ⟨3564158,3845960⟩
]

theorem screenA387000Block11712_11744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11712 screenA387000Boundary11744 screenA387000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11712 screenA387000Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11744_11776 : List CellEndpoint := [
  ⟨3564112,3845919⟩,
  ⟨3564066,3845877⟩,
  ⟨3564020,3845835⟩,
  ⟨3563974,3845793⟩,
  ⟨3563928,3845752⟩,
  ⟨3563882,3845710⟩,
  ⟨3563837,3845668⟩,
  ⟨3563791,3845627⟩,
  ⟨3563745,3845585⟩,
  ⟨3563699,3845543⟩,
  ⟨3563653,3845501⟩,
  ⟨3563607,3845460⟩,
  ⟨3563561,3845418⟩,
  ⟨3563516,3845376⟩,
  ⟨3563470,3845334⟩,
  ⟨3563424,3845293⟩,
  ⟨3563378,3845251⟩,
  ⟨3563332,3845209⟩,
  ⟨3563287,3845168⟩,
  ⟨3563241,3845126⟩,
  ⟨3563195,3845084⟩,
  ⟨3563149,3845043⟩,
  ⟨3563103,3845001⟩,
  ⟨3563058,3844959⟩,
  ⟨3563012,3844918⟩,
  ⟨3562966,3844876⟩,
  ⟨3562920,3844834⟩,
  ⟨3562874,3844793⟩,
  ⟨3562829,3844751⟩,
  ⟨3562783,3844709⟩,
  ⟨3562737,3844668⟩,
  ⟨3562691,3844626⟩
]

theorem screenA387000Block11744_11776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11744 screenA387000Boundary11776 screenA387000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11744 screenA387000Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11264_11328 : List CellEndpoint := screenA387000Rows11264_11296++screenA387000Rows11296_11328
theorem screenA387000Block11264_11328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary11328 screenA387000Rows11264_11328 :=
  screenA387000Block11264_11296.append screenA387000Block11296_11328

def screenA387000Rows11328_11392 : List CellEndpoint := screenA387000Rows11328_11360++screenA387000Rows11360_11392
theorem screenA387000Block11328_11392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11328 screenA387000Boundary11392 screenA387000Rows11328_11392 :=
  screenA387000Block11328_11360.append screenA387000Block11360_11392

def screenA387000Rows11264_11392 : List CellEndpoint := screenA387000Rows11264_11328++screenA387000Rows11328_11392
theorem screenA387000Block11264_11392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary11392 screenA387000Rows11264_11392 :=
  screenA387000Block11264_11328.append screenA387000Block11328_11392

def screenA387000Rows11392_11456 : List CellEndpoint := screenA387000Rows11392_11424++screenA387000Rows11424_11456
theorem screenA387000Block11392_11456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11392 screenA387000Boundary11456 screenA387000Rows11392_11456 :=
  screenA387000Block11392_11424.append screenA387000Block11424_11456

def screenA387000Rows11456_11520 : List CellEndpoint := screenA387000Rows11456_11488++screenA387000Rows11488_11520
theorem screenA387000Block11456_11520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11456 screenA387000Boundary11520 screenA387000Rows11456_11520 :=
  screenA387000Block11456_11488.append screenA387000Block11488_11520

def screenA387000Rows11392_11520 : List CellEndpoint := screenA387000Rows11392_11456++screenA387000Rows11456_11520
theorem screenA387000Block11392_11520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11392 screenA387000Boundary11520 screenA387000Rows11392_11520 :=
  screenA387000Block11392_11456.append screenA387000Block11456_11520

def screenA387000Rows11264_11520 : List CellEndpoint := screenA387000Rows11264_11392++screenA387000Rows11392_11520
theorem screenA387000Block11264_11520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary11520 screenA387000Rows11264_11520 :=
  screenA387000Block11264_11392.append screenA387000Block11392_11520

def screenA387000Rows11520_11584 : List CellEndpoint := screenA387000Rows11520_11552++screenA387000Rows11552_11584
theorem screenA387000Block11520_11584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11520 screenA387000Boundary11584 screenA387000Rows11520_11584 :=
  screenA387000Block11520_11552.append screenA387000Block11552_11584

def screenA387000Rows11584_11648 : List CellEndpoint := screenA387000Rows11584_11616++screenA387000Rows11616_11648
theorem screenA387000Block11584_11648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11584 screenA387000Boundary11648 screenA387000Rows11584_11648 :=
  screenA387000Block11584_11616.append screenA387000Block11616_11648

def screenA387000Rows11520_11648 : List CellEndpoint := screenA387000Rows11520_11584++screenA387000Rows11584_11648
theorem screenA387000Block11520_11648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11520 screenA387000Boundary11648 screenA387000Rows11520_11648 :=
  screenA387000Block11520_11584.append screenA387000Block11584_11648

def screenA387000Rows11648_11712 : List CellEndpoint := screenA387000Rows11648_11680++screenA387000Rows11680_11712
theorem screenA387000Block11648_11712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11648 screenA387000Boundary11712 screenA387000Rows11648_11712 :=
  screenA387000Block11648_11680.append screenA387000Block11680_11712

def screenA387000Rows11712_11776 : List CellEndpoint := screenA387000Rows11712_11744++screenA387000Rows11744_11776
theorem screenA387000Block11712_11776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11712 screenA387000Boundary11776 screenA387000Rows11712_11776 :=
  screenA387000Block11712_11744.append screenA387000Block11744_11776

def screenA387000Rows11648_11776 : List CellEndpoint := screenA387000Rows11648_11712++screenA387000Rows11712_11776
theorem screenA387000Block11648_11776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11648 screenA387000Boundary11776 screenA387000Rows11648_11776 :=
  screenA387000Block11648_11712.append screenA387000Block11712_11776

def screenA387000Rows11520_11776 : List CellEndpoint := screenA387000Rows11520_11648++screenA387000Rows11648_11776
theorem screenA387000Block11520_11776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11520 screenA387000Boundary11776 screenA387000Rows11520_11776 :=
  screenA387000Block11520_11648.append screenA387000Block11648_11776

def screenA387000Rows11264_11776 : List CellEndpoint := screenA387000Rows11264_11520++screenA387000Rows11520_11776
theorem screenA387000Block11264_11776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary11776 screenA387000Rows11264_11776 :=
  screenA387000Block11264_11520.append screenA387000Block11520_11776

end V8.RealModel.ScreenGrid
