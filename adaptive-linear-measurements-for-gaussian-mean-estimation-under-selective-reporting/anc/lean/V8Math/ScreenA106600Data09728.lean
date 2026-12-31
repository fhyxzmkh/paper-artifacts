import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows09728_09760 : List CellEndpoint := [
  ⟨3295878,3595822⟩,
  ⟨3295818,3595768⟩,
  ⟨3295759,3595715⟩,
  ⟨3295700,3595661⟩,
  ⟨3295641,3595608⟩,
  ⟨3295582,3595554⟩,
  ⟨3295523,3595501⟩,
  ⟨3295464,3595447⟩,
  ⟨3295405,3595394⟩,
  ⟨3295346,3595340⟩,
  ⟨3295287,3595287⟩,
  ⟨3295228,3595233⟩,
  ⟨3295169,3595180⟩,
  ⟨3295110,3595127⟩,
  ⟨3295051,3595073⟩,
  ⟨3294992,3595020⟩,
  ⟨3294933,3594966⟩,
  ⟨3294874,3594913⟩,
  ⟨3294815,3594859⟩,
  ⟨3294756,3594806⟩,
  ⟨3294697,3594752⟩,
  ⟨3294638,3594699⟩,
  ⟨3294579,3594646⟩,
  ⟨3294520,3594592⟩,
  ⟨3294461,3594539⟩,
  ⟨3294402,3594485⟩,
  ⟨3294343,3594432⟩,
  ⟨3294284,3594379⟩,
  ⟨3294225,3594325⟩,
  ⟨3294166,3594272⟩,
  ⟨3294107,3594219⟩,
  ⟨3294048,3594165⟩
]

theorem screenA106600Block09728_09760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09728 screenA106600Boundary09760 screenA106600Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9728 screenA106600Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09760_09792 : List CellEndpoint := [
  ⟨3293989,3594112⟩,
  ⟨3293930,3594058⟩,
  ⟨3293871,3594005⟩,
  ⟨3293812,3593952⟩,
  ⟨3293753,3593898⟩,
  ⟨3293695,3593845⟩,
  ⟨3293636,3593792⟩,
  ⟨3293577,3593738⟩,
  ⟨3293518,3593685⟩,
  ⟨3293459,3593632⟩,
  ⟨3293400,3593578⟩,
  ⟨3293341,3593525⟩,
  ⟨3293282,3593472⟩,
  ⟨3293223,3593419⟩,
  ⟨3293165,3593365⟩,
  ⟨3293106,3593312⟩,
  ⟨3293047,3593259⟩,
  ⟨3292988,3593205⟩,
  ⟨3292929,3593152⟩,
  ⟨3292870,3593099⟩,
  ⟨3292811,3593046⟩,
  ⟨3292753,3592992⟩,
  ⟨3292694,3592939⟩,
  ⟨3292635,3592886⟩,
  ⟨3292576,3592833⟩,
  ⟨3292517,3592779⟩,
  ⟨3292458,3592726⟩,
  ⟨3292400,3592673⟩,
  ⟨3292341,3592620⟩,
  ⟨3292282,3592566⟩,
  ⟨3292223,3592513⟩,
  ⟨3292164,3592460⟩
]

theorem screenA106600Block09760_09792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09760 screenA106600Boundary09792 screenA106600Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9760 screenA106600Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09792_09824 : List CellEndpoint := [
  ⟨3292106,3592407⟩,
  ⟨3292047,3592353⟩,
  ⟨3291988,3592300⟩,
  ⟨3291929,3592247⟩,
  ⟨3291871,3592194⟩,
  ⟨3291812,3592141⟩,
  ⟨3291753,3592088⟩,
  ⟨3291694,3592034⟩,
  ⟨3291635,3591981⟩,
  ⟨3291577,3591928⟩,
  ⟨3291518,3591875⟩,
  ⟨3291459,3591822⟩,
  ⟨3291401,3591769⟩,
  ⟨3291342,3591715⟩,
  ⟨3291283,3591662⟩,
  ⟨3291224,3591609⟩,
  ⟨3291166,3591556⟩,
  ⟨3291107,3591503⟩,
  ⟨3291048,3591450⟩,
  ⟨3290989,3591397⟩,
  ⟨3290931,3591343⟩,
  ⟨3290872,3591290⟩,
  ⟨3290813,3591237⟩,
  ⟨3290755,3591184⟩,
  ⟨3290696,3591131⟩,
  ⟨3290637,3591078⟩,
  ⟨3290579,3591025⟩,
  ⟨3290520,3590972⟩,
  ⟨3290461,3590919⟩,
  ⟨3290403,3590866⟩,
  ⟨3290344,3590813⟩,
  ⟨3290285,3590759⟩
]

theorem screenA106600Block09792_09824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09792 screenA106600Boundary09824 screenA106600Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9792 screenA106600Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09824_09856 : List CellEndpoint := [
  ⟨3290227,3590706⟩,
  ⟨3290168,3590653⟩,
  ⟨3290109,3590600⟩,
  ⟨3290051,3590547⟩,
  ⟨3289992,3590494⟩,
  ⟨3289934,3590441⟩,
  ⟨3289875,3590388⟩,
  ⟨3289816,3590335⟩,
  ⟨3289758,3590282⟩,
  ⟨3289699,3590229⟩,
  ⟨3289640,3590176⟩,
  ⟨3289582,3590123⟩,
  ⟨3289523,3590070⟩,
  ⟨3289465,3590017⟩,
  ⟨3289406,3589964⟩,
  ⟨3289348,3589911⟩,
  ⟨3289289,3589858⟩,
  ⟨3289230,3589805⟩,
  ⟨3289172,3589752⟩,
  ⟨3289113,3589699⟩,
  ⟨3289055,3589646⟩,
  ⟨3288996,3589593⟩,
  ⟨3288938,3589540⟩,
  ⟨3288879,3589487⟩,
  ⟨3288821,3589434⟩,
  ⟨3288762,3589381⟩,
  ⟨3288703,3589329⟩,
  ⟨3288645,3589276⟩,
  ⟨3288586,3589223⟩,
  ⟨3288528,3589170⟩,
  ⟨3288469,3589117⟩,
  ⟨3288411,3589064⟩
]

theorem screenA106600Block09824_09856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09824 screenA106600Boundary09856 screenA106600Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9824 screenA106600Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09856_09888 : List CellEndpoint := [
  ⟨3288352,3589011⟩,
  ⟨3288294,3588958⟩,
  ⟨3288235,3588905⟩,
  ⟨3288177,3588852⟩,
  ⟨3288119,3588799⟩,
  ⟨3288060,3588747⟩,
  ⟨3288002,3588694⟩,
  ⟨3287943,3588641⟩,
  ⟨3287885,3588588⟩,
  ⟨3287826,3588535⟩,
  ⟨3287768,3588482⟩,
  ⟨3287709,3588429⟩,
  ⟨3287651,3588376⟩,
  ⟨3287592,3588324⟩,
  ⟨3287534,3588271⟩,
  ⟨3287476,3588218⟩,
  ⟨3287417,3588165⟩,
  ⟨3287359,3588112⟩,
  ⟨3287300,3588059⟩,
  ⟨3287242,3588007⟩,
  ⟨3287184,3587954⟩,
  ⟨3287125,3587901⟩,
  ⟨3287067,3587848⟩,
  ⟨3287008,3587795⟩,
  ⟨3286950,3587743⟩,
  ⟨3286892,3587690⟩,
  ⟨3286833,3587637⟩,
  ⟨3286775,3587584⟩,
  ⟨3286716,3587531⟩,
  ⟨3286658,3587479⟩,
  ⟨3286600,3587426⟩,
  ⟨3286541,3587373⟩
]

theorem screenA106600Block09856_09888 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09856 screenA106600Boundary09888 screenA106600Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9856 screenA106600Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09888_09920 : List CellEndpoint := [
  ⟨3286483,3587320⟩,
  ⟨3286425,3587268⟩,
  ⟨3286366,3587215⟩,
  ⟨3286308,3587162⟩,
  ⟨3286250,3587109⟩,
  ⟨3286191,3587057⟩,
  ⟨3286133,3587004⟩,
  ⟨3286075,3586951⟩,
  ⟨3286016,3586898⟩,
  ⟨3285958,3586846⟩,
  ⟨3285900,3586793⟩,
  ⟨3285841,3586740⟩,
  ⟨3285783,3586688⟩,
  ⟨3285725,3586635⟩,
  ⟨3285667,3586582⟩,
  ⟨3285608,3586530⟩,
  ⟨3285550,3586477⟩,
  ⟨3285492,3586424⟩,
  ⟨3285434,3586371⟩,
  ⟨3285375,3586319⟩,
  ⟨3285317,3586266⟩,
  ⟨3285259,3586213⟩,
  ⟨3285201,3586161⟩,
  ⟨3285142,3586108⟩,
  ⟨3285084,3586055⟩,
  ⟨3285026,3586003⟩,
  ⟨3284968,3585950⟩,
  ⟨3284909,3585898⟩,
  ⟨3284851,3585845⟩,
  ⟨3284793,3585792⟩,
  ⟨3284735,3585740⟩,
  ⟨3284676,3585687⟩
]

theorem screenA106600Block09888_09920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09888 screenA106600Boundary09920 screenA106600Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9888 screenA106600Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09920_09952 : List CellEndpoint := [
  ⟨3284618,3585634⟩,
  ⟨3284560,3585582⟩,
  ⟨3284502,3585529⟩,
  ⟨3284444,3585477⟩,
  ⟨3284385,3585424⟩,
  ⟨3284327,3585371⟩,
  ⟨3284269,3585319⟩,
  ⟨3284211,3585266⟩,
  ⟨3284153,3585214⟩,
  ⟨3284095,3585161⟩,
  ⟨3284036,3585109⟩,
  ⟨3283978,3585056⟩,
  ⟨3283920,3585003⟩,
  ⟨3283862,3584951⟩,
  ⟨3283804,3584898⟩,
  ⟨3283746,3584846⟩,
  ⟨3283688,3584793⟩,
  ⟨3283630,3584741⟩,
  ⟨3283571,3584688⟩,
  ⟨3283513,3584636⟩,
  ⟨3283455,3584583⟩,
  ⟨3283397,3584531⟩,
  ⟨3283339,3584478⟩,
  ⟨3283281,3584426⟩,
  ⟨3283223,3584373⟩,
  ⟨3283165,3584321⟩,
  ⟨3283107,3584268⟩,
  ⟨3283049,3584216⟩,
  ⟨3282990,3584163⟩,
  ⟨3282932,3584111⟩,
  ⟨3282874,3584058⟩,
  ⟨3282816,3584006⟩
]

theorem screenA106600Block09920_09952 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09920 screenA106600Boundary09952 screenA106600Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9920 screenA106600Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09952_09984 : List CellEndpoint := [
  ⟨3282758,3583953⟩,
  ⟨3282700,3583901⟩,
  ⟨3282642,3583848⟩,
  ⟨3282584,3583796⟩,
  ⟨3282526,3583744⟩,
  ⟨3282468,3583691⟩,
  ⟨3282410,3583639⟩,
  ⟨3282352,3583586⟩,
  ⟨3282294,3583534⟩,
  ⟨3282236,3583481⟩,
  ⟨3282178,3583429⟩,
  ⟨3282120,3583377⟩,
  ⟨3282062,3583324⟩,
  ⟨3282004,3583272⟩,
  ⟨3281946,3583219⟩,
  ⟨3281888,3583167⟩,
  ⟨3281830,3583115⟩,
  ⟨3281772,3583062⟩,
  ⟨3281714,3583010⟩,
  ⟨3281656,3582957⟩,
  ⟨3281598,3582905⟩,
  ⟨3281540,3582853⟩,
  ⟨3281482,3582800⟩,
  ⟨3281424,3582748⟩,
  ⟨3281366,3582696⟩,
  ⟨3281308,3582643⟩,
  ⟨3281250,3582591⟩,
  ⟨3281192,3582539⟩,
  ⟨3281134,3582486⟩,
  ⟨3281076,3582434⟩,
  ⟨3281018,3582382⟩,
  ⟨3280961,3582329⟩
]

theorem screenA106600Block09952_09984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09952 screenA106600Boundary09984 screenA106600Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9952 screenA106600Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09984_10016 : List CellEndpoint := [
  ⟨3280903,3582277⟩,
  ⟨3280845,3582225⟩,
  ⟨3280787,3582172⟩,
  ⟨3280729,3582120⟩,
  ⟨3280671,3582068⟩,
  ⟨3280613,3582015⟩,
  ⟨3280555,3581963⟩,
  ⟨3280497,3581911⟩,
  ⟨3280439,3581858⟩,
  ⟨3280382,3581806⟩,
  ⟨3280324,3581754⟩,
  ⟨3280266,3581702⟩,
  ⟨3280208,3581649⟩,
  ⟨3280150,3581597⟩,
  ⟨3280092,3581545⟩,
  ⟨3280034,3581493⟩,
  ⟨3279976,3581440⟩,
  ⟨3279919,3581388⟩,
  ⟨3279861,3581336⟩,
  ⟨3279803,3581284⟩,
  ⟨3279745,3581231⟩,
  ⟨3279687,3581179⟩,
  ⟨3279629,3581127⟩,
  ⟨3279572,3581075⟩,
  ⟨3279514,3581023⟩,
  ⟨3279456,3580970⟩,
  ⟨3279398,3580918⟩,
  ⟨3279340,3580866⟩,
  ⟨3279283,3580814⟩,
  ⟨3279225,3580762⟩,
  ⟨3279167,3580709⟩,
  ⟨3279109,3580657⟩
]

theorem screenA106600Block09984_10016 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09984 screenA106600Boundary10016 screenA106600Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9984 screenA106600Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10016_10048 : List CellEndpoint := [
  ⟨3279052,3580605⟩,
  ⟨3278994,3580553⟩,
  ⟨3278936,3580501⟩,
  ⟨3278878,3580449⟩,
  ⟨3278821,3580396⟩,
  ⟨3278763,3580344⟩,
  ⟨3278705,3580292⟩,
  ⟨3278647,3580240⟩,
  ⟨3278590,3580188⟩,
  ⟨3278532,3580136⟩,
  ⟨3278474,3580084⟩,
  ⟨3278416,3580031⟩,
  ⟨3278359,3579979⟩,
  ⟨3278301,3579927⟩,
  ⟨3278243,3579875⟩,
  ⟨3278186,3579823⟩,
  ⟨3278128,3579771⟩,
  ⟨3278070,3579719⟩,
  ⟨3278012,3579667⟩,
  ⟨3277955,3579615⟩,
  ⟨3277897,3579563⟩,
  ⟨3277839,3579511⟩,
  ⟨3277782,3579458⟩,
  ⟨3277724,3579406⟩,
  ⟨3277666,3579354⟩,
  ⟨3277609,3579302⟩,
  ⟨3277551,3579250⟩,
  ⟨3277493,3579198⟩,
  ⟨3277436,3579146⟩,
  ⟨3277378,3579094⟩,
  ⟨3277320,3579042⟩,
  ⟨3277263,3578990⟩
]

theorem screenA106600Block10016_10048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10016 screenA106600Boundary10048 screenA106600Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10016 screenA106600Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10048_10080 : List CellEndpoint := [
  ⟨3277205,3578938⟩,
  ⟨3277148,3578886⟩,
  ⟨3277090,3578834⟩,
  ⟨3277032,3578782⟩,
  ⟨3276975,3578730⟩,
  ⟨3276917,3578678⟩,
  ⟨3276860,3578626⟩,
  ⟨3276802,3578574⟩,
  ⟨3276744,3578522⟩,
  ⟨3276687,3578470⟩,
  ⟨3276629,3578418⟩,
  ⟨3276572,3578366⟩,
  ⟨3276514,3578314⟩,
  ⟨3276456,3578262⟩,
  ⟨3276399,3578210⟩,
  ⟨3276341,3578158⟩,
  ⟨3276284,3578106⟩,
  ⟨3276226,3578054⟩,
  ⟨3276169,3578002⟩,
  ⟨3276111,3577950⟩,
  ⟨3276054,3577898⟩,
  ⟨3275996,3577846⟩,
  ⟨3275939,3577794⟩,
  ⟨3275881,3577743⟩,
  ⟨3275823,3577691⟩,
  ⟨3275766,3577639⟩,
  ⟨3275708,3577587⟩,
  ⟨3275651,3577535⟩,
  ⟨3275593,3577483⟩,
  ⟨3275536,3577431⟩,
  ⟨3275478,3577379⟩,
  ⟨3275421,3577327⟩
]

theorem screenA106600Block10048_10080 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10048 screenA106600Boundary10080 screenA106600Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10048 screenA106600Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10080_10112 : List CellEndpoint := [
  ⟨3275363,3577275⟩,
  ⟨3275306,3577224⟩,
  ⟨3275248,3577172⟩,
  ⟨3275191,3577120⟩,
  ⟨3275133,3577068⟩,
  ⟨3275076,3577016⟩,
  ⟨3275018,3576964⟩,
  ⟨3274961,3576912⟩,
  ⟨3274904,3576861⟩,
  ⟨3274846,3576809⟩,
  ⟨3274789,3576757⟩,
  ⟨3274731,3576705⟩,
  ⟨3274674,3576653⟩,
  ⟨3274616,3576601⟩,
  ⟨3274559,3576550⟩,
  ⟨3274501,3576498⟩,
  ⟨3274444,3576446⟩,
  ⟨3274387,3576394⟩,
  ⟨3274329,3576342⟩,
  ⟨3274272,3576291⟩,
  ⟨3274214,3576239⟩,
  ⟨3274157,3576187⟩,
  ⟨3274100,3576135⟩,
  ⟨3274042,3576083⟩,
  ⟨3273985,3576032⟩,
  ⟨3273927,3575980⟩,
  ⟨3273870,3575928⟩,
  ⟨3273813,3575876⟩,
  ⟨3273755,3575825⟩,
  ⟨3273698,3575773⟩,
  ⟨3273641,3575721⟩,
  ⟨3273583,3575669⟩
]

theorem screenA106600Block10080_10112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10080 screenA106600Boundary10112 screenA106600Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10080 screenA106600Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10112_10144 : List CellEndpoint := [
  ⟨3273526,3575618⟩,
  ⟨3273469,3575566⟩,
  ⟨3273411,3575514⟩,
  ⟨3273354,3575462⟩,
  ⟨3273297,3575411⟩,
  ⟨3273239,3575359⟩,
  ⟨3273182,3575307⟩,
  ⟨3273125,3575255⟩,
  ⟨3273067,3575204⟩,
  ⟨3273010,3575152⟩,
  ⟨3272953,3575100⟩,
  ⟨3272895,3575049⟩,
  ⟨3272838,3574997⟩,
  ⟨3272781,3574945⟩,
  ⟨3272723,3574894⟩,
  ⟨3272666,3574842⟩,
  ⟨3272609,3574790⟩,
  ⟨3272552,3574739⟩,
  ⟨3272494,3574687⟩,
  ⟨3272437,3574635⟩,
  ⟨3272380,3574584⟩,
  ⟨3272323,3574532⟩,
  ⟨3272265,3574480⟩,
  ⟨3272208,3574429⟩,
  ⟨3272151,3574377⟩,
  ⟨3272094,3574325⟩,
  ⟨3272036,3574274⟩,
  ⟨3271979,3574222⟩,
  ⟨3271922,3574171⟩,
  ⟨3271865,3574119⟩,
  ⟨3271807,3574067⟩,
  ⟨3271750,3574016⟩
]

theorem screenA106600Block10112_10144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10112 screenA106600Boundary10144 screenA106600Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10112 screenA106600Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10144_10176 : List CellEndpoint := [
  ⟨3271693,3573964⟩,
  ⟨3271636,3573913⟩,
  ⟨3271579,3573861⟩,
  ⟨3271521,3573809⟩,
  ⟨3271464,3573758⟩,
  ⟨3271407,3573706⟩,
  ⟨3271350,3573655⟩,
  ⟨3271293,3573603⟩,
  ⟨3271236,3573552⟩,
  ⟨3271178,3573500⟩,
  ⟨3271121,3573448⟩,
  ⟨3271064,3573397⟩,
  ⟨3271007,3573345⟩,
  ⟨3270950,3573294⟩,
  ⟨3270893,3573242⟩,
  ⟨3270835,3573191⟩,
  ⟨3270778,3573139⟩,
  ⟨3270721,3573088⟩,
  ⟨3270664,3573036⟩,
  ⟨3270607,3572985⟩,
  ⟨3270550,3572933⟩,
  ⟨3270493,3572882⟩,
  ⟨3270436,3572830⟩,
  ⟨3270378,3572779⟩,
  ⟨3270321,3572727⟩,
  ⟨3270264,3572676⟩,
  ⟨3270207,3572624⟩,
  ⟨3270150,3572573⟩,
  ⟨3270093,3572521⟩,
  ⟨3270036,3572470⟩,
  ⟨3269979,3572418⟩,
  ⟨3269922,3572367⟩
]

theorem screenA106600Block10144_10176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10144 screenA106600Boundary10176 screenA106600Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10144 screenA106600Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10176_10208 : List CellEndpoint := [
  ⟨3269865,3572315⟩,
  ⟨3269807,3572264⟩,
  ⟨3269750,3572212⟩,
  ⟨3269693,3572161⟩,
  ⟨3269636,3572110⟩,
  ⟨3269579,3572058⟩,
  ⟨3269522,3572007⟩,
  ⟨3269465,3571955⟩,
  ⟨3269408,3571904⟩,
  ⟨3269351,3571852⟩,
  ⟨3269294,3571801⟩,
  ⟨3269237,3571750⟩,
  ⟨3269180,3571698⟩,
  ⟨3269123,3571647⟩,
  ⟨3269066,3571595⟩,
  ⟨3269009,3571544⟩,
  ⟨3268952,3571493⟩,
  ⟨3268895,3571441⟩,
  ⟨3268838,3571390⟩,
  ⟨3268781,3571338⟩,
  ⟨3268724,3571287⟩,
  ⟨3268667,3571236⟩,
  ⟨3268610,3571184⟩,
  ⟨3268553,3571133⟩,
  ⟨3268496,3571082⟩,
  ⟨3268439,3571030⟩,
  ⟨3268382,3570979⟩,
  ⟨3268325,3570928⟩,
  ⟨3268268,3570876⟩,
  ⟨3268211,3570825⟩,
  ⟨3268154,3570774⟩,
  ⟨3268097,3570722⟩
]

theorem screenA106600Block10176_10208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10176 screenA106600Boundary10208 screenA106600Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10176 screenA106600Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10208_10240 : List CellEndpoint := [
  ⟨3268040,3570671⟩,
  ⟨3267983,3570620⟩,
  ⟨3267927,3570568⟩,
  ⟨3267870,3570517⟩,
  ⟨3267813,3570466⟩,
  ⟨3267756,3570415⟩,
  ⟨3267699,3570363⟩,
  ⟨3267642,3570312⟩,
  ⟨3267585,3570261⟩,
  ⟨3267528,3570209⟩,
  ⟨3267471,3570158⟩,
  ⟨3267414,3570107⟩,
  ⟨3267358,3570056⟩,
  ⟨3267301,3570004⟩,
  ⟨3267244,3569953⟩,
  ⟨3267187,3569902⟩,
  ⟨3267130,3569851⟩,
  ⟨3267073,3569799⟩,
  ⟨3267016,3569748⟩,
  ⟨3266959,3569697⟩,
  ⟨3266903,3569646⟩,
  ⟨3266846,3569594⟩,
  ⟨3266789,3569543⟩,
  ⟨3266732,3569492⟩,
  ⟨3266675,3569441⟩,
  ⟨3266618,3569390⟩,
  ⟨3266562,3569338⟩,
  ⟨3266505,3569287⟩,
  ⟨3266448,3569236⟩,
  ⟨3266391,3569185⟩,
  ⟨3266334,3569134⟩,
  ⟨3266278,3569082⟩
]

theorem screenA106600Block10208_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10208 screenA106600Boundary10240 screenA106600Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10208 screenA106600Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09728_09792 : List CellEndpoint := screenA106600Rows09728_09760++screenA106600Rows09760_09792
theorem screenA106600Block09728_09792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09728 screenA106600Boundary09792 screenA106600Rows09728_09792 :=
  screenA106600Block09728_09760.append screenA106600Block09760_09792

def screenA106600Rows09792_09856 : List CellEndpoint := screenA106600Rows09792_09824++screenA106600Rows09824_09856
theorem screenA106600Block09792_09856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09792 screenA106600Boundary09856 screenA106600Rows09792_09856 :=
  screenA106600Block09792_09824.append screenA106600Block09824_09856

def screenA106600Rows09728_09856 : List CellEndpoint := screenA106600Rows09728_09792++screenA106600Rows09792_09856
theorem screenA106600Block09728_09856 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09728 screenA106600Boundary09856 screenA106600Rows09728_09856 :=
  screenA106600Block09728_09792.append screenA106600Block09792_09856

def screenA106600Rows09856_09920 : List CellEndpoint := screenA106600Rows09856_09888++screenA106600Rows09888_09920
theorem screenA106600Block09856_09920 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09856 screenA106600Boundary09920 screenA106600Rows09856_09920 :=
  screenA106600Block09856_09888.append screenA106600Block09888_09920

def screenA106600Rows09920_09984 : List CellEndpoint := screenA106600Rows09920_09952++screenA106600Rows09952_09984
theorem screenA106600Block09920_09984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09920 screenA106600Boundary09984 screenA106600Rows09920_09984 :=
  screenA106600Block09920_09952.append screenA106600Block09952_09984

def screenA106600Rows09856_09984 : List CellEndpoint := screenA106600Rows09856_09920++screenA106600Rows09920_09984
theorem screenA106600Block09856_09984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09856 screenA106600Boundary09984 screenA106600Rows09856_09984 :=
  screenA106600Block09856_09920.append screenA106600Block09920_09984

def screenA106600Rows09728_09984 : List CellEndpoint := screenA106600Rows09728_09856++screenA106600Rows09856_09984
theorem screenA106600Block09728_09984 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09728 screenA106600Boundary09984 screenA106600Rows09728_09984 :=
  screenA106600Block09728_09856.append screenA106600Block09856_09984

def screenA106600Rows09984_10048 : List CellEndpoint := screenA106600Rows09984_10016++screenA106600Rows10016_10048
theorem screenA106600Block09984_10048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09984 screenA106600Boundary10048 screenA106600Rows09984_10048 :=
  screenA106600Block09984_10016.append screenA106600Block10016_10048

def screenA106600Rows10048_10112 : List CellEndpoint := screenA106600Rows10048_10080++screenA106600Rows10080_10112
theorem screenA106600Block10048_10112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10048 screenA106600Boundary10112 screenA106600Rows10048_10112 :=
  screenA106600Block10048_10080.append screenA106600Block10080_10112

def screenA106600Rows09984_10112 : List CellEndpoint := screenA106600Rows09984_10048++screenA106600Rows10048_10112
theorem screenA106600Block09984_10112 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09984 screenA106600Boundary10112 screenA106600Rows09984_10112 :=
  screenA106600Block09984_10048.append screenA106600Block10048_10112

def screenA106600Rows10112_10176 : List CellEndpoint := screenA106600Rows10112_10144++screenA106600Rows10144_10176
theorem screenA106600Block10112_10176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10112 screenA106600Boundary10176 screenA106600Rows10112_10176 :=
  screenA106600Block10112_10144.append screenA106600Block10144_10176

def screenA106600Rows10176_10240 : List CellEndpoint := screenA106600Rows10176_10208++screenA106600Rows10208_10240
theorem screenA106600Block10176_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10176 screenA106600Boundary10240 screenA106600Rows10176_10240 :=
  screenA106600Block10176_10208.append screenA106600Block10208_10240

def screenA106600Rows10112_10240 : List CellEndpoint := screenA106600Rows10112_10176++screenA106600Rows10176_10240
theorem screenA106600Block10112_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10112 screenA106600Boundary10240 screenA106600Rows10112_10240 :=
  screenA106600Block10112_10176.append screenA106600Block10176_10240

def screenA106600Rows09984_10240 : List CellEndpoint := screenA106600Rows09984_10112++screenA106600Rows10112_10240
theorem screenA106600Block09984_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09984 screenA106600Boundary10240 screenA106600Rows09984_10240 :=
  screenA106600Block09984_10112.append screenA106600Block10112_10240

def screenA106600Rows09728_10240 : List CellEndpoint := screenA106600Rows09728_09984++screenA106600Rows09984_10240
theorem screenA106600Block09728_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09728 screenA106600Boundary10240 screenA106600Rows09728_10240 :=
  screenA106600Block09728_09984.append screenA106600Block09984_10240

end V8.RealModel.ScreenGrid
