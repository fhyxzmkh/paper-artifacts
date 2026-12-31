import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows09728_09760 : List CellEndpoint := [
  ⟨3284725,3585732⟩,
  ⟨3284666,3585679⟩,
  ⟨3284607,3585625⟩,
  ⟨3284547,3585571⟩,
  ⟨3284488,3585518⟩,
  ⟨3284429,3585464⟩,
  ⟨3284369,3585410⟩,
  ⟨3284310,3585357⟩,
  ⟨3284251,3585303⟩,
  ⟨3284191,3585250⟩,
  ⟨3284132,3585196⟩,
  ⟨3284073,3585142⟩,
  ⟨3284013,3585089⟩,
  ⟨3283954,3585035⟩,
  ⟨3283895,3584982⟩,
  ⟨3283836,3584928⟩,
  ⟨3283776,3584875⟩,
  ⟨3283717,3584821⟩,
  ⟨3283658,3584767⟩,
  ⟨3283599,3584714⟩,
  ⟨3283539,3584660⟩,
  ⟨3283480,3584607⟩,
  ⟨3283421,3584553⟩,
  ⟨3283362,3584500⟩,
  ⟨3283302,3584446⟩,
  ⟨3283243,3584393⟩,
  ⟨3283184,3584339⟩,
  ⟨3283125,3584286⟩,
  ⟨3283065,3584232⟩,
  ⟨3283006,3584179⟩,
  ⟨3282947,3584125⟩,
  ⟨3282888,3584071⟩
]

theorem screenA102700Block09728_09760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09728 screenA102700Boundary09760 screenA102700Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9728 screenA102700Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09760_09792 : List CellEndpoint := [
  ⟨3282829,3584018⟩,
  ⟨3282769,3583965⟩,
  ⟨3282710,3583911⟩,
  ⟨3282651,3583858⟩,
  ⟨3282592,3583804⟩,
  ⟨3282533,3583751⟩,
  ⟨3282474,3583697⟩,
  ⟨3282414,3583644⟩,
  ⟨3282355,3583590⟩,
  ⟨3282296,3583537⟩,
  ⟨3282237,3583483⟩,
  ⟨3282178,3583430⟩,
  ⟨3282119,3583376⟩,
  ⟨3282059,3583323⟩,
  ⟨3282000,3583270⟩,
  ⟨3281941,3583216⟩,
  ⟨3281882,3583163⟩,
  ⟨3281823,3583109⟩,
  ⟨3281764,3583056⟩,
  ⟨3281705,3583002⟩,
  ⟨3281646,3582949⟩,
  ⟨3281587,3582896⟩,
  ⟨3281527,3582842⟩,
  ⟨3281468,3582789⟩,
  ⟨3281409,3582736⟩,
  ⟨3281350,3582682⟩,
  ⟨3281291,3582629⟩,
  ⟨3281232,3582575⟩,
  ⟨3281173,3582522⟩,
  ⟨3281114,3582469⟩,
  ⟨3281055,3582415⟩,
  ⟨3280996,3582362⟩
]

theorem screenA102700Block09760_09792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09760 screenA102700Boundary09792 screenA102700Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9760 screenA102700Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09792_09824 : List CellEndpoint := [
  ⟨3280937,3582309⟩,
  ⟨3280878,3582255⟩,
  ⟨3280819,3582202⟩,
  ⟨3280760,3582149⟩,
  ⟨3280700,3582095⟩,
  ⟨3280641,3582042⟩,
  ⟨3280582,3581989⟩,
  ⟨3280523,3581935⟩,
  ⟨3280464,3581882⟩,
  ⟨3280405,3581829⟩,
  ⟨3280346,3581775⟩,
  ⟨3280287,3581722⟩,
  ⟨3280228,3581669⟩,
  ⟨3280169,3581616⟩,
  ⟨3280110,3581562⟩,
  ⟨3280051,3581509⟩,
  ⟨3279992,3581456⟩,
  ⟨3279933,3581403⟩,
  ⟨3279874,3581349⟩,
  ⟨3279815,3581296⟩,
  ⟨3279757,3581243⟩,
  ⟨3279698,3581190⟩,
  ⟨3279639,3581136⟩,
  ⟨3279580,3581083⟩,
  ⟨3279521,3581030⟩,
  ⟨3279462,3580977⟩,
  ⟨3279403,3580923⟩,
  ⟨3279344,3580870⟩,
  ⟨3279285,3580817⟩,
  ⟨3279226,3580764⟩,
  ⟨3279167,3580711⟩,
  ⟨3279108,3580657⟩
]

theorem screenA102700Block09792_09824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09792 screenA102700Boundary09824 screenA102700Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9792 screenA102700Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09824_09856 : List CellEndpoint := [
  ⟨3279049,3580604⟩,
  ⟨3278990,3580551⟩,
  ⟨3278932,3580498⟩,
  ⟨3278873,3580445⟩,
  ⟨3278814,3580391⟩,
  ⟨3278755,3580338⟩,
  ⟨3278696,3580285⟩,
  ⟨3278637,3580232⟩,
  ⟨3278578,3580179⟩,
  ⟨3278520,3580126⟩,
  ⟨3278461,3580072⟩,
  ⟨3278402,3580019⟩,
  ⟨3278343,3579966⟩,
  ⟨3278284,3579913⟩,
  ⟨3278225,3579860⟩,
  ⟨3278166,3579807⟩,
  ⟨3278108,3579754⟩,
  ⟨3278049,3579701⟩,
  ⟨3277990,3579647⟩,
  ⟨3277931,3579594⟩,
  ⟨3277872,3579541⟩,
  ⟨3277814,3579488⟩,
  ⟨3277755,3579435⟩,
  ⟨3277696,3579382⟩,
  ⟨3277637,3579329⟩,
  ⟨3277578,3579276⟩,
  ⟨3277520,3579223⟩,
  ⟨3277461,3579170⟩,
  ⟨3277402,3579117⟩,
  ⟨3277343,3579064⟩,
  ⟨3277285,3579011⟩,
  ⟨3277226,3578958⟩
]

theorem screenA102700Block09824_09856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09824 screenA102700Boundary09856 screenA102700Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9824 screenA102700Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09856_09888 : List CellEndpoint := [
  ⟨3277167,3578904⟩,
  ⟨3277108,3578851⟩,
  ⟨3277050,3578798⟩,
  ⟨3276991,3578745⟩,
  ⟨3276932,3578692⟩,
  ⟨3276873,3578639⟩,
  ⟨3276815,3578586⟩,
  ⟨3276756,3578533⟩,
  ⟨3276697,3578480⟩,
  ⟨3276638,3578427⟩,
  ⟨3276580,3578374⟩,
  ⟨3276521,3578321⟩,
  ⟨3276462,3578268⟩,
  ⟨3276404,3578215⟩,
  ⟨3276345,3578162⟩,
  ⟨3276286,3578109⟩,
  ⟨3276228,3578056⟩,
  ⟨3276169,3578003⟩,
  ⟨3276110,3577951⟩,
  ⟨3276052,3577898⟩,
  ⟨3275993,3577845⟩,
  ⟨3275934,3577792⟩,
  ⟨3275876,3577739⟩,
  ⟨3275817,3577686⟩,
  ⟨3275758,3577633⟩,
  ⟨3275700,3577580⟩,
  ⟨3275641,3577527⟩,
  ⟨3275582,3577474⟩,
  ⟨3275524,3577421⟩,
  ⟨3275465,3577368⟩,
  ⟨3275407,3577315⟩,
  ⟨3275348,3577263⟩
]

theorem screenA102700Block09856_09888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09856 screenA102700Boundary09888 screenA102700Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9856 screenA102700Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09888_09920 : List CellEndpoint := [
  ⟨3275289,3577210⟩,
  ⟨3275231,3577157⟩,
  ⟨3275172,3577104⟩,
  ⟨3275113,3577051⟩,
  ⟨3275055,3576998⟩,
  ⟨3274996,3576945⟩,
  ⟨3274938,3576892⟩,
  ⟨3274879,3576840⟩,
  ⟨3274821,3576787⟩,
  ⟨3274762,3576734⟩,
  ⟨3274703,3576681⟩,
  ⟨3274645,3576628⟩,
  ⟨3274586,3576575⟩,
  ⟨3274528,3576522⟩,
  ⟨3274469,3576470⟩,
  ⟨3274411,3576417⟩,
  ⟨3274352,3576364⟩,
  ⟨3274294,3576311⟩,
  ⟨3274235,3576258⟩,
  ⟨3274176,3576206⟩,
  ⟨3274118,3576153⟩,
  ⟨3274059,3576100⟩,
  ⟨3274001,3576047⟩,
  ⟨3273942,3575994⟩,
  ⟨3273884,3575942⟩,
  ⟨3273825,3575889⟩,
  ⟨3273767,3575836⟩,
  ⟨3273708,3575783⟩,
  ⟨3273650,3575731⟩,
  ⟨3273592,3575678⟩,
  ⟨3273533,3575625⟩,
  ⟨3273475,3575572⟩
]

theorem screenA102700Block09888_09920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09888 screenA102700Boundary09920 screenA102700Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9888 screenA102700Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09920_09952 : List CellEndpoint := [
  ⟨3273416,3575520⟩,
  ⟨3273358,3575467⟩,
  ⟨3273299,3575414⟩,
  ⟨3273241,3575361⟩,
  ⟨3273182,3575309⟩,
  ⟨3273124,3575256⟩,
  ⟨3273065,3575203⟩,
  ⟨3273007,3575150⟩,
  ⟨3272949,3575098⟩,
  ⟨3272890,3575045⟩,
  ⟨3272832,3574992⟩,
  ⟨3272773,3574940⟩,
  ⟨3272715,3574887⟩,
  ⟨3272657,3574834⟩,
  ⟨3272598,3574782⟩,
  ⟨3272540,3574729⟩,
  ⟨3272481,3574676⟩,
  ⟨3272423,3574624⟩,
  ⟨3272365,3574571⟩,
  ⟨3272306,3574518⟩,
  ⟨3272248,3574466⟩,
  ⟨3272190,3574413⟩,
  ⟨3272131,3574360⟩,
  ⟨3272073,3574308⟩,
  ⟨3272014,3574255⟩,
  ⟨3271956,3574202⟩,
  ⟨3271898,3574150⟩,
  ⟨3271839,3574097⟩,
  ⟨3271781,3574045⟩,
  ⟨3271723,3573992⟩,
  ⟨3271664,3573939⟩,
  ⟨3271606,3573887⟩
]

theorem screenA102700Block09920_09952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09920 screenA102700Boundary09952 screenA102700Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9920 screenA102700Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09952_09984 : List CellEndpoint := [
  ⟨3271548,3573834⟩,
  ⟨3271489,3573782⟩,
  ⟨3271431,3573729⟩,
  ⟨3271373,3573676⟩,
  ⟨3271315,3573624⟩,
  ⟨3271256,3573571⟩,
  ⟨3271198,3573519⟩,
  ⟨3271140,3573466⟩,
  ⟨3271081,3573414⟩,
  ⟨3271023,3573361⟩,
  ⟨3270965,3573308⟩,
  ⟨3270907,3573256⟩,
  ⟨3270848,3573203⟩,
  ⟨3270790,3573151⟩,
  ⟨3270732,3573098⟩,
  ⟨3270674,3573046⟩,
  ⟨3270615,3572993⟩,
  ⟨3270557,3572941⟩,
  ⟨3270499,3572888⟩,
  ⟨3270441,3572836⟩,
  ⟨3270382,3572783⟩,
  ⟨3270324,3572731⟩,
  ⟨3270266,3572678⟩,
  ⟨3270208,3572626⟩,
  ⟨3270149,3572573⟩,
  ⟨3270091,3572521⟩,
  ⟨3270033,3572468⟩,
  ⟨3269975,3572416⟩,
  ⟨3269917,3572363⟩,
  ⟨3269858,3572311⟩,
  ⟨3269800,3572258⟩,
  ⟨3269742,3572206⟩
]

theorem screenA102700Block09952_09984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09952 screenA102700Boundary09984 screenA102700Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9952 screenA102700Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09984_10016 : List CellEndpoint := [
  ⟨3269684,3572154⟩,
  ⟨3269626,3572101⟩,
  ⟨3269568,3572049⟩,
  ⟨3269509,3571996⟩,
  ⟨3269451,3571944⟩,
  ⟨3269393,3571891⟩,
  ⟨3269335,3571839⟩,
  ⟨3269277,3571787⟩,
  ⟨3269219,3571734⟩,
  ⟨3269160,3571682⟩,
  ⟨3269102,3571629⟩,
  ⟨3269044,3571577⟩,
  ⟨3268986,3571524⟩,
  ⟨3268928,3571472⟩,
  ⟨3268870,3571420⟩,
  ⟨3268812,3571367⟩,
  ⟨3268754,3571315⟩,
  ⟨3268696,3571263⟩,
  ⟨3268637,3571210⟩,
  ⟨3268579,3571158⟩,
  ⟨3268521,3571105⟩,
  ⟨3268463,3571053⟩,
  ⟨3268405,3571001⟩,
  ⟨3268347,3570948⟩,
  ⟨3268289,3570896⟩,
  ⟨3268231,3570844⟩,
  ⟨3268173,3570791⟩,
  ⟨3268115,3570739⟩,
  ⟨3268057,3570687⟩,
  ⟨3267999,3570634⟩,
  ⟨3267941,3570582⟩,
  ⟨3267883,3570530⟩
]

theorem screenA102700Block09984_10016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09984 screenA102700Boundary10016 screenA102700Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9984 screenA102700Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10016_10048 : List CellEndpoint := [
  ⟨3267825,3570478⟩,
  ⟨3267767,3570425⟩,
  ⟨3267709,3570373⟩,
  ⟨3267651,3570321⟩,
  ⟨3267593,3570268⟩,
  ⟨3267535,3570216⟩,
  ⟨3267477,3570164⟩,
  ⟨3267419,3570112⟩,
  ⟨3267361,3570059⟩,
  ⟨3267303,3570007⟩,
  ⟨3267245,3569955⟩,
  ⟨3267187,3569903⟩,
  ⟨3267129,3569850⟩,
  ⟨3267071,3569798⟩,
  ⟨3267013,3569746⟩,
  ⟨3266955,3569694⟩,
  ⟨3266897,3569641⟩,
  ⟨3266839,3569589⟩,
  ⟨3266781,3569537⟩,
  ⟨3266723,3569485⟩,
  ⟨3266665,3569432⟩,
  ⟨3266607,3569380⟩,
  ⟨3266549,3569328⟩,
  ⟨3266491,3569276⟩,
  ⟨3266433,3569224⟩,
  ⟨3266375,3569171⟩,
  ⟨3266317,3569119⟩,
  ⟨3266260,3569067⟩,
  ⟨3266202,3569015⟩,
  ⟨3266144,3568963⟩,
  ⟨3266086,3568911⟩,
  ⟨3266028,3568858⟩
]

theorem screenA102700Block10016_10048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10016 screenA102700Boundary10048 screenA102700Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10016 screenA102700Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10048_10080 : List CellEndpoint := [
  ⟨3265970,3568806⟩,
  ⟨3265912,3568754⟩,
  ⟨3265854,3568702⟩,
  ⟨3265796,3568650⟩,
  ⟨3265739,3568598⟩,
  ⟨3265681,3568546⟩,
  ⟨3265623,3568493⟩,
  ⟨3265565,3568441⟩,
  ⟨3265507,3568389⟩,
  ⟨3265449,3568337⟩,
  ⟨3265391,3568285⟩,
  ⟨3265333,3568233⟩,
  ⟨3265276,3568181⟩,
  ⟨3265218,3568129⟩,
  ⟨3265160,3568077⟩,
  ⟨3265102,3568024⟩,
  ⟨3265044,3567972⟩,
  ⟨3264986,3567920⟩,
  ⟨3264929,3567868⟩,
  ⟨3264871,3567816⟩,
  ⟨3264813,3567764⟩,
  ⟨3264755,3567712⟩,
  ⟨3264697,3567660⟩,
  ⟨3264640,3567608⟩,
  ⟨3264582,3567556⟩,
  ⟨3264524,3567504⟩,
  ⟨3264466,3567452⟩,
  ⟨3264409,3567400⟩,
  ⟨3264351,3567348⟩,
  ⟨3264293,3567296⟩,
  ⟨3264235,3567244⟩,
  ⟨3264177,3567192⟩
]

theorem screenA102700Block10048_10080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10048 screenA102700Boundary10080 screenA102700Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10048 screenA102700Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10080_10112 : List CellEndpoint := [
  ⟨3264120,3567140⟩,
  ⟨3264062,3567088⟩,
  ⟨3264004,3567036⟩,
  ⟨3263946,3566984⟩,
  ⟨3263889,3566932⟩,
  ⟨3263831,3566880⟩,
  ⟨3263773,3566828⟩,
  ⟨3263716,3566776⟩,
  ⟨3263658,3566724⟩,
  ⟨3263600,3566672⟩,
  ⟨3263542,3566620⟩,
  ⟨3263485,3566568⟩,
  ⟨3263427,3566516⟩,
  ⟨3263369,3566464⟩,
  ⟨3263312,3566412⟩,
  ⟨3263254,3566360⟩,
  ⟨3263196,3566308⟩,
  ⟨3263139,3566256⟩,
  ⟨3263081,3566204⟩,
  ⟨3263023,3566152⟩,
  ⟨3262966,3566100⟩,
  ⟨3262908,3566048⟩,
  ⟨3262850,3565996⟩,
  ⟨3262793,3565944⟩,
  ⟨3262735,3565893⟩,
  ⟨3262677,3565841⟩,
  ⟨3262620,3565789⟩,
  ⟨3262562,3565737⟩,
  ⟨3262504,3565685⟩,
  ⟨3262447,3565633⟩,
  ⟨3262389,3565581⟩,
  ⟨3262332,3565529⟩
]

theorem screenA102700Block10080_10112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10080 screenA102700Boundary10112 screenA102700Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10080 screenA102700Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10112_10144 : List CellEndpoint := [
  ⟨3262274,3565477⟩,
  ⟨3262216,3565426⟩,
  ⟨3262159,3565374⟩,
  ⟨3262101,3565322⟩,
  ⟨3262044,3565270⟩,
  ⟨3261986,3565218⟩,
  ⟨3261928,3565166⟩,
  ⟨3261871,3565115⟩,
  ⟨3261813,3565063⟩,
  ⟨3261756,3565011⟩,
  ⟨3261698,3564959⟩,
  ⟨3261641,3564907⟩,
  ⟨3261583,3564855⟩,
  ⟨3261526,3564804⟩,
  ⟨3261468,3564752⟩,
  ⟨3261410,3564700⟩,
  ⟨3261353,3564648⟩,
  ⟨3261295,3564596⟩,
  ⟨3261238,3564545⟩,
  ⟨3261180,3564493⟩,
  ⟨3261123,3564441⟩,
  ⟨3261065,3564389⟩,
  ⟨3261008,3564337⟩,
  ⟨3260950,3564286⟩,
  ⟨3260893,3564234⟩,
  ⟨3260835,3564182⟩,
  ⟨3260778,3564130⟩,
  ⟨3260720,3564079⟩,
  ⟨3260663,3564027⟩,
  ⟨3260605,3563975⟩,
  ⟨3260548,3563923⟩,
  ⟨3260490,3563872⟩
]

theorem screenA102700Block10112_10144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10112 screenA102700Boundary10144 screenA102700Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10112 screenA102700Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10144_10176 : List CellEndpoint := [
  ⟨3260433,3563820⟩,
  ⟨3260376,3563768⟩,
  ⟨3260318,3563717⟩,
  ⟨3260261,3563665⟩,
  ⟨3260203,3563613⟩,
  ⟨3260146,3563561⟩,
  ⟨3260088,3563510⟩,
  ⟨3260031,3563458⟩,
  ⟨3259973,3563406⟩,
  ⟨3259916,3563355⟩,
  ⟨3259858,3563303⟩,
  ⟨3259801,3563251⟩,
  ⟨3259744,3563200⟩,
  ⟨3259686,3563148⟩,
  ⟨3259629,3563096⟩,
  ⟨3259571,3563045⟩,
  ⟨3259514,3562993⟩,
  ⟨3259457,3562941⟩,
  ⟨3259399,3562890⟩,
  ⟨3259342,3562838⟩,
  ⟨3259284,3562786⟩,
  ⟨3259227,3562735⟩,
  ⟨3259170,3562683⟩,
  ⟨3259112,3562631⟩,
  ⟨3259055,3562580⟩,
  ⟨3258998,3562528⟩,
  ⟨3258940,3562477⟩,
  ⟨3258883,3562425⟩,
  ⟨3258825,3562373⟩,
  ⟨3258768,3562322⟩,
  ⟨3258711,3562270⟩,
  ⟨3258653,3562219⟩
]

theorem screenA102700Block10144_10176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10144 screenA102700Boundary10176 screenA102700Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10144 screenA102700Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10176_10208 : List CellEndpoint := [
  ⟨3258596,3562167⟩,
  ⟨3258539,3562115⟩,
  ⟨3258481,3562064⟩,
  ⟨3258424,3562012⟩,
  ⟨3258367,3561961⟩,
  ⟨3258309,3561909⟩,
  ⟨3258252,3561858⟩,
  ⟨3258195,3561806⟩,
  ⟨3258137,3561754⟩,
  ⟨3258080,3561703⟩,
  ⟨3258023,3561651⟩,
  ⟨3257966,3561600⟩,
  ⟨3257908,3561548⟩,
  ⟨3257851,3561497⟩,
  ⟨3257794,3561445⟩,
  ⟨3257736,3561394⟩,
  ⟨3257679,3561342⟩,
  ⟨3257622,3561291⟩,
  ⟨3257565,3561239⟩,
  ⟨3257507,3561188⟩,
  ⟨3257450,3561136⟩,
  ⟨3257393,3561085⟩,
  ⟨3257336,3561033⟩,
  ⟨3257278,3560982⟩,
  ⟨3257221,3560930⟩,
  ⟨3257164,3560879⟩,
  ⟨3257107,3560827⟩,
  ⟨3257050,3560776⟩,
  ⟨3256992,3560724⟩,
  ⟨3256935,3560673⟩,
  ⟨3256878,3560621⟩,
  ⟨3256821,3560570⟩
]

theorem screenA102700Block10176_10208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10176 screenA102700Boundary10208 screenA102700Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10176 screenA102700Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10208_10240 : List CellEndpoint := [
  ⟨3256764,3560519⟩,
  ⟨3256706,3560467⟩,
  ⟨3256649,3560416⟩,
  ⟨3256592,3560364⟩,
  ⟨3256535,3560313⟩,
  ⟨3256478,3560261⟩,
  ⟨3256421,3560210⟩,
  ⟨3256363,3560159⟩,
  ⟨3256306,3560107⟩,
  ⟨3256249,3560056⟩,
  ⟨3256192,3560004⟩,
  ⟨3256135,3559953⟩,
  ⟨3256078,3559902⟩,
  ⟨3256020,3559850⟩,
  ⟨3255963,3559799⟩,
  ⟨3255906,3559747⟩,
  ⟨3255849,3559696⟩,
  ⟨3255792,3559645⟩,
  ⟨3255735,3559593⟩,
  ⟨3255678,3559542⟩,
  ⟨3255621,3559491⟩,
  ⟨3255563,3559439⟩,
  ⟨3255506,3559388⟩,
  ⟨3255449,3559336⟩,
  ⟨3255392,3559285⟩,
  ⟨3255335,3559234⟩,
  ⟨3255278,3559182⟩,
  ⟨3255221,3559131⟩,
  ⟨3255164,3559080⟩,
  ⟨3255107,3559029⟩,
  ⟨3255050,3558977⟩,
  ⟨3254993,3558926⟩
]

theorem screenA102700Block10208_10240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10208 screenA102700Boundary10240 screenA102700Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10208 screenA102700Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09728_09792 : List CellEndpoint := screenA102700Rows09728_09760++screenA102700Rows09760_09792
theorem screenA102700Block09728_09792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09728 screenA102700Boundary09792 screenA102700Rows09728_09792 :=
  screenA102700Block09728_09760.append screenA102700Block09760_09792

def screenA102700Rows09792_09856 : List CellEndpoint := screenA102700Rows09792_09824++screenA102700Rows09824_09856
theorem screenA102700Block09792_09856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09792 screenA102700Boundary09856 screenA102700Rows09792_09856 :=
  screenA102700Block09792_09824.append screenA102700Block09824_09856

def screenA102700Rows09728_09856 : List CellEndpoint := screenA102700Rows09728_09792++screenA102700Rows09792_09856
theorem screenA102700Block09728_09856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09728 screenA102700Boundary09856 screenA102700Rows09728_09856 :=
  screenA102700Block09728_09792.append screenA102700Block09792_09856

def screenA102700Rows09856_09920 : List CellEndpoint := screenA102700Rows09856_09888++screenA102700Rows09888_09920
theorem screenA102700Block09856_09920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09856 screenA102700Boundary09920 screenA102700Rows09856_09920 :=
  screenA102700Block09856_09888.append screenA102700Block09888_09920

def screenA102700Rows09920_09984 : List CellEndpoint := screenA102700Rows09920_09952++screenA102700Rows09952_09984
theorem screenA102700Block09920_09984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09920 screenA102700Boundary09984 screenA102700Rows09920_09984 :=
  screenA102700Block09920_09952.append screenA102700Block09952_09984

def screenA102700Rows09856_09984 : List CellEndpoint := screenA102700Rows09856_09920++screenA102700Rows09920_09984
theorem screenA102700Block09856_09984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09856 screenA102700Boundary09984 screenA102700Rows09856_09984 :=
  screenA102700Block09856_09920.append screenA102700Block09920_09984

def screenA102700Rows09728_09984 : List CellEndpoint := screenA102700Rows09728_09856++screenA102700Rows09856_09984
theorem screenA102700Block09728_09984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09728 screenA102700Boundary09984 screenA102700Rows09728_09984 :=
  screenA102700Block09728_09856.append screenA102700Block09856_09984

def screenA102700Rows09984_10048 : List CellEndpoint := screenA102700Rows09984_10016++screenA102700Rows10016_10048
theorem screenA102700Block09984_10048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09984 screenA102700Boundary10048 screenA102700Rows09984_10048 :=
  screenA102700Block09984_10016.append screenA102700Block10016_10048

def screenA102700Rows10048_10112 : List CellEndpoint := screenA102700Rows10048_10080++screenA102700Rows10080_10112
theorem screenA102700Block10048_10112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10048 screenA102700Boundary10112 screenA102700Rows10048_10112 :=
  screenA102700Block10048_10080.append screenA102700Block10080_10112

def screenA102700Rows09984_10112 : List CellEndpoint := screenA102700Rows09984_10048++screenA102700Rows10048_10112
theorem screenA102700Block09984_10112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09984 screenA102700Boundary10112 screenA102700Rows09984_10112 :=
  screenA102700Block09984_10048.append screenA102700Block10048_10112

def screenA102700Rows10112_10176 : List CellEndpoint := screenA102700Rows10112_10144++screenA102700Rows10144_10176
theorem screenA102700Block10112_10176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10112 screenA102700Boundary10176 screenA102700Rows10112_10176 :=
  screenA102700Block10112_10144.append screenA102700Block10144_10176

def screenA102700Rows10176_10240 : List CellEndpoint := screenA102700Rows10176_10208++screenA102700Rows10208_10240
theorem screenA102700Block10176_10240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10176 screenA102700Boundary10240 screenA102700Rows10176_10240 :=
  screenA102700Block10176_10208.append screenA102700Block10208_10240

def screenA102700Rows10112_10240 : List CellEndpoint := screenA102700Rows10112_10176++screenA102700Rows10176_10240
theorem screenA102700Block10112_10240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10112 screenA102700Boundary10240 screenA102700Rows10112_10240 :=
  screenA102700Block10112_10176.append screenA102700Block10176_10240

def screenA102700Rows09984_10240 : List CellEndpoint := screenA102700Rows09984_10112++screenA102700Rows10112_10240
theorem screenA102700Block09984_10240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09984 screenA102700Boundary10240 screenA102700Rows09984_10240 :=
  screenA102700Block09984_10112.append screenA102700Block10112_10240

def screenA102700Rows09728_10240 : List CellEndpoint := screenA102700Rows09728_09984++screenA102700Rows09984_10240
theorem screenA102700Block09728_10240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09728 screenA102700Boundary10240 screenA102700Rows09728_10240 :=
  screenA102700Block09728_09984.append screenA102700Block09984_10240

end V8.RealModel.ScreenGrid
