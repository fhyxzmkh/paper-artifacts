import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows13312_13344 : List CellEndpoint := [
  ⟨3584806,3867470⟩,
  ⟨3584766,3867433⟩,
  ⟨3584725,3867397⟩,
  ⟨3584684,3867360⟩,
  ⟨3584644,3867323⟩,
  ⟨3584603,3867287⟩,
  ⟨3584562,3867250⟩,
  ⟨3584521,3867213⟩,
  ⟨3584481,3867177⟩,
  ⟨3584440,3867140⟩,
  ⟨3584399,3867104⟩,
  ⟨3584359,3867067⟩,
  ⟨3584318,3867030⟩,
  ⟨3584277,3866994⟩,
  ⟨3584236,3866957⟩,
  ⟨3584196,3866920⟩,
  ⟨3584155,3866884⟩,
  ⟨3584114,3866847⟩,
  ⟨3584074,3866811⟩,
  ⟨3584033,3866774⟩,
  ⟨3583992,3866737⟩,
  ⟨3583952,3866701⟩,
  ⟨3583911,3866664⟩,
  ⟨3583870,3866628⟩,
  ⟨3583830,3866591⟩,
  ⟨3583789,3866554⟩,
  ⟨3583748,3866518⟩,
  ⟨3583708,3866481⟩,
  ⟨3583667,3866445⟩,
  ⟨3583626,3866408⟩,
  ⟨3583586,3866372⟩,
  ⟨3583545,3866335⟩
]

theorem screenB531900Block13312_13344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary13344 screenB531900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13312 screenB531900Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13344_13376 : List CellEndpoint := [
  ⟨3583504,3866298⟩,
  ⟨3583464,3866262⟩,
  ⟨3583423,3866225⟩,
  ⟨3583382,3866189⟩,
  ⟨3583342,3866152⟩,
  ⟨3583301,3866116⟩,
  ⟨3583260,3866079⟩,
  ⟨3583220,3866042⟩,
  ⟨3583179,3866006⟩,
  ⟨3583138,3865969⟩,
  ⟨3583098,3865933⟩,
  ⟨3583057,3865896⟩,
  ⟨3583016,3865860⟩,
  ⟨3582976,3865823⟩,
  ⟨3582935,3865787⟩,
  ⟨3582895,3865750⟩,
  ⟨3582854,3865714⟩,
  ⟨3582813,3865677⟩,
  ⟨3582773,3865641⟩,
  ⟨3582732,3865604⟩,
  ⟨3582691,3865567⟩,
  ⟨3582651,3865531⟩,
  ⟨3582610,3865494⟩,
  ⟨3582570,3865458⟩,
  ⟨3582529,3865421⟩,
  ⟨3582488,3865385⟩,
  ⟨3582448,3865348⟩,
  ⟨3582407,3865312⟩,
  ⟨3582367,3865275⟩,
  ⟨3582326,3865239⟩,
  ⟨3582285,3865202⟩,
  ⟨3582245,3865166⟩
]

theorem screenB531900Block13344_13376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13344 screenB531900Boundary13376 screenB531900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13344 screenB531900Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13376_13408 : List CellEndpoint := [
  ⟨3582204,3865129⟩,
  ⟨3582164,3865093⟩,
  ⟨3582123,3865056⟩,
  ⟨3582083,3865020⟩,
  ⟨3582042,3864983⟩,
  ⟨3582001,3864947⟩,
  ⟨3581961,3864910⟩,
  ⟨3581920,3864874⟩,
  ⟨3581880,3864838⟩,
  ⟨3581839,3864801⟩,
  ⟨3581799,3864765⟩,
  ⟨3581758,3864728⟩,
  ⟨3581718,3864692⟩,
  ⟨3581677,3864655⟩,
  ⟨3581636,3864619⟩,
  ⟨3581596,3864582⟩,
  ⟨3581555,3864546⟩,
  ⟨3581515,3864509⟩,
  ⟨3581474,3864473⟩,
  ⟨3581434,3864436⟩,
  ⟨3581393,3864400⟩,
  ⟨3581353,3864364⟩,
  ⟨3581312,3864327⟩,
  ⟨3581272,3864291⟩,
  ⟨3581231,3864254⟩,
  ⟨3581191,3864218⟩,
  ⟨3581150,3864181⟩,
  ⟨3581110,3864145⟩,
  ⟨3581069,3864109⟩,
  ⟨3581028,3864072⟩,
  ⟨3580988,3864036⟩,
  ⟨3580947,3863999⟩
]

theorem screenB531900Block13376_13408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13376 screenB531900Boundary13408 screenB531900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13376 screenB531900Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13408_13440 : List CellEndpoint := [
  ⟨3580907,3863963⟩,
  ⟨3580866,3863926⟩,
  ⟨3580826,3863890⟩,
  ⟨3580785,3863854⟩,
  ⟨3580745,3863817⟩,
  ⟨3580704,3863781⟩,
  ⟨3580664,3863744⟩,
  ⟨3580624,3863708⟩,
  ⟨3580583,3863672⟩,
  ⟨3580543,3863635⟩,
  ⟨3580502,3863599⟩,
  ⟨3580462,3863562⟩,
  ⟨3580421,3863526⟩,
  ⟨3580381,3863490⟩,
  ⟨3580340,3863453⟩,
  ⟨3580300,3863417⟩,
  ⟨3580259,3863380⟩,
  ⟨3580219,3863344⟩,
  ⟨3580178,3863308⟩,
  ⟨3580138,3863271⟩,
  ⟨3580097,3863235⟩,
  ⟨3580057,3863199⟩,
  ⟨3580016,3863162⟩,
  ⟨3579976,3863126⟩,
  ⟨3579936,3863090⟩,
  ⟨3579895,3863053⟩,
  ⟨3579855,3863017⟩,
  ⟨3579814,3862980⟩,
  ⟨3579774,3862944⟩,
  ⟨3579733,3862908⟩,
  ⟨3579693,3862871⟩,
  ⟨3579653,3862835⟩
]

theorem screenB531900Block13408_13440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13408 screenB531900Boundary13440 screenB531900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13408 screenB531900Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13440_13472 : List CellEndpoint := [
  ⟨3579612,3862799⟩,
  ⟨3579572,3862762⟩,
  ⟨3579531,3862726⟩,
  ⟨3579491,3862690⟩,
  ⟨3579450,3862653⟩,
  ⟨3579410,3862617⟩,
  ⟨3579370,3862581⟩,
  ⟨3579329,3862544⟩,
  ⟨3579289,3862508⟩,
  ⟨3579248,3862472⟩,
  ⟨3579208,3862435⟩,
  ⟨3579168,3862399⟩,
  ⟨3579127,3862363⟩,
  ⟨3579087,3862327⟩,
  ⟨3579046,3862290⟩,
  ⟨3579006,3862254⟩,
  ⟨3578966,3862218⟩,
  ⟨3578925,3862181⟩,
  ⟨3578885,3862145⟩,
  ⟨3578845,3862109⟩,
  ⟨3578804,3862072⟩,
  ⟨3578764,3862036⟩,
  ⟨3578723,3862000⟩,
  ⟨3578683,3861964⟩,
  ⟨3578643,3861927⟩,
  ⟨3578602,3861891⟩,
  ⟨3578562,3861855⟩,
  ⟨3578522,3861818⟩,
  ⟨3578481,3861782⟩,
  ⟨3578441,3861746⟩,
  ⟨3578401,3861710⟩,
  ⟨3578360,3861673⟩
]

theorem screenB531900Block13440_13472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13440 screenB531900Boundary13472 screenB531900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13440 screenB531900Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13472_13504 : List CellEndpoint := [
  ⟨3578320,3861637⟩,
  ⟨3578279,3861601⟩,
  ⟨3578239,3861565⟩,
  ⟨3578199,3861528⟩,
  ⟨3578158,3861492⟩,
  ⟨3578118,3861456⟩,
  ⟨3578078,3861420⟩,
  ⟨3578037,3861383⟩,
  ⟨3577997,3861347⟩,
  ⟨3577957,3861311⟩,
  ⟨3577916,3861275⟩,
  ⟨3577876,3861238⟩,
  ⟨3577836,3861202⟩,
  ⟨3577795,3861166⟩,
  ⟨3577755,3861130⟩,
  ⟨3577715,3861093⟩,
  ⟨3577674,3861057⟩,
  ⟨3577634,3861021⟩,
  ⟨3577594,3860985⟩,
  ⟨3577553,3860949⟩,
  ⟨3577513,3860912⟩,
  ⟨3577473,3860876⟩,
  ⟨3577432,3860840⟩,
  ⟨3577392,3860804⟩,
  ⟨3577352,3860767⟩,
  ⟨3577312,3860731⟩,
  ⟨3577271,3860695⟩,
  ⟨3577231,3860659⟩,
  ⟨3577191,3860623⟩,
  ⟨3577150,3860586⟩,
  ⟨3577110,3860550⟩,
  ⟨3577070,3860514⟩
]

theorem screenB531900Block13472_13504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13472 screenB531900Boundary13504 screenB531900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13472 screenB531900Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13504_13536 : List CellEndpoint := [
  ⟨3577030,3860478⟩,
  ⟨3576989,3860442⟩,
  ⟨3576949,3860406⟩,
  ⟨3576909,3860369⟩,
  ⟨3576868,3860333⟩,
  ⟨3576828,3860297⟩,
  ⟨3576788,3860261⟩,
  ⟨3576748,3860225⟩,
  ⟨3576707,3860188⟩,
  ⟨3576667,3860152⟩,
  ⟨3576627,3860116⟩,
  ⟨3576587,3860080⟩,
  ⟨3576546,3860044⟩,
  ⟨3576506,3860008⟩,
  ⟨3576466,3859972⟩,
  ⟨3576426,3859935⟩,
  ⟨3576385,3859899⟩,
  ⟨3576345,3859863⟩,
  ⟨3576305,3859827⟩,
  ⟨3576265,3859791⟩,
  ⟨3576224,3859755⟩,
  ⟨3576184,3859718⟩,
  ⟨3576144,3859682⟩,
  ⟨3576104,3859646⟩,
  ⟨3576064,3859610⟩,
  ⟨3576023,3859574⟩,
  ⟨3575983,3859538⟩,
  ⟨3575943,3859502⟩,
  ⟨3575903,3859466⟩,
  ⟨3575862,3859429⟩,
  ⟨3575822,3859393⟩,
  ⟨3575782,3859357⟩
]

theorem screenB531900Block13504_13536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13504 screenB531900Boundary13536 screenB531900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13504 screenB531900Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13536_13568 : List CellEndpoint := [
  ⟨3575742,3859321⟩,
  ⟨3575702,3859285⟩,
  ⟨3575661,3859249⟩,
  ⟨3575621,3859213⟩,
  ⟨3575581,3859177⟩,
  ⟨3575541,3859141⟩,
  ⟨3575501,3859105⟩,
  ⟨3575460,3859068⟩,
  ⟨3575420,3859032⟩,
  ⟨3575380,3858996⟩,
  ⟨3575340,3858960⟩,
  ⟨3575300,3858924⟩,
  ⟨3575260,3858888⟩,
  ⟨3575219,3858852⟩,
  ⟨3575179,3858816⟩,
  ⟨3575139,3858780⟩,
  ⟨3575099,3858744⟩,
  ⟨3575059,3858708⟩,
  ⟨3575018,3858672⟩,
  ⟨3574978,3858635⟩,
  ⟨3574938,3858599⟩,
  ⟨3574898,3858563⟩,
  ⟨3574858,3858527⟩,
  ⟨3574818,3858491⟩,
  ⟨3574778,3858455⟩,
  ⟨3574737,3858419⟩,
  ⟨3574697,3858383⟩,
  ⟨3574657,3858347⟩,
  ⟨3574617,3858311⟩,
  ⟨3574577,3858275⟩,
  ⟨3574537,3858239⟩,
  ⟨3574497,3858203⟩
]

theorem screenB531900Block13536_13568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13536 screenB531900Boundary13568 screenB531900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13536 screenB531900Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13568_13600 : List CellEndpoint := [
  ⟨3574456,3858167⟩,
  ⟨3574416,3858131⟩,
  ⟨3574376,3858095⟩,
  ⟨3574336,3858059⟩,
  ⟨3574296,3858023⟩,
  ⟨3574256,3857987⟩,
  ⟨3574216,3857951⟩,
  ⟨3574176,3857915⟩,
  ⟨3574136,3857879⟩,
  ⟨3574095,3857843⟩,
  ⟨3574055,3857807⟩,
  ⟨3574015,3857771⟩,
  ⟨3573975,3857735⟩,
  ⟨3573935,3857699⟩,
  ⟨3573895,3857663⟩,
  ⟨3573855,3857627⟩,
  ⟨3573815,3857591⟩,
  ⟨3573775,3857555⟩,
  ⟨3573735,3857519⟩,
  ⟨3573694,3857483⟩,
  ⟨3573654,3857447⟩,
  ⟨3573614,3857411⟩,
  ⟨3573574,3857375⟩,
  ⟨3573534,3857339⟩,
  ⟨3573494,3857303⟩,
  ⟨3573454,3857267⟩,
  ⟨3573414,3857231⟩,
  ⟨3573374,3857195⟩,
  ⟨3573334,3857159⟩,
  ⟨3573294,3857123⟩,
  ⟨3573254,3857087⟩,
  ⟨3573214,3857051⟩
]

theorem screenB531900Block13568_13600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13568 screenB531900Boundary13600 screenB531900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13568 screenB531900Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13600_13632 : List CellEndpoint := [
  ⟨3573174,3857015⟩,
  ⟨3573134,3856979⟩,
  ⟨3573093,3856943⟩,
  ⟨3573053,3856907⟩,
  ⟨3573013,3856871⟩,
  ⟨3572973,3856835⟩,
  ⟨3572933,3856799⟩,
  ⟨3572893,3856763⟩,
  ⟨3572853,3856727⟩,
  ⟨3572813,3856691⟩,
  ⟨3572773,3856655⟩,
  ⟨3572733,3856619⟩,
  ⟨3572693,3856584⟩,
  ⟨3572653,3856548⟩,
  ⟨3572613,3856512⟩,
  ⟨3572573,3856476⟩,
  ⟨3572533,3856440⟩,
  ⟨3572493,3856404⟩,
  ⟨3572453,3856368⟩,
  ⟨3572413,3856332⟩,
  ⟨3572373,3856296⟩,
  ⟨3572333,3856260⟩,
  ⟨3572293,3856224⟩,
  ⟨3572253,3856188⟩,
  ⟨3572213,3856152⟩,
  ⟨3572173,3856117⟩,
  ⟨3572133,3856081⟩,
  ⟨3572093,3856045⟩,
  ⟨3572053,3856009⟩,
  ⟨3572013,3855973⟩,
  ⟨3571973,3855937⟩,
  ⟨3571933,3855901⟩
]

theorem screenB531900Block13600_13632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13600 screenB531900Boundary13632 screenB531900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13600 screenB531900Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13632_13664 : List CellEndpoint := [
  ⟨3571893,3855865⟩,
  ⟨3571853,3855829⟩,
  ⟨3571813,3855794⟩,
  ⟨3571773,3855758⟩,
  ⟨3571733,3855722⟩,
  ⟨3571693,3855686⟩,
  ⟨3571653,3855650⟩,
  ⟨3571613,3855614⟩,
  ⟨3571573,3855578⟩,
  ⟨3571533,3855542⟩,
  ⟨3571493,3855507⟩,
  ⟨3571453,3855471⟩,
  ⟨3571413,3855435⟩,
  ⟨3571373,3855399⟩,
  ⟨3571333,3855363⟩,
  ⟨3571293,3855327⟩,
  ⟨3571254,3855291⟩,
  ⟨3571214,3855256⟩,
  ⟨3571174,3855220⟩,
  ⟨3571134,3855184⟩,
  ⟨3571094,3855148⟩,
  ⟨3571054,3855112⟩,
  ⟨3571014,3855076⟩,
  ⟨3570974,3855041⟩,
  ⟨3570934,3855005⟩,
  ⟨3570894,3854969⟩,
  ⟨3570854,3854933⟩,
  ⟨3570814,3854897⟩,
  ⟨3570774,3854861⟩,
  ⟨3570734,3854826⟩,
  ⟨3570694,3854790⟩,
  ⟨3570655,3854754⟩
]

theorem screenB531900Block13632_13664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13632 screenB531900Boundary13664 screenB531900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13632 screenB531900Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13664_13696 : List CellEndpoint := [
  ⟨3570615,3854718⟩,
  ⟨3570575,3854682⟩,
  ⟨3570535,3854647⟩,
  ⟨3570495,3854611⟩,
  ⟨3570455,3854575⟩,
  ⟨3570415,3854539⟩,
  ⟨3570375,3854503⟩,
  ⟨3570335,3854468⟩,
  ⟨3570295,3854432⟩,
  ⟨3570256,3854396⟩,
  ⟨3570216,3854360⟩,
  ⟨3570176,3854324⟩,
  ⟨3570136,3854289⟩,
  ⟨3570096,3854253⟩,
  ⟨3570056,3854217⟩,
  ⟨3570016,3854181⟩,
  ⟨3569976,3854146⟩,
  ⟨3569937,3854110⟩,
  ⟨3569897,3854074⟩,
  ⟨3569857,3854038⟩,
  ⟨3569817,3854002⟩,
  ⟨3569777,3853967⟩,
  ⟨3569737,3853931⟩,
  ⟨3569697,3853895⟩,
  ⟨3569657,3853859⟩,
  ⟨3569618,3853824⟩,
  ⟨3569578,3853788⟩,
  ⟨3569538,3853752⟩,
  ⟨3569498,3853716⟩,
  ⟨3569458,3853681⟩,
  ⟨3569418,3853645⟩,
  ⟨3569379,3853609⟩
]

theorem screenB531900Block13664_13696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13664 screenB531900Boundary13696 screenB531900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13664 screenB531900Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13696_13728 : List CellEndpoint := [
  ⟨3569339,3853573⟩,
  ⟨3569299,3853538⟩,
  ⟨3569259,3853502⟩,
  ⟨3569219,3853466⟩,
  ⟨3569179,3853430⟩,
  ⟨3569140,3853395⟩,
  ⟨3569100,3853359⟩,
  ⟨3569060,3853323⟩,
  ⟨3569020,3853288⟩,
  ⟨3568980,3853252⟩,
  ⟨3568940,3853216⟩,
  ⟨3568901,3853180⟩,
  ⟨3568861,3853145⟩,
  ⟨3568821,3853109⟩,
  ⟨3568781,3853073⟩,
  ⟨3568741,3853038⟩,
  ⟨3568702,3853002⟩,
  ⟨3568662,3852966⟩,
  ⟨3568622,3852931⟩,
  ⟨3568582,3852895⟩,
  ⟨3568542,3852859⟩,
  ⟨3568503,3852823⟩,
  ⟨3568463,3852788⟩,
  ⟨3568423,3852752⟩,
  ⟨3568383,3852716⟩,
  ⟨3568344,3852681⟩,
  ⟨3568304,3852645⟩,
  ⟨3568264,3852609⟩,
  ⟨3568224,3852574⟩,
  ⟨3568184,3852538⟩,
  ⟨3568145,3852502⟩,
  ⟨3568105,3852467⟩
]

theorem screenB531900Block13696_13728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13696 screenB531900Boundary13728 screenB531900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13696 screenB531900Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13728_13760 : List CellEndpoint := [
  ⟨3568065,3852431⟩,
  ⟨3568025,3852395⟩,
  ⟨3567986,3852360⟩,
  ⟨3567946,3852324⟩,
  ⟨3567906,3852288⟩,
  ⟨3567866,3852253⟩,
  ⟨3567827,3852217⟩,
  ⟨3567787,3852181⟩,
  ⟨3567747,3852146⟩,
  ⟨3567707,3852110⟩,
  ⟨3567668,3852075⟩,
  ⟨3567628,3852039⟩,
  ⟨3567588,3852003⟩,
  ⟨3567548,3851968⟩,
  ⟨3567509,3851932⟩,
  ⟨3567469,3851896⟩,
  ⟨3567429,3851861⟩,
  ⟨3567390,3851825⟩,
  ⟨3567350,3851789⟩,
  ⟨3567310,3851754⟩,
  ⟨3567270,3851718⟩,
  ⟨3567231,3851683⟩,
  ⟨3567191,3851647⟩,
  ⟨3567151,3851611⟩,
  ⟨3567112,3851576⟩,
  ⟨3567072,3851540⟩,
  ⟨3567032,3851505⟩,
  ⟨3566992,3851469⟩,
  ⟨3566953,3851433⟩,
  ⟨3566913,3851398⟩,
  ⟨3566873,3851362⟩,
  ⟨3566834,3851327⟩
]

theorem screenB531900Block13728_13760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13728 screenB531900Boundary13760 screenB531900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13728 screenB531900Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13760_13792 : List CellEndpoint := [
  ⟨3566794,3851291⟩,
  ⟨3566754,3851255⟩,
  ⟨3566715,3851220⟩,
  ⟨3566675,3851184⟩,
  ⟨3566635,3851149⟩,
  ⟨3566596,3851113⟩,
  ⟨3566556,3851077⟩,
  ⟨3566516,3851042⟩,
  ⟨3566477,3851006⟩,
  ⟨3566437,3850971⟩,
  ⟨3566397,3850935⟩,
  ⟨3566358,3850900⟩,
  ⟨3566318,3850864⟩,
  ⟨3566278,3850829⟩,
  ⟨3566239,3850793⟩,
  ⟨3566199,3850757⟩,
  ⟨3566159,3850722⟩,
  ⟨3566120,3850686⟩,
  ⟨3566080,3850651⟩,
  ⟨3566040,3850615⟩,
  ⟨3566001,3850580⟩,
  ⟨3565961,3850544⟩,
  ⟨3565921,3850509⟩,
  ⟨3565882,3850473⟩,
  ⟨3565842,3850438⟩,
  ⟨3565802,3850402⟩,
  ⟨3565763,3850366⟩,
  ⟨3565723,3850331⟩,
  ⟨3565684,3850295⟩,
  ⟨3565644,3850260⟩,
  ⟨3565604,3850224⟩,
  ⟨3565565,3850189⟩
]

theorem screenB531900Block13760_13792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13760 screenB531900Boundary13792 screenB531900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13760 screenB531900Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13792_13824 : List CellEndpoint := [
  ⟨3565525,3850153⟩,
  ⟨3565485,3850118⟩,
  ⟨3565446,3850082⟩,
  ⟨3565406,3850047⟩,
  ⟨3565367,3850011⟩,
  ⟨3565327,3849976⟩,
  ⟨3565287,3849940⟩,
  ⟨3565248,3849905⟩,
  ⟨3565208,3849869⟩,
  ⟨3565168,3849834⟩,
  ⟨3565129,3849798⟩,
  ⟨3565089,3849763⟩,
  ⟨3565050,3849727⟩,
  ⟨3565010,3849692⟩,
  ⟨3564970,3849656⟩,
  ⟨3564931,3849621⟩,
  ⟨3564891,3849585⟩,
  ⟨3564852,3849550⟩,
  ⟨3564812,3849514⟩,
  ⟨3564773,3849479⟩,
  ⟨3564733,3849443⟩,
  ⟨3564693,3849408⟩,
  ⟨3564654,3849372⟩,
  ⟨3564614,3849337⟩,
  ⟨3564575,3849302⟩,
  ⟨3564535,3849266⟩,
  ⟨3564496,3849231⟩,
  ⟨3564456,3849195⟩,
  ⟨3564416,3849160⟩,
  ⟨3564377,3849124⟩,
  ⟨3564337,3849089⟩,
  ⟨3564298,3849053⟩
]

theorem screenB531900Block13792_13824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13792 screenB531900Boundary13824 screenB531900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13792 screenB531900Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13824_13856 : List CellEndpoint := [
  ⟨3564258,3849018⟩,
  ⟨3564219,3848983⟩,
  ⟨3564179,3848947⟩,
  ⟨3564140,3848912⟩,
  ⟨3564100,3848876⟩,
  ⟨3564060,3848841⟩,
  ⟨3564021,3848805⟩,
  ⟨3563981,3848770⟩,
  ⟨3563942,3848734⟩,
  ⟨3563902,3848699⟩,
  ⟨3563863,3848664⟩,
  ⟨3563823,3848628⟩,
  ⟨3563784,3848593⟩,
  ⟨3563744,3848557⟩,
  ⟨3563705,3848522⟩,
  ⟨3563665,3848487⟩,
  ⟨3563626,3848451⟩,
  ⟨3563586,3848416⟩,
  ⟨3563547,3848380⟩,
  ⟨3563507,3848345⟩,
  ⟨3563468,3848310⟩,
  ⟨3563428,3848274⟩,
  ⟨3563389,3848239⟩,
  ⟨3563349,3848203⟩,
  ⟨3563310,3848168⟩,
  ⟨3563270,3848133⟩,
  ⟨3563231,3848097⟩,
  ⟨3563191,3848062⟩,
  ⟨3563152,3848026⟩,
  ⟨3563112,3847991⟩,
  ⟨3563073,3847956⟩,
  ⟨3563033,3847920⟩
]

theorem screenB531900Block13824_13856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13824 screenB531900Boundary13856 screenB531900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13824 screenB531900Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13856_13888 : List CellEndpoint := [
  ⟨3562994,3847885⟩,
  ⟨3562954,3847850⟩,
  ⟨3562915,3847814⟩,
  ⟨3562875,3847779⟩,
  ⟨3562836,3847743⟩,
  ⟨3562796,3847708⟩,
  ⟨3562757,3847673⟩,
  ⟨3562718,3847637⟩,
  ⟨3562678,3847602⟩,
  ⟨3562639,3847567⟩,
  ⟨3562599,3847531⟩,
  ⟨3562560,3847496⟩,
  ⟨3562520,3847461⟩,
  ⟨3562481,3847425⟩,
  ⟨3562441,3847390⟩,
  ⟨3562402,3847355⟩,
  ⟨3562363,3847319⟩,
  ⟨3562323,3847284⟩,
  ⟨3562284,3847249⟩,
  ⟨3562244,3847213⟩,
  ⟨3562205,3847178⟩,
  ⟨3562165,3847143⟩,
  ⟨3562126,3847107⟩,
  ⟨3562087,3847072⟩,
  ⟨3562047,3847037⟩,
  ⟨3562008,3847001⟩,
  ⟨3561968,3846966⟩,
  ⟨3561929,3846931⟩,
  ⟨3561889,3846895⟩,
  ⟨3561850,3846860⟩,
  ⟨3561811,3846825⟩,
  ⟨3561771,3846790⟩
]

theorem screenB531900Block13856_13888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13856 screenB531900Boundary13888 screenB531900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13856 screenB531900Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13888_13920 : List CellEndpoint := [
  ⟨3561732,3846754⟩,
  ⟨3561692,3846719⟩,
  ⟨3561653,3846684⟩,
  ⟨3561614,3846648⟩,
  ⟨3561574,3846613⟩,
  ⟨3561535,3846578⟩,
  ⟨3561495,3846542⟩,
  ⟨3561456,3846507⟩,
  ⟨3561417,3846472⟩,
  ⟨3561377,3846437⟩,
  ⟨3561338,3846401⟩,
  ⟨3561298,3846366⟩,
  ⟨3561259,3846331⟩,
  ⟨3561220,3846296⟩,
  ⟨3561180,3846260⟩,
  ⟨3561141,3846225⟩,
  ⟨3561102,3846190⟩,
  ⟨3561062,3846154⟩,
  ⟨3561023,3846119⟩,
  ⟨3560983,3846084⟩,
  ⟨3560944,3846049⟩,
  ⟨3560905,3846013⟩,
  ⟨3560865,3845978⟩,
  ⟨3560826,3845943⟩,
  ⟨3560787,3845908⟩,
  ⟨3560747,3845872⟩,
  ⟨3560708,3845837⟩,
  ⟨3560669,3845802⟩,
  ⟨3560629,3845767⟩,
  ⟨3560590,3845731⟩,
  ⟨3560551,3845696⟩,
  ⟨3560511,3845661⟩
]

theorem screenB531900Block13888_13920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13888 screenB531900Boundary13920 screenB531900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13888 screenB531900Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13920_13952 : List CellEndpoint := [
  ⟨3560472,3845626⟩,
  ⟨3560433,3845591⟩,
  ⟨3560393,3845555⟩,
  ⟨3560354,3845520⟩,
  ⟨3560315,3845485⟩,
  ⟨3560275,3845450⟩,
  ⟨3560236,3845414⟩,
  ⟨3560197,3845379⟩,
  ⟨3560157,3845344⟩,
  ⟨3560118,3845309⟩,
  ⟨3560079,3845274⟩,
  ⟨3560039,3845238⟩,
  ⟨3560000,3845203⟩,
  ⟨3559961,3845168⟩,
  ⟨3559922,3845133⟩,
  ⟨3559882,3845098⟩,
  ⟨3559843,3845062⟩,
  ⟨3559804,3845027⟩,
  ⟨3559764,3844992⟩,
  ⟨3559725,3844957⟩,
  ⟨3559686,3844922⟩,
  ⟨3559646,3844887⟩,
  ⟨3559607,3844851⟩,
  ⟨3559568,3844816⟩,
  ⟨3559529,3844781⟩,
  ⟨3559489,3844746⟩,
  ⟨3559450,3844711⟩,
  ⟨3559411,3844675⟩,
  ⟨3559371,3844640⟩,
  ⟨3559332,3844605⟩,
  ⟨3559293,3844570⟩,
  ⟨3559254,3844535⟩
]

theorem screenB531900Block13920_13952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13920 screenB531900Boundary13952 screenB531900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13920 screenB531900Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13952_13984 : List CellEndpoint := [
  ⟨3559214,3844500⟩,
  ⟨3559175,3844465⟩,
  ⟨3559136,3844429⟩,
  ⟨3559097,3844394⟩,
  ⟨3559057,3844359⟩,
  ⟨3559018,3844324⟩,
  ⟨3558979,3844289⟩,
  ⟨3558940,3844254⟩,
  ⟨3558900,3844219⟩,
  ⟨3558861,3844183⟩,
  ⟨3558822,3844148⟩,
  ⟨3558783,3844113⟩,
  ⟨3558743,3844078⟩,
  ⟨3558704,3844043⟩,
  ⟨3558665,3844008⟩,
  ⟨3558626,3843973⟩,
  ⟨3558586,3843937⟩,
  ⟨3558547,3843902⟩,
  ⟨3558508,3843867⟩,
  ⟨3558469,3843832⟩,
  ⟨3558429,3843797⟩,
  ⟨3558390,3843762⟩,
  ⟨3558351,3843727⟩,
  ⟨3558312,3843692⟩,
  ⟨3558273,3843657⟩,
  ⟨3558233,3843621⟩,
  ⟨3558194,3843586⟩,
  ⟨3558155,3843551⟩,
  ⟨3558116,3843516⟩,
  ⟨3558077,3843481⟩,
  ⟨3558037,3843446⟩,
  ⟨3557998,3843411⟩
]

theorem screenB531900Block13952_13984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13952 screenB531900Boundary13984 screenB531900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13952 screenB531900Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13984_14016 : List CellEndpoint := [
  ⟨3557959,3843376⟩,
  ⟨3557920,3843341⟩,
  ⟨3557881,3843306⟩,
  ⟨3557841,3843271⟩,
  ⟨3557802,3843236⟩,
  ⟨3557763,3843200⟩,
  ⟨3557724,3843165⟩,
  ⟨3557685,3843130⟩,
  ⟨3557645,3843095⟩,
  ⟨3557606,3843060⟩,
  ⟨3557567,3843025⟩,
  ⟨3557528,3842990⟩,
  ⟨3557489,3842955⟩,
  ⟨3557450,3842920⟩,
  ⟨3557410,3842885⟩,
  ⟨3557371,3842850⟩,
  ⟨3557332,3842815⟩,
  ⟨3557293,3842780⟩,
  ⟨3557254,3842745⟩,
  ⟨3557215,3842710⟩,
  ⟨3557176,3842675⟩,
  ⟨3557136,3842640⟩,
  ⟨3557097,3842605⟩,
  ⟨3557058,3842570⟩,
  ⟨3557019,3842534⟩,
  ⟨3556980,3842499⟩,
  ⟨3556941,3842464⟩,
  ⟨3556902,3842429⟩,
  ⟨3556862,3842394⟩,
  ⟨3556823,3842359⟩,
  ⟨3556784,3842324⟩,
  ⟨3556745,3842289⟩
]

theorem screenB531900Block13984_14016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13984 screenB531900Boundary14016 screenB531900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13984 screenB531900Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14016_14048 : List CellEndpoint := [
  ⟨3556706,3842254⟩,
  ⟨3556667,3842219⟩,
  ⟨3556628,3842184⟩,
  ⟨3556589,3842149⟩,
  ⟨3556549,3842114⟩,
  ⟨3556510,3842079⟩,
  ⟨3556471,3842044⟩,
  ⟨3556432,3842009⟩,
  ⟨3556393,3841974⟩,
  ⟨3556354,3841939⟩,
  ⟨3556315,3841904⟩,
  ⟨3556276,3841869⟩,
  ⟨3556237,3841834⟩,
  ⟨3556197,3841799⟩,
  ⟨3556158,3841764⟩,
  ⟨3556119,3841729⟩,
  ⟨3556080,3841694⟩,
  ⟨3556041,3841659⟩,
  ⟨3556002,3841624⟩,
  ⟨3555963,3841589⟩,
  ⟨3555924,3841554⟩,
  ⟨3555885,3841520⟩,
  ⟨3555846,3841485⟩,
  ⟨3555807,3841450⟩,
  ⟨3555767,3841415⟩,
  ⟨3555728,3841380⟩,
  ⟨3555689,3841345⟩,
  ⟨3555650,3841310⟩,
  ⟨3555611,3841275⟩,
  ⟨3555572,3841240⟩,
  ⟨3555533,3841205⟩,
  ⟨3555494,3841170⟩
]

theorem screenB531900Block14016_14048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14016 screenB531900Boundary14048 screenB531900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14016 screenB531900Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14048_14080 : List CellEndpoint := [
  ⟨3555455,3841135⟩,
  ⟨3555416,3841100⟩,
  ⟨3555377,3841065⟩,
  ⟨3555338,3841030⟩,
  ⟨3555299,3840995⟩,
  ⟨3555260,3840960⟩,
  ⟨3555221,3840925⟩,
  ⟨3555182,3840890⟩,
  ⟨3555143,3840856⟩,
  ⟨3555104,3840821⟩,
  ⟨3555065,3840786⟩,
  ⟨3555025,3840751⟩,
  ⟨3554986,3840716⟩,
  ⟨3554947,3840681⟩,
  ⟨3554908,3840646⟩,
  ⟨3554869,3840611⟩,
  ⟨3554830,3840576⟩,
  ⟨3554791,3840541⟩,
  ⟨3554752,3840506⟩,
  ⟨3554713,3840472⟩,
  ⟨3554674,3840437⟩,
  ⟨3554635,3840402⟩,
  ⟨3554596,3840367⟩,
  ⟨3554557,3840332⟩,
  ⟨3554518,3840297⟩,
  ⟨3554479,3840262⟩,
  ⟨3554440,3840227⟩,
  ⟨3554401,3840192⟩,
  ⟨3554362,3840157⟩,
  ⟨3554323,3840123⟩,
  ⟨3554284,3840088⟩,
  ⟨3554245,3840053⟩
]

theorem screenB531900Block14048_14080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14048 screenB531900Boundary14080 screenB531900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14048 screenB531900Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14080_14112 : List CellEndpoint := [
  ⟨3554206,3840018⟩,
  ⟨3554167,3839983⟩,
  ⟨3554128,3839948⟩,
  ⟨3554089,3839913⟩,
  ⟨3554050,3839879⟩,
  ⟨3554011,3839844⟩,
  ⟨3553972,3839809⟩,
  ⟨3553934,3839774⟩,
  ⟨3553895,3839739⟩,
  ⟨3553856,3839704⟩,
  ⟨3553817,3839669⟩,
  ⟨3553778,3839635⟩,
  ⟨3553739,3839600⟩,
  ⟨3553700,3839565⟩,
  ⟨3553661,3839530⟩,
  ⟨3553622,3839495⟩,
  ⟨3553583,3839460⟩,
  ⟨3553544,3839425⟩,
  ⟨3553505,3839391⟩,
  ⟨3553466,3839356⟩,
  ⟨3553427,3839321⟩,
  ⟨3553388,3839286⟩,
  ⟨3553349,3839251⟩,
  ⟨3553310,3839216⟩,
  ⟨3553271,3839182⟩,
  ⟨3553232,3839147⟩,
  ⟨3553194,3839112⟩,
  ⟨3553155,3839077⟩,
  ⟨3553116,3839042⟩,
  ⟨3553077,3839008⟩,
  ⟨3553038,3838973⟩,
  ⟨3552999,3838938⟩
]

theorem screenB531900Block14080_14112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14080 screenB531900Boundary14112 screenB531900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14080 screenB531900Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14112_14144 : List CellEndpoint := [
  ⟨3552960,3838903⟩,
  ⟨3552921,3838868⟩,
  ⟨3552882,3838834⟩,
  ⟨3552843,3838799⟩,
  ⟨3552804,3838764⟩,
  ⟨3552765,3838729⟩,
  ⟨3552727,3838694⟩,
  ⟨3552688,3838660⟩,
  ⟨3552649,3838625⟩,
  ⟨3552610,3838590⟩,
  ⟨3552571,3838555⟩,
  ⟨3552532,3838521⟩,
  ⟨3552493,3838486⟩,
  ⟨3552454,3838451⟩,
  ⟨3552415,3838416⟩,
  ⟨3552376,3838381⟩,
  ⟨3552338,3838347⟩,
  ⟨3552299,3838312⟩,
  ⟨3552260,3838277⟩,
  ⟨3552221,3838242⟩,
  ⟨3552182,3838208⟩,
  ⟨3552143,3838173⟩,
  ⟨3552104,3838138⟩,
  ⟨3552065,3838103⟩,
  ⟨3552027,3838069⟩,
  ⟨3551988,3838034⟩,
  ⟨3551949,3837999⟩,
  ⟨3551910,3837964⟩,
  ⟨3551871,3837930⟩,
  ⟨3551832,3837895⟩,
  ⟨3551793,3837860⟩,
  ⟨3551755,3837825⟩
]

theorem screenB531900Block14112_14144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14112 screenB531900Boundary14144 screenB531900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14112 screenB531900Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14144_14176 : List CellEndpoint := [
  ⟨3551716,3837791⟩,
  ⟨3551677,3837756⟩,
  ⟨3551638,3837721⟩,
  ⟨3551599,3837686⟩,
  ⟨3551560,3837652⟩,
  ⟨3551522,3837617⟩,
  ⟨3551483,3837582⟩,
  ⟨3551444,3837548⟩,
  ⟨3551405,3837513⟩,
  ⟨3551366,3837478⟩,
  ⟨3551327,3837443⟩,
  ⟨3551289,3837409⟩,
  ⟨3551250,3837374⟩,
  ⟨3551211,3837339⟩,
  ⟨3551172,3837305⟩,
  ⟨3551133,3837270⟩,
  ⟨3551094,3837235⟩,
  ⟨3551056,3837201⟩,
  ⟨3551017,3837166⟩,
  ⟨3550978,3837131⟩,
  ⟨3550939,3837096⟩,
  ⟨3550900,3837062⟩,
  ⟨3550862,3837027⟩,
  ⟨3550823,3836992⟩,
  ⟨3550784,3836958⟩,
  ⟨3550745,3836923⟩,
  ⟨3550706,3836888⟩,
  ⟨3550668,3836854⟩,
  ⟨3550629,3836819⟩,
  ⟨3550590,3836784⟩,
  ⟨3550551,3836750⟩,
  ⟨3550512,3836715⟩
]

theorem screenB531900Block14144_14176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14144 screenB531900Boundary14176 screenB531900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14144 screenB531900Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14176_14208 : List CellEndpoint := [
  ⟨3550474,3836680⟩,
  ⟨3550435,3836646⟩,
  ⟨3550396,3836611⟩,
  ⟨3550357,3836576⟩,
  ⟨3550318,3836542⟩,
  ⟨3550280,3836507⟩,
  ⟨3550241,3836472⟩,
  ⟨3550202,3836438⟩,
  ⟨3550163,3836403⟩,
  ⟨3550125,3836368⟩,
  ⟨3550086,3836334⟩,
  ⟨3550047,3836299⟩,
  ⟨3550008,3836265⟩,
  ⟨3549970,3836230⟩,
  ⟨3549931,3836195⟩,
  ⟨3549892,3836161⟩,
  ⟨3549853,3836126⟩,
  ⟨3549815,3836091⟩,
  ⟨3549776,3836057⟩,
  ⟨3549737,3836022⟩,
  ⟨3549698,3835987⟩,
  ⟨3549660,3835953⟩,
  ⟨3549621,3835918⟩,
  ⟨3549582,3835884⟩,
  ⟨3549543,3835849⟩,
  ⟨3549505,3835814⟩,
  ⟨3549466,3835780⟩,
  ⟨3549427,3835745⟩,
  ⟨3549389,3835711⟩,
  ⟨3549350,3835676⟩,
  ⟨3549311,3835641⟩,
  ⟨3549272,3835607⟩
]

theorem screenB531900Block14176_14208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14176 screenB531900Boundary14208 screenB531900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14176 screenB531900Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14208_14240 : List CellEndpoint := [
  ⟨3549234,3835572⟩,
  ⟨3549195,3835538⟩,
  ⟨3549156,3835503⟩,
  ⟨3549118,3835468⟩,
  ⟨3549079,3835434⟩,
  ⟨3549040,3835399⟩,
  ⟨3549001,3835365⟩,
  ⟨3548963,3835330⟩,
  ⟨3548924,3835296⟩,
  ⟨3548885,3835261⟩,
  ⟨3548847,3835226⟩,
  ⟨3548808,3835192⟩,
  ⟨3548769,3835157⟩,
  ⟨3548731,3835123⟩,
  ⟨3548692,3835088⟩,
  ⟨3548653,3835054⟩,
  ⟨3548615,3835019⟩,
  ⟨3548576,3834984⟩,
  ⟨3548537,3834950⟩,
  ⟨3548499,3834915⟩,
  ⟨3548460,3834881⟩,
  ⟨3548421,3834846⟩,
  ⟨3548383,3834812⟩,
  ⟨3548344,3834777⟩,
  ⟨3548305,3834743⟩,
  ⟨3548267,3834708⟩,
  ⟨3548228,3834673⟩,
  ⟨3548189,3834639⟩,
  ⟨3548151,3834604⟩,
  ⟨3548112,3834570⟩,
  ⟨3548073,3834535⟩,
  ⟨3548035,3834501⟩
]

theorem screenB531900Block14208_14240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14208 screenB531900Boundary14240 screenB531900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14208 screenB531900Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14240_14272 : List CellEndpoint := [
  ⟨3547996,3834466⟩,
  ⟨3547957,3834432⟩,
  ⟨3547919,3834397⟩,
  ⟨3547880,3834363⟩,
  ⟨3547842,3834328⟩,
  ⟨3547803,3834294⟩,
  ⟨3547764,3834259⟩,
  ⟨3547726,3834225⟩,
  ⟨3547687,3834190⟩,
  ⟨3547648,3834156⟩,
  ⟨3547610,3834121⟩,
  ⟨3547571,3834087⟩,
  ⟨3547533,3834052⟩,
  ⟨3547494,3834018⟩,
  ⟨3547455,3833983⟩,
  ⟨3547417,3833949⟩,
  ⟨3547378,3833914⟩,
  ⟨3547339,3833880⟩,
  ⟨3547301,3833845⟩,
  ⟨3547262,3833811⟩,
  ⟨3547224,3833776⟩,
  ⟨3547185,3833742⟩,
  ⟨3547146,3833707⟩,
  ⟨3547108,3833673⟩,
  ⟨3547069,3833638⟩,
  ⟨3547031,3833604⟩,
  ⟨3546992,3833569⟩,
  ⟨3546953,3833535⟩,
  ⟨3546915,3833500⟩,
  ⟨3546876,3833466⟩,
  ⟨3546838,3833432⟩,
  ⟨3546799,3833397⟩
]

theorem screenB531900Block14240_14272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14240 screenB531900Boundary14272 screenB531900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14240 screenB531900Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14272_14304 : List CellEndpoint := [
  ⟨3546761,3833363⟩,
  ⟨3546722,3833328⟩,
  ⟨3546683,3833294⟩,
  ⟨3546645,3833259⟩,
  ⟨3546606,3833225⟩,
  ⟨3546568,3833190⟩,
  ⟨3546529,3833156⟩,
  ⟨3546491,3833121⟩,
  ⟨3546452,3833087⟩,
  ⟨3546413,3833053⟩,
  ⟨3546375,3833018⟩,
  ⟨3546336,3832984⟩,
  ⟨3546298,3832949⟩,
  ⟨3546259,3832915⟩,
  ⟨3546221,3832880⟩,
  ⟨3546182,3832846⟩,
  ⟨3546144,3832812⟩,
  ⟨3546105,3832777⟩,
  ⟨3546066,3832743⟩,
  ⟨3546028,3832708⟩,
  ⟨3545989,3832674⟩,
  ⟨3545951,3832639⟩,
  ⟨3545912,3832605⟩,
  ⟨3545874,3832571⟩,
  ⟨3545835,3832536⟩,
  ⟨3545797,3832502⟩,
  ⟨3545758,3832467⟩,
  ⟨3545720,3832433⟩,
  ⟨3545681,3832399⟩,
  ⟨3545643,3832364⟩,
  ⟨3545604,3832330⟩,
  ⟨3545566,3832295⟩
]

theorem screenB531900Block14272_14304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14272 screenB531900Boundary14304 screenB531900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14272 screenB531900Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14304_14336 : List CellEndpoint := [
  ⟨3545527,3832261⟩,
  ⟨3545489,3832227⟩,
  ⟨3545450,3832192⟩,
  ⟨3545412,3832158⟩,
  ⟨3545373,3832124⟩,
  ⟨3545335,3832089⟩,
  ⟨3545296,3832055⟩,
  ⟨3545258,3832020⟩,
  ⟨3545219,3831986⟩,
  ⟨3545181,3831952⟩,
  ⟨3545142,3831917⟩,
  ⟨3545104,3831883⟩,
  ⟨3545065,3831849⟩,
  ⟨3545027,3831814⟩,
  ⟨3544988,3831780⟩,
  ⟨3544950,3831746⟩,
  ⟨3544911,3831711⟩,
  ⟨3544873,3831677⟩,
  ⟨3544834,3831642⟩,
  ⟨3544796,3831608⟩,
  ⟨3544757,3831574⟩,
  ⟨3544719,3831539⟩,
  ⟨3544680,3831505⟩,
  ⟨3544642,3831471⟩,
  ⟨3544603,3831436⟩,
  ⟨3544565,3831402⟩,
  ⟨3544526,3831368⟩,
  ⟨3544488,3831333⟩,
  ⟨3544450,3831299⟩,
  ⟨3544411,3831265⟩,
  ⟨3544373,3831230⟩,
  ⟨3544334,3831196⟩
]

theorem screenB531900Block14304_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14304 screenB531900Boundary14336 screenB531900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14304 screenB531900Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13312_13376 : List CellEndpoint := screenB531900Rows13312_13344++screenB531900Rows13344_13376
theorem screenB531900Block13312_13376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary13376 screenB531900Rows13312_13376 :=
  screenB531900Block13312_13344.append screenB531900Block13344_13376

def screenB531900Rows13376_13440 : List CellEndpoint := screenB531900Rows13376_13408++screenB531900Rows13408_13440
theorem screenB531900Block13376_13440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13376 screenB531900Boundary13440 screenB531900Rows13376_13440 :=
  screenB531900Block13376_13408.append screenB531900Block13408_13440

def screenB531900Rows13312_13440 : List CellEndpoint := screenB531900Rows13312_13376++screenB531900Rows13376_13440
theorem screenB531900Block13312_13440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary13440 screenB531900Rows13312_13440 :=
  screenB531900Block13312_13376.append screenB531900Block13376_13440

def screenB531900Rows13440_13504 : List CellEndpoint := screenB531900Rows13440_13472++screenB531900Rows13472_13504
theorem screenB531900Block13440_13504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13440 screenB531900Boundary13504 screenB531900Rows13440_13504 :=
  screenB531900Block13440_13472.append screenB531900Block13472_13504

def screenB531900Rows13504_13568 : List CellEndpoint := screenB531900Rows13504_13536++screenB531900Rows13536_13568
theorem screenB531900Block13504_13568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13504 screenB531900Boundary13568 screenB531900Rows13504_13568 :=
  screenB531900Block13504_13536.append screenB531900Block13536_13568

def screenB531900Rows13440_13568 : List CellEndpoint := screenB531900Rows13440_13504++screenB531900Rows13504_13568
theorem screenB531900Block13440_13568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13440 screenB531900Boundary13568 screenB531900Rows13440_13568 :=
  screenB531900Block13440_13504.append screenB531900Block13504_13568

def screenB531900Rows13312_13568 : List CellEndpoint := screenB531900Rows13312_13440++screenB531900Rows13440_13568
theorem screenB531900Block13312_13568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary13568 screenB531900Rows13312_13568 :=
  screenB531900Block13312_13440.append screenB531900Block13440_13568

def screenB531900Rows13568_13632 : List CellEndpoint := screenB531900Rows13568_13600++screenB531900Rows13600_13632
theorem screenB531900Block13568_13632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13568 screenB531900Boundary13632 screenB531900Rows13568_13632 :=
  screenB531900Block13568_13600.append screenB531900Block13600_13632

def screenB531900Rows13632_13696 : List CellEndpoint := screenB531900Rows13632_13664++screenB531900Rows13664_13696
theorem screenB531900Block13632_13696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13632 screenB531900Boundary13696 screenB531900Rows13632_13696 :=
  screenB531900Block13632_13664.append screenB531900Block13664_13696

def screenB531900Rows13568_13696 : List CellEndpoint := screenB531900Rows13568_13632++screenB531900Rows13632_13696
theorem screenB531900Block13568_13696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13568 screenB531900Boundary13696 screenB531900Rows13568_13696 :=
  screenB531900Block13568_13632.append screenB531900Block13632_13696

def screenB531900Rows13696_13760 : List CellEndpoint := screenB531900Rows13696_13728++screenB531900Rows13728_13760
theorem screenB531900Block13696_13760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13696 screenB531900Boundary13760 screenB531900Rows13696_13760 :=
  screenB531900Block13696_13728.append screenB531900Block13728_13760

def screenB531900Rows13760_13824 : List CellEndpoint := screenB531900Rows13760_13792++screenB531900Rows13792_13824
theorem screenB531900Block13760_13824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13760 screenB531900Boundary13824 screenB531900Rows13760_13824 :=
  screenB531900Block13760_13792.append screenB531900Block13792_13824

def screenB531900Rows13696_13824 : List CellEndpoint := screenB531900Rows13696_13760++screenB531900Rows13760_13824
theorem screenB531900Block13696_13824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13696 screenB531900Boundary13824 screenB531900Rows13696_13824 :=
  screenB531900Block13696_13760.append screenB531900Block13760_13824

def screenB531900Rows13568_13824 : List CellEndpoint := screenB531900Rows13568_13696++screenB531900Rows13696_13824
theorem screenB531900Block13568_13824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13568 screenB531900Boundary13824 screenB531900Rows13568_13824 :=
  screenB531900Block13568_13696.append screenB531900Block13696_13824

def screenB531900Rows13312_13824 : List CellEndpoint := screenB531900Rows13312_13568++screenB531900Rows13568_13824
theorem screenB531900Block13312_13824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary13824 screenB531900Rows13312_13824 :=
  screenB531900Block13312_13568.append screenB531900Block13568_13824

def screenB531900Rows13824_13888 : List CellEndpoint := screenB531900Rows13824_13856++screenB531900Rows13856_13888
theorem screenB531900Block13824_13888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13824 screenB531900Boundary13888 screenB531900Rows13824_13888 :=
  screenB531900Block13824_13856.append screenB531900Block13856_13888

def screenB531900Rows13888_13952 : List CellEndpoint := screenB531900Rows13888_13920++screenB531900Rows13920_13952
theorem screenB531900Block13888_13952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13888 screenB531900Boundary13952 screenB531900Rows13888_13952 :=
  screenB531900Block13888_13920.append screenB531900Block13920_13952

def screenB531900Rows13824_13952 : List CellEndpoint := screenB531900Rows13824_13888++screenB531900Rows13888_13952
theorem screenB531900Block13824_13952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13824 screenB531900Boundary13952 screenB531900Rows13824_13952 :=
  screenB531900Block13824_13888.append screenB531900Block13888_13952

def screenB531900Rows13952_14016 : List CellEndpoint := screenB531900Rows13952_13984++screenB531900Rows13984_14016
theorem screenB531900Block13952_14016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13952 screenB531900Boundary14016 screenB531900Rows13952_14016 :=
  screenB531900Block13952_13984.append screenB531900Block13984_14016

def screenB531900Rows14016_14080 : List CellEndpoint := screenB531900Rows14016_14048++screenB531900Rows14048_14080
theorem screenB531900Block14016_14080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14016 screenB531900Boundary14080 screenB531900Rows14016_14080 :=
  screenB531900Block14016_14048.append screenB531900Block14048_14080

def screenB531900Rows13952_14080 : List CellEndpoint := screenB531900Rows13952_14016++screenB531900Rows14016_14080
theorem screenB531900Block13952_14080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13952 screenB531900Boundary14080 screenB531900Rows13952_14080 :=
  screenB531900Block13952_14016.append screenB531900Block14016_14080

def screenB531900Rows13824_14080 : List CellEndpoint := screenB531900Rows13824_13952++screenB531900Rows13952_14080
theorem screenB531900Block13824_14080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13824 screenB531900Boundary14080 screenB531900Rows13824_14080 :=
  screenB531900Block13824_13952.append screenB531900Block13952_14080

def screenB531900Rows14080_14144 : List CellEndpoint := screenB531900Rows14080_14112++screenB531900Rows14112_14144
theorem screenB531900Block14080_14144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14080 screenB531900Boundary14144 screenB531900Rows14080_14144 :=
  screenB531900Block14080_14112.append screenB531900Block14112_14144

def screenB531900Rows14144_14208 : List CellEndpoint := screenB531900Rows14144_14176++screenB531900Rows14176_14208
theorem screenB531900Block14144_14208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14144 screenB531900Boundary14208 screenB531900Rows14144_14208 :=
  screenB531900Block14144_14176.append screenB531900Block14176_14208

def screenB531900Rows14080_14208 : List CellEndpoint := screenB531900Rows14080_14144++screenB531900Rows14144_14208
theorem screenB531900Block14080_14208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14080 screenB531900Boundary14208 screenB531900Rows14080_14208 :=
  screenB531900Block14080_14144.append screenB531900Block14144_14208

def screenB531900Rows14208_14272 : List CellEndpoint := screenB531900Rows14208_14240++screenB531900Rows14240_14272
theorem screenB531900Block14208_14272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14208 screenB531900Boundary14272 screenB531900Rows14208_14272 :=
  screenB531900Block14208_14240.append screenB531900Block14240_14272

def screenB531900Rows14272_14336 : List CellEndpoint := screenB531900Rows14272_14304++screenB531900Rows14304_14336
theorem screenB531900Block14272_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14272 screenB531900Boundary14336 screenB531900Rows14272_14336 :=
  screenB531900Block14272_14304.append screenB531900Block14304_14336

def screenB531900Rows14208_14336 : List CellEndpoint := screenB531900Rows14208_14272++screenB531900Rows14272_14336
theorem screenB531900Block14208_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14208 screenB531900Boundary14336 screenB531900Rows14208_14336 :=
  screenB531900Block14208_14272.append screenB531900Block14272_14336

def screenB531900Rows14080_14336 : List CellEndpoint := screenB531900Rows14080_14208++screenB531900Rows14208_14336
theorem screenB531900Block14080_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14080 screenB531900Boundary14336 screenB531900Rows14080_14336 :=
  screenB531900Block14080_14208.append screenB531900Block14208_14336

def screenB531900Rows13824_14336 : List CellEndpoint := screenB531900Rows13824_14080++screenB531900Rows14080_14336
theorem screenB531900Block13824_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13824 screenB531900Boundary14336 screenB531900Rows13824_14336 :=
  screenB531900Block13824_14080.append screenB531900Block14080_14336

def screenB531900Rows13312_14336 : List CellEndpoint := screenB531900Rows13312_13824++screenB531900Rows13824_14336
theorem screenB531900Block13312_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13312 screenB531900Boundary14336 screenB531900Rows13312_14336 :=
  screenB531900Block13312_13824.append screenB531900Block13824_14336

end V8.RealModel.ScreenGrid
