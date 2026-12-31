import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows07168_07200 : List CellEndpoint := [
  ⟨3459075,3745369⟩,
  ⟨3458999,3745299⟩,
  ⟨3458923,3745229⟩,
  ⟨3458848,3745159⟩,
  ⟨3458772,3745089⟩,
  ⟨3458696,3745019⟩,
  ⟨3458621,3744949⟩,
  ⟨3458545,3744879⟩,
  ⟨3458469,3744809⟩,
  ⟨3458394,3744739⟩,
  ⟨3458318,3744669⟩,
  ⟨3458242,3744599⟩,
  ⟨3458167,3744529⟩,
  ⟨3458091,3744459⟩,
  ⟨3458016,3744389⟩,
  ⟨3457940,3744319⟩,
  ⟨3457865,3744249⟩,
  ⟨3457789,3744179⟩,
  ⟨3457713,3744109⟩,
  ⟨3457638,3744039⟩,
  ⟨3457562,3743970⟩,
  ⟨3457487,3743900⟩,
  ⟨3457411,3743830⟩,
  ⟨3457336,3743760⟩,
  ⟨3457260,3743690⟩,
  ⟨3457185,3743620⟩,
  ⟨3457109,3743550⟩,
  ⟨3457034,3743481⟩,
  ⟨3456958,3743411⟩,
  ⟨3456883,3743341⟩,
  ⟨3456808,3743271⟩,
  ⟨3456732,3743201⟩
]

theorem screenA104000Block07168_07200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary07200 screenA104000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7168 screenA104000Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07200_07232 : List CellEndpoint := [
  ⟨3456657,3743132⟩,
  ⟨3456581,3743062⟩,
  ⟨3456506,3742992⟩,
  ⟨3456430,3742922⟩,
  ⟨3456355,3742853⟩,
  ⟨3456280,3742783⟩,
  ⟨3456204,3742713⟩,
  ⟨3456129,3742644⟩,
  ⟨3456054,3742574⟩,
  ⟨3455978,3742504⟩,
  ⟨3455903,3742434⟩,
  ⟨3455828,3742365⟩,
  ⟨3455752,3742295⟩,
  ⟨3455677,3742225⟩,
  ⟨3455602,3742156⟩,
  ⟨3455526,3742086⟩,
  ⟨3455451,3742016⟩,
  ⟨3455376,3741947⟩,
  ⟨3455301,3741877⟩,
  ⟨3455225,3741808⟩,
  ⟨3455150,3741738⟩,
  ⟨3455075,3741668⟩,
  ⟨3455000,3741599⟩,
  ⟨3454924,3741529⟩,
  ⟨3454849,3741460⟩,
  ⟨3454774,3741390⟩,
  ⟨3454699,3741321⟩,
  ⟨3454624,3741251⟩,
  ⟨3454548,3741181⟩,
  ⟨3454473,3741112⟩,
  ⟨3454398,3741042⟩,
  ⟨3454323,3740973⟩
]

theorem screenA104000Block07200_07232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07200 screenA104000Boundary07232 screenA104000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7200 screenA104000Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07232_07264 : List CellEndpoint := [
  ⟨3454248,3740903⟩,
  ⟨3454173,3740834⟩,
  ⟨3454097,3740764⟩,
  ⟨3454022,3740695⟩,
  ⟨3453947,3740625⟩,
  ⟨3453872,3740556⟩,
  ⟨3453797,3740487⟩,
  ⟨3453722,3740417⟩,
  ⟨3453647,3740348⟩,
  ⟨3453572,3740278⟩,
  ⟨3453497,3740209⟩,
  ⟨3453422,3740139⟩,
  ⟨3453347,3740070⟩,
  ⟨3453272,3740001⟩,
  ⟨3453197,3739931⟩,
  ⟨3453122,3739862⟩,
  ⟨3453047,3739793⟩,
  ⟨3452972,3739723⟩,
  ⟨3452897,3739654⟩,
  ⟨3452822,3739584⟩,
  ⟨3452747,3739515⟩,
  ⟨3452672,3739446⟩,
  ⟨3452597,3739377⟩,
  ⟨3452522,3739307⟩,
  ⟨3452447,3739238⟩,
  ⟨3452372,3739169⟩,
  ⟨3452297,3739099⟩,
  ⟨3452222,3739030⟩,
  ⟨3452147,3738961⟩,
  ⟨3452072,3738892⟩,
  ⟨3451997,3738822⟩,
  ⟨3451923,3738753⟩
]

theorem screenA104000Block07232_07264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07232 screenA104000Boundary07264 screenA104000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7232 screenA104000Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07264_07296 : List CellEndpoint := [
  ⟨3451848,3738684⟩,
  ⟨3451773,3738615⟩,
  ⟨3451698,3738545⟩,
  ⟨3451623,3738476⟩,
  ⟨3451548,3738407⟩,
  ⟨3451474,3738338⟩,
  ⟨3451399,3738269⟩,
  ⟨3451324,3738199⟩,
  ⟨3451249,3738130⟩,
  ⟨3451174,3738061⟩,
  ⟨3451099,3737992⟩,
  ⟨3451025,3737923⟩,
  ⟨3450950,3737854⟩,
  ⟨3450875,3737785⟩,
  ⟨3450800,3737715⟩,
  ⟨3450726,3737646⟩,
  ⟨3450651,3737577⟩,
  ⟨3450576,3737508⟩,
  ⟨3450501,3737439⟩,
  ⟨3450427,3737370⟩,
  ⟨3450352,3737301⟩,
  ⟨3450277,3737232⟩,
  ⟨3450203,3737163⟩,
  ⟨3450128,3737094⟩,
  ⟨3450053,3737025⟩,
  ⟨3449979,3736956⟩,
  ⟨3449904,3736887⟩,
  ⟨3449829,3736818⟩,
  ⟨3449755,3736749⟩,
  ⟨3449680,3736680⟩,
  ⟨3449605,3736611⟩,
  ⟨3449531,3736542⟩
]

theorem screenA104000Block07264_07296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07264 screenA104000Boundary07296 screenA104000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7264 screenA104000Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07296_07328 : List CellEndpoint := [
  ⟨3449456,3736473⟩,
  ⟨3449382,3736404⟩,
  ⟨3449307,3736335⟩,
  ⟨3449232,3736266⟩,
  ⟨3449158,3736197⟩,
  ⟨3449083,3736128⟩,
  ⟨3449009,3736059⟩,
  ⟨3448934,3735990⟩,
  ⟨3448860,3735921⟩,
  ⟨3448785,3735852⟩,
  ⟨3448711,3735784⟩,
  ⟨3448636,3735715⟩,
  ⟨3448562,3735646⟩,
  ⟨3448487,3735577⟩,
  ⟨3448413,3735508⟩,
  ⟨3448338,3735439⟩,
  ⟨3448264,3735370⟩,
  ⟨3448189,3735302⟩,
  ⟨3448115,3735233⟩,
  ⟨3448040,3735164⟩,
  ⟨3447966,3735095⟩,
  ⟨3447892,3735026⟩,
  ⟨3447817,3734958⟩,
  ⟨3447743,3734889⟩,
  ⟨3447668,3734820⟩,
  ⟨3447594,3734751⟩,
  ⟨3447520,3734683⟩,
  ⟨3447445,3734614⟩,
  ⟨3447371,3734545⟩,
  ⟨3447296,3734476⟩,
  ⟨3447222,3734408⟩,
  ⟨3447148,3734339⟩
]

theorem screenA104000Block07296_07328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07296 screenA104000Boundary07328 screenA104000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7296 screenA104000Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07328_07360 : List CellEndpoint := [
  ⟨3447073,3734270⟩,
  ⟨3446999,3734202⟩,
  ⟨3446925,3734133⟩,
  ⟨3446851,3734064⟩,
  ⟨3446776,3733996⟩,
  ⟨3446702,3733927⟩,
  ⟨3446628,3733858⟩,
  ⟨3446553,3733790⟩,
  ⟨3446479,3733721⟩,
  ⟨3446405,3733652⟩,
  ⟨3446331,3733584⟩,
  ⟨3446256,3733515⟩,
  ⟨3446182,3733446⟩,
  ⟨3446108,3733378⟩,
  ⟨3446034,3733309⟩,
  ⟨3445960,3733241⟩,
  ⟨3445885,3733172⟩,
  ⟨3445811,3733104⟩,
  ⟨3445737,3733035⟩,
  ⟨3445663,3732967⟩,
  ⟨3445589,3732898⟩,
  ⟨3445515,3732829⟩,
  ⟨3445440,3732761⟩,
  ⟨3445366,3732692⟩,
  ⟨3445292,3732624⟩,
  ⟨3445218,3732555⟩,
  ⟨3445144,3732487⟩,
  ⟨3445070,3732418⟩,
  ⟨3444996,3732350⟩,
  ⟨3444922,3732282⟩,
  ⟨3444848,3732213⟩,
  ⟨3444773,3732145⟩
]

theorem screenA104000Block07328_07360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07328 screenA104000Boundary07360 screenA104000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7328 screenA104000Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07360_07392 : List CellEndpoint := [
  ⟨3444699,3732076⟩,
  ⟨3444625,3732008⟩,
  ⟨3444551,3731939⟩,
  ⟨3444477,3731871⟩,
  ⟨3444403,3731803⟩,
  ⟨3444329,3731734⟩,
  ⟨3444255,3731666⟩,
  ⟨3444181,3731597⟩,
  ⟨3444107,3731529⟩,
  ⟨3444033,3731461⟩,
  ⟨3443959,3731392⟩,
  ⟨3443885,3731324⟩,
  ⟨3443811,3731256⟩,
  ⟨3443737,3731187⟩,
  ⟨3443663,3731119⟩,
  ⟨3443589,3731051⟩,
  ⟨3443515,3730982⟩,
  ⟨3443441,3730914⟩,
  ⟨3443367,3730846⟩,
  ⟨3443294,3730777⟩,
  ⟨3443220,3730709⟩,
  ⟨3443146,3730641⟩,
  ⟨3443072,3730573⟩,
  ⟨3442998,3730504⟩,
  ⟨3442924,3730436⟩,
  ⟨3442850,3730368⟩,
  ⟨3442776,3730300⟩,
  ⟨3442703,3730231⟩,
  ⟨3442629,3730163⟩,
  ⟨3442555,3730095⟩,
  ⟨3442481,3730027⟩,
  ⟨3442407,3729959⟩
]

theorem screenA104000Block07360_07392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07360 screenA104000Boundary07392 screenA104000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7360 screenA104000Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07392_07424 : List CellEndpoint := [
  ⟨3442334,3729890⟩,
  ⟨3442260,3729822⟩,
  ⟨3442186,3729754⟩,
  ⟨3442112,3729686⟩,
  ⟨3442038,3729618⟩,
  ⟨3441965,3729550⟩,
  ⟨3441891,3729482⟩,
  ⟨3441817,3729413⟩,
  ⟨3441743,3729345⟩,
  ⟨3441670,3729277⟩,
  ⟨3441596,3729209⟩,
  ⟨3441522,3729141⟩,
  ⟨3441449,3729073⟩,
  ⟨3441375,3729005⟩,
  ⟨3441301,3728937⟩,
  ⟨3441228,3728869⟩,
  ⟨3441154,3728801⟩,
  ⟨3441080,3728733⟩,
  ⟨3441007,3728665⟩,
  ⟨3440933,3728597⟩,
  ⟨3440859,3728529⟩,
  ⟨3440786,3728461⟩,
  ⟨3440712,3728393⟩,
  ⟨3440638,3728325⟩,
  ⟨3440565,3728257⟩,
  ⟨3440491,3728189⟩,
  ⟨3440418,3728121⟩,
  ⟨3440344,3728053⟩,
  ⟨3440270,3727985⟩,
  ⟨3440197,3727917⟩,
  ⟨3440123,3727849⟩,
  ⟨3440050,3727781⟩
]

theorem screenA104000Block07392_07424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07392 screenA104000Boundary07424 screenA104000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7392 screenA104000Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07424_07456 : List CellEndpoint := [
  ⟨3439976,3727713⟩,
  ⟨3439903,3727645⟩,
  ⟨3439829,3727577⟩,
  ⟨3439756,3727509⟩,
  ⟨3439682,3727442⟩,
  ⟨3439609,3727374⟩,
  ⟨3439535,3727306⟩,
  ⟨3439462,3727238⟩,
  ⟨3439388,3727170⟩,
  ⟨3439315,3727102⟩,
  ⟨3439241,3727034⟩,
  ⟨3439168,3726967⟩,
  ⟨3439095,3726899⟩,
  ⟨3439021,3726831⟩,
  ⟨3438948,3726763⟩,
  ⟨3438874,3726695⟩,
  ⟨3438801,3726628⟩,
  ⟨3438728,3726560⟩,
  ⟨3438654,3726492⟩,
  ⟨3438581,3726424⟩,
  ⟨3438507,3726356⟩,
  ⟨3438434,3726289⟩,
  ⟨3438361,3726221⟩,
  ⟨3438287,3726153⟩,
  ⟨3438214,3726085⟩,
  ⟨3438141,3726018⟩,
  ⟨3438067,3725950⟩,
  ⟨3437994,3725882⟩,
  ⟨3437921,3725815⟩,
  ⟨3437847,3725747⟩,
  ⟨3437774,3725679⟩,
  ⟨3437701,3725612⟩
]

theorem screenA104000Block07424_07456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07424 screenA104000Boundary07456 screenA104000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7424 screenA104000Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07456_07488 : List CellEndpoint := [
  ⟨3437627,3725544⟩,
  ⟨3437554,3725476⟩,
  ⟨3437481,3725409⟩,
  ⟨3437408,3725341⟩,
  ⟨3437334,3725273⟩,
  ⟨3437261,3725206⟩,
  ⟨3437188,3725138⟩,
  ⟨3437115,3725071⟩,
  ⟨3437041,3725003⟩,
  ⟨3436968,3724935⟩,
  ⟨3436895,3724868⟩,
  ⟨3436822,3724800⟩,
  ⟨3436749,3724733⟩,
  ⟨3436675,3724665⟩,
  ⟨3436602,3724598⟩,
  ⟨3436529,3724530⟩,
  ⟨3436456,3724462⟩,
  ⟨3436383,3724395⟩,
  ⟨3436310,3724327⟩,
  ⟨3436237,3724260⟩,
  ⟨3436163,3724192⟩,
  ⟨3436090,3724125⟩,
  ⟨3436017,3724057⟩,
  ⟨3435944,3723990⟩,
  ⟨3435871,3723922⟩,
  ⟨3435798,3723855⟩,
  ⟨3435725,3723788⟩,
  ⟨3435652,3723720⟩,
  ⟨3435579,3723653⟩,
  ⟨3435506,3723585⟩,
  ⟨3435433,3723518⟩,
  ⟨3435360,3723450⟩
]

theorem screenA104000Block07456_07488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07456 screenA104000Boundary07488 screenA104000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7456 screenA104000Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07488_07520 : List CellEndpoint := [
  ⟨3435287,3723383⟩,
  ⟨3435214,3723316⟩,
  ⟨3435141,3723248⟩,
  ⟨3435068,3723181⟩,
  ⟨3434995,3723113⟩,
  ⟨3434922,3723046⟩,
  ⟨3434849,3722979⟩,
  ⟨3434776,3722911⟩,
  ⟨3434703,3722844⟩,
  ⟨3434630,3722777⟩,
  ⟨3434557,3722709⟩,
  ⟨3434484,3722642⟩,
  ⟨3434411,3722575⟩,
  ⟨3434338,3722507⟩,
  ⟨3434265,3722440⟩,
  ⟨3434192,3722373⟩,
  ⟨3434119,3722306⟩,
  ⟨3434046,3722238⟩,
  ⟨3433974,3722171⟩,
  ⟨3433901,3722104⟩,
  ⟨3433828,3722037⟩,
  ⟨3433755,3721969⟩,
  ⟨3433682,3721902⟩,
  ⟨3433609,3721835⟩,
  ⟨3433536,3721768⟩,
  ⟨3433464,3721700⟩,
  ⟨3433391,3721633⟩,
  ⟨3433318,3721566⟩,
  ⟨3433245,3721499⟩,
  ⟨3433172,3721432⟩,
  ⟨3433100,3721364⟩,
  ⟨3433027,3721297⟩
]

theorem screenA104000Block07488_07520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07488 screenA104000Boundary07520 screenA104000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7488 screenA104000Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07520_07552 : List CellEndpoint := [
  ⟨3432954,3721230⟩,
  ⟨3432881,3721163⟩,
  ⟨3432809,3721096⟩,
  ⟨3432736,3721029⟩,
  ⟨3432663,3720962⟩,
  ⟨3432591,3720894⟩,
  ⟨3432518,3720827⟩,
  ⟨3432445,3720760⟩,
  ⟨3432372,3720693⟩,
  ⟨3432300,3720626⟩,
  ⟨3432227,3720559⟩,
  ⟨3432154,3720492⟩,
  ⟨3432082,3720425⟩,
  ⟨3432009,3720358⟩,
  ⟨3431936,3720291⟩,
  ⟨3431864,3720224⟩,
  ⟨3431791,3720157⟩,
  ⟨3431719,3720090⟩,
  ⟨3431646,3720023⟩,
  ⟨3431573,3719956⟩,
  ⟨3431501,3719889⟩,
  ⟨3431428,3719822⟩,
  ⟨3431356,3719755⟩,
  ⟨3431283,3719688⟩,
  ⟨3431210,3719621⟩,
  ⟨3431138,3719554⟩,
  ⟨3431065,3719487⟩,
  ⟨3430993,3719420⟩,
  ⟨3430920,3719353⟩,
  ⟨3430848,3719286⟩,
  ⟨3430775,3719219⟩,
  ⟨3430703,3719152⟩
]

theorem screenA104000Block07520_07552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07520 screenA104000Boundary07552 screenA104000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7520 screenA104000Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07552_07584 : List CellEndpoint := [
  ⟨3430630,3719085⟩,
  ⟨3430558,3719018⟩,
  ⟨3430485,3718952⟩,
  ⟨3430413,3718885⟩,
  ⟨3430340,3718818⟩,
  ⟨3430268,3718751⟩,
  ⟨3430195,3718684⟩,
  ⟨3430123,3718617⟩,
  ⟨3430050,3718550⟩,
  ⟨3429978,3718484⟩,
  ⟨3429905,3718417⟩,
  ⟨3429833,3718350⟩,
  ⟨3429760,3718283⟩,
  ⟨3429688,3718216⟩,
  ⟨3429616,3718149⟩,
  ⟨3429543,3718083⟩,
  ⟨3429471,3718016⟩,
  ⟨3429398,3717949⟩,
  ⟨3429326,3717882⟩,
  ⟨3429254,3717816⟩,
  ⟨3429181,3717749⟩,
  ⟨3429109,3717682⟩,
  ⟨3429037,3717615⟩,
  ⟨3428964,3717549⟩,
  ⟨3428892,3717482⟩,
  ⟨3428820,3717415⟩,
  ⟨3428747,3717348⟩,
  ⟨3428675,3717282⟩,
  ⟨3428603,3717215⟩,
  ⟨3428530,3717148⟩,
  ⟨3428458,3717082⟩,
  ⟨3428386,3717015⟩
]

theorem screenA104000Block07552_07584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07552 screenA104000Boundary07584 screenA104000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7552 screenA104000Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07584_07616 : List CellEndpoint := [
  ⟨3428314,3716948⟩,
  ⟨3428241,3716882⟩,
  ⟨3428169,3716815⟩,
  ⟨3428097,3716749⟩,
  ⟨3428025,3716682⟩,
  ⟨3427952,3716615⟩,
  ⟨3427880,3716549⟩,
  ⟨3427808,3716482⟩,
  ⟨3427736,3716415⟩,
  ⟨3427663,3716349⟩,
  ⟨3427591,3716282⟩,
  ⟨3427519,3716216⟩,
  ⟨3427447,3716149⟩,
  ⟨3427375,3716083⟩,
  ⟨3427303,3716016⟩,
  ⟨3427230,3715950⟩,
  ⟨3427158,3715883⟩,
  ⟨3427086,3715816⟩,
  ⟨3427014,3715750⟩,
  ⟨3426942,3715683⟩,
  ⟨3426870,3715617⟩,
  ⟨3426798,3715550⟩,
  ⟨3426726,3715484⟩,
  ⟨3426654,3715417⟩,
  ⟨3426582,3715351⟩,
  ⟨3426509,3715285⟩,
  ⟨3426437,3715218⟩,
  ⟨3426365,3715152⟩,
  ⟨3426293,3715085⟩,
  ⟨3426221,3715019⟩,
  ⟨3426149,3714952⟩,
  ⟨3426077,3714886⟩
]

theorem screenA104000Block07584_07616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07584 screenA104000Boundary07616 screenA104000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7584 screenA104000Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07616_07648 : List CellEndpoint := [
  ⟨3426005,3714819⟩,
  ⟨3425933,3714753⟩,
  ⟨3425861,3714687⟩,
  ⟨3425789,3714620⟩,
  ⟨3425717,3714554⟩,
  ⟨3425645,3714488⟩,
  ⟨3425573,3714421⟩,
  ⟨3425501,3714355⟩,
  ⟨3425429,3714288⟩,
  ⟨3425358,3714222⟩,
  ⟨3425286,3714156⟩,
  ⟨3425214,3714089⟩,
  ⟨3425142,3714023⟩,
  ⟨3425070,3713957⟩,
  ⟨3424998,3713891⟩,
  ⟨3424926,3713824⟩,
  ⟨3424854,3713758⟩,
  ⟨3424782,3713692⟩,
  ⟨3424710,3713625⟩,
  ⟨3424639,3713559⟩,
  ⟨3424567,3713493⟩,
  ⟨3424495,3713427⟩,
  ⟨3424423,3713360⟩,
  ⟨3424351,3713294⟩,
  ⟨3424279,3713228⟩,
  ⟨3424208,3713162⟩,
  ⟨3424136,3713096⟩,
  ⟨3424064,3713029⟩,
  ⟨3423992,3712963⟩,
  ⟨3423920,3712897⟩,
  ⟨3423849,3712831⟩,
  ⟨3423777,3712765⟩
]

theorem screenA104000Block07616_07648 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07616 screenA104000Boundary07648 screenA104000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7616 screenA104000Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07648_07680 : List CellEndpoint := [
  ⟨3423705,3712698⟩,
  ⟨3423633,3712632⟩,
  ⟨3423561,3712566⟩,
  ⟨3423490,3712500⟩,
  ⟨3423418,3712434⟩,
  ⟨3423346,3712368⟩,
  ⟨3423275,3712302⟩,
  ⟨3423203,3712235⟩,
  ⟨3423131,3712169⟩,
  ⟨3423059,3712103⟩,
  ⟨3422988,3712037⟩,
  ⟨3422916,3711971⟩,
  ⟨3422844,3711905⟩,
  ⟨3422773,3711839⟩,
  ⟨3422701,3711773⟩,
  ⟨3422629,3711707⟩,
  ⟨3422558,3711641⟩,
  ⟨3422486,3711575⟩,
  ⟨3422414,3711509⟩,
  ⟨3422343,3711443⟩,
  ⟨3422271,3711377⟩,
  ⟨3422200,3711311⟩,
  ⟨3422128,3711245⟩,
  ⟨3422056,3711179⟩,
  ⟨3421985,3711113⟩,
  ⟨3421913,3711047⟩,
  ⟨3421842,3710981⟩,
  ⟨3421770,3710915⟩,
  ⟨3421699,3710849⟩,
  ⟨3421627,3710783⟩,
  ⟨3421555,3710717⟩,
  ⟨3421484,3710651⟩
]

theorem screenA104000Block07648_07680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07648 screenA104000Boundary07680 screenA104000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7648 screenA104000Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07168_07232 : List CellEndpoint := screenA104000Rows07168_07200++screenA104000Rows07200_07232
theorem screenA104000Block07168_07232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary07232 screenA104000Rows07168_07232 :=
  screenA104000Block07168_07200.append screenA104000Block07200_07232

def screenA104000Rows07232_07296 : List CellEndpoint := screenA104000Rows07232_07264++screenA104000Rows07264_07296
theorem screenA104000Block07232_07296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07232 screenA104000Boundary07296 screenA104000Rows07232_07296 :=
  screenA104000Block07232_07264.append screenA104000Block07264_07296

def screenA104000Rows07168_07296 : List CellEndpoint := screenA104000Rows07168_07232++screenA104000Rows07232_07296
theorem screenA104000Block07168_07296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary07296 screenA104000Rows07168_07296 :=
  screenA104000Block07168_07232.append screenA104000Block07232_07296

def screenA104000Rows07296_07360 : List CellEndpoint := screenA104000Rows07296_07328++screenA104000Rows07328_07360
theorem screenA104000Block07296_07360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07296 screenA104000Boundary07360 screenA104000Rows07296_07360 :=
  screenA104000Block07296_07328.append screenA104000Block07328_07360

def screenA104000Rows07360_07424 : List CellEndpoint := screenA104000Rows07360_07392++screenA104000Rows07392_07424
theorem screenA104000Block07360_07424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07360 screenA104000Boundary07424 screenA104000Rows07360_07424 :=
  screenA104000Block07360_07392.append screenA104000Block07392_07424

def screenA104000Rows07296_07424 : List CellEndpoint := screenA104000Rows07296_07360++screenA104000Rows07360_07424
theorem screenA104000Block07296_07424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07296 screenA104000Boundary07424 screenA104000Rows07296_07424 :=
  screenA104000Block07296_07360.append screenA104000Block07360_07424

def screenA104000Rows07168_07424 : List CellEndpoint := screenA104000Rows07168_07296++screenA104000Rows07296_07424
theorem screenA104000Block07168_07424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary07424 screenA104000Rows07168_07424 :=
  screenA104000Block07168_07296.append screenA104000Block07296_07424

def screenA104000Rows07424_07488 : List CellEndpoint := screenA104000Rows07424_07456++screenA104000Rows07456_07488
theorem screenA104000Block07424_07488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07424 screenA104000Boundary07488 screenA104000Rows07424_07488 :=
  screenA104000Block07424_07456.append screenA104000Block07456_07488

def screenA104000Rows07488_07552 : List CellEndpoint := screenA104000Rows07488_07520++screenA104000Rows07520_07552
theorem screenA104000Block07488_07552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07488 screenA104000Boundary07552 screenA104000Rows07488_07552 :=
  screenA104000Block07488_07520.append screenA104000Block07520_07552

def screenA104000Rows07424_07552 : List CellEndpoint := screenA104000Rows07424_07488++screenA104000Rows07488_07552
theorem screenA104000Block07424_07552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07424 screenA104000Boundary07552 screenA104000Rows07424_07552 :=
  screenA104000Block07424_07488.append screenA104000Block07488_07552

def screenA104000Rows07552_07616 : List CellEndpoint := screenA104000Rows07552_07584++screenA104000Rows07584_07616
theorem screenA104000Block07552_07616 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07552 screenA104000Boundary07616 screenA104000Rows07552_07616 :=
  screenA104000Block07552_07584.append screenA104000Block07584_07616

def screenA104000Rows07616_07680 : List CellEndpoint := screenA104000Rows07616_07648++screenA104000Rows07648_07680
theorem screenA104000Block07616_07680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07616 screenA104000Boundary07680 screenA104000Rows07616_07680 :=
  screenA104000Block07616_07648.append screenA104000Block07648_07680

def screenA104000Rows07552_07680 : List CellEndpoint := screenA104000Rows07552_07616++screenA104000Rows07616_07680
theorem screenA104000Block07552_07680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07552 screenA104000Boundary07680 screenA104000Rows07552_07680 :=
  screenA104000Block07552_07616.append screenA104000Block07616_07680

def screenA104000Rows07424_07680 : List CellEndpoint := screenA104000Rows07424_07552++screenA104000Rows07552_07680
theorem screenA104000Block07424_07680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07424 screenA104000Boundary07680 screenA104000Rows07424_07680 :=
  screenA104000Block07424_07552.append screenA104000Block07552_07680

def screenA104000Rows07168_07680 : List CellEndpoint := screenA104000Rows07168_07424++screenA104000Rows07424_07680
theorem screenA104000Block07168_07680 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary07680 screenA104000Rows07168_07680 :=
  screenA104000Block07168_07424.append screenA104000Block07424_07680

end V8.RealModel.ScreenGrid
