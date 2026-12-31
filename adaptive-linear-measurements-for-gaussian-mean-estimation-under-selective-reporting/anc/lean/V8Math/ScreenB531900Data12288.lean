import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows12288_12320 : List CellEndpoint := [
  ⟨3627837,3906345⟩,
  ⟨3627794,3906306⟩,
  ⟨3627751,3906267⟩,
  ⟨3627707,3906227⟩,
  ⟨3627664,3906188⟩,
  ⟨3627620,3906149⟩,
  ⟨3627577,3906109⟩,
  ⟨3627534,3906070⟩,
  ⟨3627490,3906031⟩,
  ⟨3627447,3905991⟩,
  ⟨3627404,3905952⟩,
  ⟨3627360,3905913⟩,
  ⟨3627317,3905873⟩,
  ⟨3627274,3905834⟩,
  ⟨3627230,3905795⟩,
  ⟨3627187,3905755⟩,
  ⟨3627144,3905716⟩,
  ⟨3627100,3905677⟩,
  ⟨3627057,3905638⟩,
  ⟨3627014,3905598⟩,
  ⟨3626970,3905559⟩,
  ⟨3626927,3905520⟩,
  ⟨3626884,3905480⟩,
  ⟨3626840,3905441⟩,
  ⟨3626797,3905402⟩,
  ⟨3626754,3905363⟩,
  ⟨3626710,3905323⟩,
  ⟨3626667,3905284⟩,
  ⟨3626624,3905245⟩,
  ⟨3626581,3905205⟩,
  ⟨3626537,3905166⟩,
  ⟨3626494,3905127⟩
]

theorem screenB531900Block12288_12320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary12320 screenB531900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12288 screenB531900Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12320_12352 : List CellEndpoint := [
  ⟨3626451,3905088⟩,
  ⟨3626407,3905048⟩,
  ⟨3626364,3905009⟩,
  ⟨3626321,3904970⟩,
  ⟨3626277,3904931⟩,
  ⟨3626234,3904891⟩,
  ⟨3626191,3904852⟩,
  ⟨3626148,3904813⟩,
  ⟨3626104,3904774⟩,
  ⟨3626061,3904734⟩,
  ⟨3626018,3904695⟩,
  ⟨3625975,3904656⟩,
  ⟨3625931,3904617⟩,
  ⟨3625888,3904578⟩,
  ⟨3625845,3904538⟩,
  ⟨3625802,3904499⟩,
  ⟨3625758,3904460⟩,
  ⟨3625715,3904421⟩,
  ⟨3625672,3904381⟩,
  ⟨3625629,3904342⟩,
  ⟨3625585,3904303⟩,
  ⟨3625542,3904264⟩,
  ⟨3625499,3904225⟩,
  ⟨3625456,3904185⟩,
  ⟨3625412,3904146⟩,
  ⟨3625369,3904107⟩,
  ⟨3625326,3904068⟩,
  ⟨3625283,3904029⟩,
  ⟨3625240,3903990⟩,
  ⟨3625196,3903950⟩,
  ⟨3625153,3903911⟩,
  ⟨3625110,3903872⟩
]

theorem screenB531900Block12320_12352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12320 screenB531900Boundary12352 screenB531900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12320 screenB531900Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12352_12384 : List CellEndpoint := [
  ⟨3625067,3903833⟩,
  ⟨3625024,3903794⟩,
  ⟨3624980,3903755⟩,
  ⟨3624937,3903715⟩,
  ⟨3624894,3903676⟩,
  ⟨3624851,3903637⟩,
  ⟨3624808,3903598⟩,
  ⟨3624764,3903559⟩,
  ⟨3624721,3903520⟩,
  ⟨3624678,3903480⟩,
  ⟨3624635,3903441⟩,
  ⟨3624592,3903402⟩,
  ⟨3624549,3903363⟩,
  ⟨3624505,3903324⟩,
  ⟨3624462,3903285⟩,
  ⟨3624419,3903246⟩,
  ⟨3624376,3903207⟩,
  ⟨3624333,3903167⟩,
  ⟨3624290,3903128⟩,
  ⟨3624246,3903089⟩,
  ⟨3624203,3903050⟩,
  ⟨3624160,3903011⟩,
  ⟨3624117,3902972⟩,
  ⟨3624074,3902933⟩,
  ⟨3624031,3902894⟩,
  ⟨3623988,3902855⟩,
  ⟨3623944,3902815⟩,
  ⟨3623901,3902776⟩,
  ⟨3623858,3902737⟩,
  ⟨3623815,3902698⟩,
  ⟨3623772,3902659⟩,
  ⟨3623729,3902620⟩
]

theorem screenB531900Block12352_12384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12352 screenB531900Boundary12384 screenB531900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12352 screenB531900Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12384_12416 : List CellEndpoint := [
  ⟨3623686,3902581⟩,
  ⟨3623643,3902542⟩,
  ⟨3623600,3902503⟩,
  ⟨3623556,3902464⟩,
  ⟨3623513,3902425⟩,
  ⟨3623470,3902386⟩,
  ⟨3623427,3902347⟩,
  ⟨3623384,3902307⟩,
  ⟨3623341,3902268⟩,
  ⟨3623298,3902229⟩,
  ⟨3623255,3902190⟩,
  ⟨3623212,3902151⟩,
  ⟨3623169,3902112⟩,
  ⟨3623126,3902073⟩,
  ⟨3623082,3902034⟩,
  ⟨3623039,3901995⟩,
  ⟨3622996,3901956⟩,
  ⟨3622953,3901917⟩,
  ⟨3622910,3901878⟩,
  ⟨3622867,3901839⟩,
  ⟨3622824,3901800⟩,
  ⟨3622781,3901761⟩,
  ⟨3622738,3901722⟩,
  ⟨3622695,3901683⟩,
  ⟨3622652,3901644⟩,
  ⟨3622609,3901605⟩,
  ⟨3622566,3901566⟩,
  ⟨3622523,3901527⟩,
  ⟨3622480,3901488⟩,
  ⟨3622437,3901449⟩,
  ⟨3622394,3901410⟩,
  ⟨3622350,3901371⟩
]

theorem screenB531900Block12384_12416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12384 screenB531900Boundary12416 screenB531900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12384 screenB531900Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12416_12448 : List CellEndpoint := [
  ⟨3622307,3901332⟩,
  ⟨3622264,3901293⟩,
  ⟨3622221,3901254⟩,
  ⟨3622178,3901215⟩,
  ⟨3622135,3901176⟩,
  ⟨3622092,3901137⟩,
  ⟨3622049,3901098⟩,
  ⟨3622006,3901059⟩,
  ⟨3621963,3901020⟩,
  ⟨3621920,3900981⟩,
  ⟨3621877,3900942⟩,
  ⟨3621834,3900903⟩,
  ⟨3621791,3900864⟩,
  ⟨3621748,3900825⟩,
  ⟨3621705,3900786⟩,
  ⟨3621662,3900747⟩,
  ⟨3621619,3900708⟩,
  ⟨3621576,3900670⟩,
  ⟨3621533,3900631⟩,
  ⟨3621490,3900592⟩,
  ⟨3621448,3900553⟩,
  ⟨3621405,3900514⟩,
  ⟨3621362,3900475⟩,
  ⟨3621319,3900436⟩,
  ⟨3621276,3900397⟩,
  ⟨3621233,3900358⟩,
  ⟨3621190,3900319⟩,
  ⟨3621147,3900280⟩,
  ⟨3621104,3900241⟩,
  ⟨3621061,3900202⟩,
  ⟨3621018,3900164⟩,
  ⟨3620975,3900125⟩
]

theorem screenB531900Block12416_12448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12416 screenB531900Boundary12448 screenB531900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12416 screenB531900Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12448_12480 : List CellEndpoint := [
  ⟨3620932,3900086⟩,
  ⟨3620889,3900047⟩,
  ⟨3620846,3900008⟩,
  ⟨3620803,3899969⟩,
  ⟨3620760,3899930⟩,
  ⟨3620717,3899891⟩,
  ⟨3620674,3899852⟩,
  ⟨3620631,3899814⟩,
  ⟨3620589,3899775⟩,
  ⟨3620546,3899736⟩,
  ⟨3620503,3899697⟩,
  ⟨3620460,3899658⟩,
  ⟨3620417,3899619⟩,
  ⟨3620374,3899580⟩,
  ⟨3620331,3899541⟩,
  ⟨3620288,3899503⟩,
  ⟨3620245,3899464⟩,
  ⟨3620202,3899425⟩,
  ⟨3620160,3899386⟩,
  ⟨3620117,3899347⟩,
  ⟨3620074,3899308⟩,
  ⟨3620031,3899269⟩,
  ⟨3619988,3899231⟩,
  ⟨3619945,3899192⟩,
  ⟨3619902,3899153⟩,
  ⟨3619859,3899114⟩,
  ⟨3619817,3899075⟩,
  ⟨3619774,3899036⟩,
  ⟨3619731,3898998⟩,
  ⟨3619688,3898959⟩,
  ⟨3619645,3898920⟩,
  ⟨3619602,3898881⟩
]

theorem screenB531900Block12448_12480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12448 screenB531900Boundary12480 screenB531900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12448 screenB531900Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12480_12512 : List CellEndpoint := [
  ⟨3619559,3898842⟩,
  ⟨3619517,3898804⟩,
  ⟨3619474,3898765⟩,
  ⟨3619431,3898726⟩,
  ⟨3619388,3898687⟩,
  ⟨3619345,3898648⟩,
  ⟨3619302,3898610⟩,
  ⟨3619259,3898571⟩,
  ⟨3619217,3898532⟩,
  ⟨3619174,3898493⟩,
  ⟨3619131,3898454⟩,
  ⟨3619088,3898416⟩,
  ⟨3619045,3898377⟩,
  ⟨3619003,3898338⟩,
  ⟨3618960,3898299⟩,
  ⟨3618917,3898261⟩,
  ⟨3618874,3898222⟩,
  ⟨3618831,3898183⟩,
  ⟨3618789,3898144⟩,
  ⟨3618746,3898106⟩,
  ⟨3618703,3898067⟩,
  ⟨3618660,3898028⟩,
  ⟨3618617,3897989⟩,
  ⟨3618575,3897951⟩,
  ⟨3618532,3897912⟩,
  ⟨3618489,3897873⟩,
  ⟨3618446,3897834⟩,
  ⟨3618403,3897796⟩,
  ⟨3618361,3897757⟩,
  ⟨3618318,3897718⟩,
  ⟨3618275,3897679⟩,
  ⟨3618232,3897641⟩
]

theorem screenB531900Block12480_12512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12480 screenB531900Boundary12512 screenB531900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12480 screenB531900Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12512_12544 : List CellEndpoint := [
  ⟨3618190,3897602⟩,
  ⟨3618147,3897563⟩,
  ⟨3618104,3897524⟩,
  ⟨3618061,3897486⟩,
  ⟨3618019,3897447⟩,
  ⟨3617976,3897408⟩,
  ⟨3617933,3897370⟩,
  ⟨3617890,3897331⟩,
  ⟨3617848,3897292⟩,
  ⟨3617805,3897254⟩,
  ⟨3617762,3897215⟩,
  ⟨3617719,3897176⟩,
  ⟨3617677,3897137⟩,
  ⟨3617634,3897099⟩,
  ⟨3617591,3897060⟩,
  ⟨3617548,3897021⟩,
  ⟨3617506,3896983⟩,
  ⟨3617463,3896944⟩,
  ⟨3617420,3896905⟩,
  ⟨3617378,3896867⟩,
  ⟨3617335,3896828⟩,
  ⟨3617292,3896789⟩,
  ⟨3617249,3896751⟩,
  ⟨3617207,3896712⟩,
  ⟨3617164,3896673⟩,
  ⟨3617121,3896635⟩,
  ⟨3617079,3896596⟩,
  ⟨3617036,3896557⟩,
  ⟨3616993,3896519⟩,
  ⟨3616951,3896480⟩,
  ⟨3616908,3896441⟩,
  ⟨3616865,3896403⟩
]

theorem screenB531900Block12512_12544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12512 screenB531900Boundary12544 screenB531900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12512 screenB531900Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12544_12576 : List CellEndpoint := [
  ⟨3616822,3896364⟩,
  ⟨3616780,3896326⟩,
  ⟨3616737,3896287⟩,
  ⟨3616694,3896248⟩,
  ⟨3616652,3896210⟩,
  ⟨3616609,3896171⟩,
  ⟨3616566,3896132⟩,
  ⟨3616524,3896094⟩,
  ⟨3616481,3896055⟩,
  ⟨3616438,3896017⟩,
  ⟨3616396,3895978⟩,
  ⟨3616353,3895939⟩,
  ⟨3616310,3895901⟩,
  ⟨3616268,3895862⟩,
  ⟨3616225,3895824⟩,
  ⟨3616183,3895785⟩,
  ⟨3616140,3895746⟩,
  ⟨3616097,3895708⟩,
  ⟨3616055,3895669⟩,
  ⟨3616012,3895631⟩,
  ⟨3615969,3895592⟩,
  ⟨3615927,3895554⟩,
  ⟨3615884,3895515⟩,
  ⟨3615841,3895476⟩,
  ⟨3615799,3895438⟩,
  ⟨3615756,3895399⟩,
  ⟨3615714,3895361⟩,
  ⟨3615671,3895322⟩,
  ⟨3615628,3895284⟩,
  ⟨3615586,3895245⟩,
  ⟨3615543,3895206⟩,
  ⟨3615501,3895168⟩
]

theorem screenB531900Block12544_12576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12544 screenB531900Boundary12576 screenB531900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12544 screenB531900Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12576_12608 : List CellEndpoint := [
  ⟨3615458,3895129⟩,
  ⟨3615415,3895091⟩,
  ⟨3615373,3895052⟩,
  ⟨3615330,3895014⟩,
  ⟨3615288,3894975⟩,
  ⟨3615245,3894937⟩,
  ⟨3615202,3894898⟩,
  ⟨3615160,3894860⟩,
  ⟨3615117,3894821⟩,
  ⟨3615075,3894783⟩,
  ⟨3615032,3894744⟩,
  ⟨3614990,3894705⟩,
  ⟨3614947,3894667⟩,
  ⟨3614904,3894628⟩,
  ⟨3614862,3894590⟩,
  ⟨3614819,3894551⟩,
  ⟨3614777,3894513⟩,
  ⟨3614734,3894474⟩,
  ⟨3614692,3894436⟩,
  ⟨3614649,3894397⟩,
  ⟨3614607,3894359⟩,
  ⟨3614564,3894320⟩,
  ⟨3614522,3894282⟩,
  ⟨3614479,3894243⟩,
  ⟨3614436,3894205⟩,
  ⟨3614394,3894167⟩,
  ⟨3614351,3894128⟩,
  ⟨3614309,3894090⟩,
  ⟨3614266,3894051⟩,
  ⟨3614224,3894013⟩,
  ⟨3614181,3893974⟩,
  ⟨3614139,3893936⟩
]

theorem screenB531900Block12576_12608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12576 screenB531900Boundary12608 screenB531900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12576 screenB531900Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12608_12640 : List CellEndpoint := [
  ⟨3614096,3893897⟩,
  ⟨3614054,3893859⟩,
  ⟨3614011,3893820⟩,
  ⟨3613969,3893782⟩,
  ⟨3613926,3893743⟩,
  ⟨3613884,3893705⟩,
  ⟨3613841,3893667⟩,
  ⟨3613799,3893628⟩,
  ⟨3613756,3893590⟩,
  ⟨3613714,3893551⟩,
  ⟨3613671,3893513⟩,
  ⟨3613629,3893474⟩,
  ⟨3613586,3893436⟩,
  ⟨3613544,3893397⟩,
  ⟨3613501,3893359⟩,
  ⟨3613459,3893321⟩,
  ⟨3613417,3893282⟩,
  ⟨3613374,3893244⟩,
  ⟨3613332,3893205⟩,
  ⟨3613289,3893167⟩,
  ⟨3613247,3893129⟩,
  ⟨3613204,3893090⟩,
  ⟨3613162,3893052⟩,
  ⟨3613119,3893013⟩,
  ⟨3613077,3892975⟩,
  ⟨3613035,3892937⟩,
  ⟨3612992,3892898⟩,
  ⟨3612950,3892860⟩,
  ⟨3612907,3892821⟩,
  ⟨3612865,3892783⟩,
  ⟨3612822,3892745⟩,
  ⟨3612780,3892706⟩
]

theorem screenB531900Block12608_12640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12608 screenB531900Boundary12640 screenB531900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12608 screenB531900Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12640_12672 : List CellEndpoint := [
  ⟨3612738,3892668⟩,
  ⟨3612695,3892630⟩,
  ⟨3612653,3892591⟩,
  ⟨3612610,3892553⟩,
  ⟨3612568,3892514⟩,
  ⟨3612525,3892476⟩,
  ⟨3612483,3892438⟩,
  ⟨3612441,3892399⟩,
  ⟨3612398,3892361⟩,
  ⟨3612356,3892323⟩,
  ⟨3612313,3892284⟩,
  ⟨3612271,3892246⟩,
  ⟨3612229,3892208⟩,
  ⟨3612186,3892169⟩,
  ⟨3612144,3892131⟩,
  ⟨3612102,3892093⟩,
  ⟨3612059,3892054⟩,
  ⟨3612017,3892016⟩,
  ⟨3611974,3891978⟩,
  ⟨3611932,3891939⟩,
  ⟨3611890,3891901⟩,
  ⟨3611847,3891863⟩,
  ⟨3611805,3891824⟩,
  ⟨3611763,3891786⟩,
  ⟨3611720,3891748⟩,
  ⟨3611678,3891709⟩,
  ⟨3611636,3891671⟩,
  ⟨3611593,3891633⟩,
  ⟨3611551,3891595⟩,
  ⟨3611509,3891556⟩,
  ⟨3611466,3891518⟩,
  ⟨3611424,3891480⟩
]

theorem screenB531900Block12640_12672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12640 screenB531900Boundary12672 screenB531900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12640 screenB531900Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12672_12704 : List CellEndpoint := [
  ⟨3611381,3891441⟩,
  ⟨3611339,3891403⟩,
  ⟨3611297,3891365⟩,
  ⟨3611254,3891326⟩,
  ⟨3611212,3891288⟩,
  ⟨3611170,3891250⟩,
  ⟨3611127,3891212⟩,
  ⟨3611085,3891173⟩,
  ⟨3611043,3891135⟩,
  ⟨3611001,3891097⟩,
  ⟨3610958,3891059⟩,
  ⟨3610916,3891020⟩,
  ⟨3610874,3890982⟩,
  ⟨3610831,3890944⟩,
  ⟨3610789,3890906⟩,
  ⟨3610747,3890867⟩,
  ⟨3610704,3890829⟩,
  ⟨3610662,3890791⟩,
  ⟨3610620,3890753⟩,
  ⟨3610577,3890714⟩,
  ⟨3610535,3890676⟩,
  ⟨3610493,3890638⟩,
  ⟨3610451,3890600⟩,
  ⟨3610408,3890561⟩,
  ⟨3610366,3890523⟩,
  ⟨3610324,3890485⟩,
  ⟨3610281,3890447⟩,
  ⟨3610239,3890409⟩,
  ⟨3610197,3890370⟩,
  ⟨3610155,3890332⟩,
  ⟨3610112,3890294⟩,
  ⟨3610070,3890256⟩
]

theorem screenB531900Block12672_12704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12672 screenB531900Boundary12704 screenB531900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12672 screenB531900Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12704_12736 : List CellEndpoint := [
  ⟨3610028,3890218⟩,
  ⟨3609986,3890179⟩,
  ⟨3609943,3890141⟩,
  ⟨3609901,3890103⟩,
  ⟨3609859,3890065⟩,
  ⟨3609817,3890027⟩,
  ⟨3609774,3889988⟩,
  ⟨3609732,3889950⟩,
  ⟨3609690,3889912⟩,
  ⟨3609648,3889874⟩,
  ⟨3609605,3889836⟩,
  ⟨3609563,3889797⟩,
  ⟨3609521,3889759⟩,
  ⟨3609479,3889721⟩,
  ⟨3609436,3889683⟩,
  ⟨3609394,3889645⟩,
  ⟨3609352,3889607⟩,
  ⟨3609310,3889568⟩,
  ⟨3609268,3889530⟩,
  ⟨3609225,3889492⟩,
  ⟨3609183,3889454⟩,
  ⟨3609141,3889416⟩,
  ⟨3609099,3889378⟩,
  ⟨3609057,3889340⟩,
  ⟨3609014,3889301⟩,
  ⟨3608972,3889263⟩,
  ⟨3608930,3889225⟩,
  ⟨3608888,3889187⟩,
  ⟨3608846,3889149⟩,
  ⟨3608803,3889111⟩,
  ⟨3608761,3889073⟩,
  ⟨3608719,3889035⟩
]

theorem screenB531900Block12704_12736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12704 screenB531900Boundary12736 screenB531900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12704 screenB531900Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12736_12768 : List CellEndpoint := [
  ⟨3608677,3888996⟩,
  ⟨3608635,3888958⟩,
  ⟨3608592,3888920⟩,
  ⟨3608550,3888882⟩,
  ⟨3608508,3888844⟩,
  ⟨3608466,3888806⟩,
  ⟨3608424,3888768⟩,
  ⟨3608382,3888730⟩,
  ⟨3608340,3888692⟩,
  ⟨3608297,3888653⟩,
  ⟨3608255,3888615⟩,
  ⟨3608213,3888577⟩,
  ⟨3608171,3888539⟩,
  ⟨3608129,3888501⟩,
  ⟨3608087,3888463⟩,
  ⟨3608045,3888425⟩,
  ⟨3608002,3888387⟩,
  ⟨3607960,3888349⟩,
  ⟨3607918,3888311⟩,
  ⟨3607876,3888273⟩,
  ⟨3607834,3888235⟩,
  ⟨3607792,3888197⟩,
  ⟨3607750,3888159⟩,
  ⟨3607708,3888120⟩,
  ⟨3607665,3888082⟩,
  ⟨3607623,3888044⟩,
  ⟨3607581,3888006⟩,
  ⟨3607539,3887968⟩,
  ⟨3607497,3887930⟩,
  ⟨3607455,3887892⟩,
  ⟨3607413,3887854⟩,
  ⟨3607371,3887816⟩
]

theorem screenB531900Block12736_12768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12736 screenB531900Boundary12768 screenB531900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12736 screenB531900Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12768_12800 : List CellEndpoint := [
  ⟨3607329,3887778⟩,
  ⟨3607287,3887740⟩,
  ⟨3607245,3887702⟩,
  ⟨3607202,3887664⟩,
  ⟨3607160,3887626⟩,
  ⟨3607118,3887588⟩,
  ⟨3607076,3887550⟩,
  ⟨3607034,3887512⟩,
  ⟨3606992,3887474⟩,
  ⟨3606950,3887436⟩,
  ⟨3606908,3887398⟩,
  ⟨3606866,3887360⟩,
  ⟨3606824,3887322⟩,
  ⟨3606782,3887284⟩,
  ⟨3606740,3887246⟩,
  ⟨3606698,3887208⟩,
  ⟨3606656,3887170⟩,
  ⟨3606614,3887132⟩,
  ⟨3606572,3887094⟩,
  ⟨3606530,3887056⟩,
  ⟨3606488,3887018⟩,
  ⟨3606446,3886980⟩,
  ⟨3606404,3886942⟩,
  ⟨3606361,3886904⟩,
  ⟨3606319,3886866⟩,
  ⟨3606277,3886828⟩,
  ⟨3606235,3886790⟩,
  ⟨3606193,3886752⟩,
  ⟨3606151,3886714⟩,
  ⟨3606109,3886676⟩,
  ⟨3606067,3886638⟩,
  ⟨3606025,3886600⟩
]

theorem screenB531900Block12768_12800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12768 screenB531900Boundary12800 screenB531900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12768 screenB531900Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12800_12832 : List CellEndpoint := [
  ⟨3605983,3886562⟩,
  ⟨3605941,3886524⟩,
  ⟨3605899,3886487⟩,
  ⟨3605857,3886449⟩,
  ⟨3605815,3886411⟩,
  ⟨3605773,3886373⟩,
  ⟨3605731,3886335⟩,
  ⟨3605689,3886297⟩,
  ⟨3605647,3886259⟩,
  ⟨3605605,3886221⟩,
  ⟨3605563,3886183⟩,
  ⟨3605521,3886145⟩,
  ⟨3605479,3886107⟩,
  ⟨3605438,3886069⟩,
  ⟨3605396,3886031⟩,
  ⟨3605354,3885994⟩,
  ⟨3605312,3885956⟩,
  ⟨3605270,3885918⟩,
  ⟨3605228,3885880⟩,
  ⟨3605186,3885842⟩,
  ⟨3605144,3885804⟩,
  ⟨3605102,3885766⟩,
  ⟨3605060,3885728⟩,
  ⟨3605018,3885690⟩,
  ⟨3604976,3885652⟩,
  ⟨3604934,3885615⟩,
  ⟨3604892,3885577⟩,
  ⟨3604850,3885539⟩,
  ⟨3604808,3885501⟩,
  ⟨3604766,3885463⟩,
  ⟨3604724,3885425⟩,
  ⟨3604682,3885387⟩
]

theorem screenB531900Block12800_12832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12800 screenB531900Boundary12832 screenB531900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12800 screenB531900Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12832_12864 : List CellEndpoint := [
  ⟨3604640,3885349⟩,
  ⟨3604599,3885312⟩,
  ⟨3604557,3885274⟩,
  ⟨3604515,3885236⟩,
  ⟨3604473,3885198⟩,
  ⟨3604431,3885160⟩,
  ⟨3604389,3885122⟩,
  ⟨3604347,3885084⟩,
  ⟨3604305,3885047⟩,
  ⟨3604263,3885009⟩,
  ⟨3604221,3884971⟩,
  ⟨3604179,3884933⟩,
  ⟨3604138,3884895⟩,
  ⟨3604096,3884857⟩,
  ⟨3604054,3884820⟩,
  ⟨3604012,3884782⟩,
  ⟨3603970,3884744⟩,
  ⟨3603928,3884706⟩,
  ⟨3603886,3884668⟩,
  ⟨3603844,3884631⟩,
  ⟨3603802,3884593⟩,
  ⟨3603761,3884555⟩,
  ⟨3603719,3884517⟩,
  ⟨3603677,3884479⟩,
  ⟨3603635,3884441⟩,
  ⟨3603593,3884404⟩,
  ⟨3603551,3884366⟩,
  ⟨3603509,3884328⟩,
  ⟨3603468,3884290⟩,
  ⟨3603426,3884253⟩,
  ⟨3603384,3884215⟩,
  ⟨3603342,3884177⟩
]

theorem screenB531900Block12832_12864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12832 screenB531900Boundary12864 screenB531900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12832 screenB531900Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12864_12896 : List CellEndpoint := [
  ⟨3603300,3884139⟩,
  ⟨3603258,3884101⟩,
  ⟨3603216,3884064⟩,
  ⟨3603175,3884026⟩,
  ⟨3603133,3883988⟩,
  ⟨3603091,3883950⟩,
  ⟨3603049,3883913⟩,
  ⟨3603007,3883875⟩,
  ⟨3602965,3883837⟩,
  ⟨3602924,3883799⟩,
  ⟨3602882,3883762⟩,
  ⟨3602840,3883724⟩,
  ⟨3602798,3883686⟩,
  ⟨3602756,3883648⟩,
  ⟨3602715,3883611⟩,
  ⟨3602673,3883573⟩,
  ⟨3602631,3883535⟩,
  ⟨3602589,3883497⟩,
  ⟨3602547,3883460⟩,
  ⟨3602506,3883422⟩,
  ⟨3602464,3883384⟩,
  ⟨3602422,3883346⟩,
  ⟨3602380,3883309⟩,
  ⟨3602338,3883271⟩,
  ⟨3602297,3883233⟩,
  ⟨3602255,3883196⟩,
  ⟨3602213,3883158⟩,
  ⟨3602171,3883120⟩,
  ⟨3602130,3883082⟩,
  ⟨3602088,3883045⟩,
  ⟨3602046,3883007⟩,
  ⟨3602004,3882969⟩
]

theorem screenB531900Block12864_12896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12864 screenB531900Boundary12896 screenB531900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12864 screenB531900Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12896_12928 : List CellEndpoint := [
  ⟨3601963,3882932⟩,
  ⟨3601921,3882894⟩,
  ⟨3601879,3882856⟩,
  ⟨3601837,3882818⟩,
  ⟨3601796,3882781⟩,
  ⟨3601754,3882743⟩,
  ⟨3601712,3882705⟩,
  ⟨3601670,3882668⟩,
  ⟨3601629,3882630⟩,
  ⟨3601587,3882592⟩,
  ⟨3601545,3882555⟩,
  ⟨3601503,3882517⟩,
  ⟨3601462,3882479⟩,
  ⟨3601420,3882442⟩,
  ⟨3601378,3882404⟩,
  ⟨3601336,3882366⟩,
  ⟨3601295,3882329⟩,
  ⟨3601253,3882291⟩,
  ⟨3601211,3882253⟩,
  ⟨3601170,3882216⟩,
  ⟨3601128,3882178⟩,
  ⟨3601086,3882141⟩,
  ⟨3601044,3882103⟩,
  ⟨3601003,3882065⟩,
  ⟨3600961,3882028⟩,
  ⟨3600919,3881990⟩,
  ⟨3600878,3881952⟩,
  ⟨3600836,3881915⟩,
  ⟨3600794,3881877⟩,
  ⟨3600753,3881839⟩,
  ⟨3600711,3881802⟩,
  ⟨3600669,3881764⟩
]

theorem screenB531900Block12896_12928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12896 screenB531900Boundary12928 screenB531900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12896 screenB531900Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12928_12960 : List CellEndpoint := [
  ⟨3600628,3881727⟩,
  ⟨3600586,3881689⟩,
  ⟨3600544,3881651⟩,
  ⟨3600503,3881614⟩,
  ⟨3600461,3881576⟩,
  ⟨3600419,3881539⟩,
  ⟨3600378,3881501⟩,
  ⟨3600336,3881463⟩,
  ⟨3600294,3881426⟩,
  ⟨3600253,3881388⟩,
  ⟨3600211,3881351⟩,
  ⟨3600169,3881313⟩,
  ⟨3600128,3881275⟩,
  ⟨3600086,3881238⟩,
  ⟨3600044,3881200⟩,
  ⟨3600003,3881163⟩,
  ⟨3599961,3881125⟩,
  ⟨3599919,3881088⟩,
  ⟨3599878,3881050⟩,
  ⟨3599836,3881012⟩,
  ⟨3599794,3880975⟩,
  ⟨3599753,3880937⟩,
  ⟨3599711,3880900⟩,
  ⟨3599670,3880862⟩,
  ⟨3599628,3880825⟩,
  ⟨3599586,3880787⟩,
  ⟨3599545,3880750⟩,
  ⟨3599503,3880712⟩,
  ⟨3599462,3880674⟩,
  ⟨3599420,3880637⟩,
  ⟨3599378,3880599⟩,
  ⟨3599337,3880562⟩
]

theorem screenB531900Block12928_12960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12928 screenB531900Boundary12960 screenB531900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12928 screenB531900Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12960_12992 : List CellEndpoint := [
  ⟨3599295,3880524⟩,
  ⟨3599254,3880487⟩,
  ⟨3599212,3880449⟩,
  ⟨3599170,3880412⟩,
  ⟨3599129,3880374⟩,
  ⟨3599087,3880337⟩,
  ⟨3599046,3880299⟩,
  ⟨3599004,3880262⟩,
  ⟨3598962,3880224⟩,
  ⟨3598921,3880187⟩,
  ⟨3598879,3880149⟩,
  ⟨3598838,3880112⟩,
  ⟨3598796,3880074⟩,
  ⟨3598755,3880037⟩,
  ⟨3598713,3879999⟩,
  ⟨3598671,3879962⟩,
  ⟨3598630,3879924⟩,
  ⟨3598588,3879887⟩,
  ⟨3598547,3879849⟩,
  ⟨3598505,3879812⟩,
  ⟨3598464,3879774⟩,
  ⟨3598422,3879737⟩,
  ⟨3598381,3879699⟩,
  ⟨3598339,3879662⟩,
  ⟨3598298,3879624⟩,
  ⟨3598256,3879587⟩,
  ⟨3598214,3879549⟩,
  ⟨3598173,3879512⟩,
  ⟨3598131,3879474⟩,
  ⟨3598090,3879437⟩,
  ⟨3598048,3879400⟩,
  ⟨3598007,3879362⟩
]

theorem screenB531900Block12960_12992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12960 screenB531900Boundary12992 screenB531900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12960 screenB531900Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12992_13024 : List CellEndpoint := [
  ⟨3597965,3879325⟩,
  ⟨3597924,3879287⟩,
  ⟨3597882,3879250⟩,
  ⟨3597841,3879212⟩,
  ⟨3597799,3879175⟩,
  ⟨3597758,3879137⟩,
  ⟨3597716,3879100⟩,
  ⟨3597675,3879063⟩,
  ⟨3597633,3879025⟩,
  ⟨3597592,3878988⟩,
  ⟨3597550,3878950⟩,
  ⟨3597509,3878913⟩,
  ⟨3597467,3878875⟩,
  ⟨3597426,3878838⟩,
  ⟨3597384,3878801⟩,
  ⟨3597343,3878763⟩,
  ⟨3597301,3878726⟩,
  ⟨3597260,3878688⟩,
  ⟨3597218,3878651⟩,
  ⟨3597177,3878614⟩,
  ⟨3597135,3878576⟩,
  ⟨3597094,3878539⟩,
  ⟨3597053,3878501⟩,
  ⟨3597011,3878464⟩,
  ⟨3596970,3878427⟩,
  ⟨3596928,3878389⟩,
  ⟨3596887,3878352⟩,
  ⟨3596845,3878314⟩,
  ⟨3596804,3878277⟩,
  ⟨3596762,3878240⟩,
  ⟨3596721,3878202⟩,
  ⟨3596679,3878165⟩
]

theorem screenB531900Block12992_13024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12992 screenB531900Boundary13024 screenB531900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 12992 screenB531900Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13024_13056 : List CellEndpoint := [
  ⟨3596638,3878128⟩,
  ⟨3596597,3878090⟩,
  ⟨3596555,3878053⟩,
  ⟨3596514,3878015⟩,
  ⟨3596472,3877978⟩,
  ⟨3596431,3877941⟩,
  ⟨3596389,3877903⟩,
  ⟨3596348,3877866⟩,
  ⟨3596307,3877829⟩,
  ⟨3596265,3877791⟩,
  ⟨3596224,3877754⟩,
  ⟨3596182,3877717⟩,
  ⟨3596141,3877679⟩,
  ⟨3596100,3877642⟩,
  ⟨3596058,3877605⟩,
  ⟨3596017,3877567⟩,
  ⟨3595975,3877530⟩,
  ⟨3595934,3877493⟩,
  ⟨3595893,3877455⟩,
  ⟨3595851,3877418⟩,
  ⟨3595810,3877381⟩,
  ⟨3595768,3877343⟩,
  ⟨3595727,3877306⟩,
  ⟨3595686,3877269⟩,
  ⟨3595644,3877231⟩,
  ⟨3595603,3877194⟩,
  ⟨3595562,3877157⟩,
  ⟨3595520,3877120⟩,
  ⟨3595479,3877082⟩,
  ⟨3595437,3877045⟩,
  ⟨3595396,3877008⟩,
  ⟨3595355,3876970⟩
]

theorem screenB531900Block13024_13056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13024 screenB531900Boundary13056 screenB531900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13024 screenB531900Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13056_13088 : List CellEndpoint := [
  ⟨3595313,3876933⟩,
  ⟨3595272,3876896⟩,
  ⟨3595231,3876859⟩,
  ⟨3595189,3876821⟩,
  ⟨3595148,3876784⟩,
  ⟨3595107,3876747⟩,
  ⟨3595065,3876709⟩,
  ⟨3595024,3876672⟩,
  ⟨3594983,3876635⟩,
  ⟨3594941,3876598⟩,
  ⟨3594900,3876560⟩,
  ⟨3594859,3876523⟩,
  ⟨3594817,3876486⟩,
  ⟨3594776,3876449⟩,
  ⟨3594735,3876411⟩,
  ⟨3594693,3876374⟩,
  ⟨3594652,3876337⟩,
  ⟨3594611,3876300⟩,
  ⟨3594569,3876262⟩,
  ⟨3594528,3876225⟩,
  ⟨3594487,3876188⟩,
  ⟨3594445,3876151⟩,
  ⟨3594404,3876113⟩,
  ⟨3594363,3876076⟩,
  ⟨3594321,3876039⟩,
  ⟨3594280,3876002⟩,
  ⟨3594239,3875965⟩,
  ⟨3594198,3875927⟩,
  ⟨3594156,3875890⟩,
  ⟨3594115,3875853⟩,
  ⟨3594074,3875816⟩,
  ⟨3594032,3875778⟩
]

theorem screenB531900Block13056_13088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13056 screenB531900Boundary13088 screenB531900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13056 screenB531900Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13088_13120 : List CellEndpoint := [
  ⟨3593991,3875741⟩,
  ⟨3593950,3875704⟩,
  ⟨3593909,3875667⟩,
  ⟨3593867,3875630⟩,
  ⟨3593826,3875592⟩,
  ⟨3593785,3875555⟩,
  ⟨3593744,3875518⟩,
  ⟨3593702,3875481⟩,
  ⟨3593661,3875444⟩,
  ⟨3593620,3875407⟩,
  ⟨3593578,3875369⟩,
  ⟨3593537,3875332⟩,
  ⟨3593496,3875295⟩,
  ⟨3593455,3875258⟩,
  ⟨3593413,3875221⟩,
  ⟨3593372,3875183⟩,
  ⟨3593331,3875146⟩,
  ⟨3593290,3875109⟩,
  ⟨3593249,3875072⟩,
  ⟨3593207,3875035⟩,
  ⟨3593166,3874998⟩,
  ⟨3593125,3874961⟩,
  ⟨3593084,3874923⟩,
  ⟨3593042,3874886⟩,
  ⟨3593001,3874849⟩,
  ⟨3592960,3874812⟩,
  ⟨3592919,3874775⟩,
  ⟨3592878,3874738⟩,
  ⟨3592836,3874701⟩,
  ⟨3592795,3874663⟩,
  ⟨3592754,3874626⟩,
  ⟨3592713,3874589⟩
]

theorem screenB531900Block13088_13120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13088 screenB531900Boundary13120 screenB531900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13088 screenB531900Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13120_13152 : List CellEndpoint := [
  ⟨3592672,3874552⟩,
  ⟨3592630,3874515⟩,
  ⟨3592589,3874478⟩,
  ⟨3592548,3874441⟩,
  ⟨3592507,3874404⟩,
  ⟨3592466,3874366⟩,
  ⟨3592424,3874329⟩,
  ⟨3592383,3874292⟩,
  ⟨3592342,3874255⟩,
  ⟨3592301,3874218⟩,
  ⟨3592260,3874181⟩,
  ⟨3592219,3874144⟩,
  ⟨3592177,3874107⟩,
  ⟨3592136,3874070⟩,
  ⟨3592095,3874033⟩,
  ⟨3592054,3873995⟩,
  ⟨3592013,3873958⟩,
  ⟨3591972,3873921⟩,
  ⟨3591930,3873884⟩,
  ⟨3591889,3873847⟩,
  ⟨3591848,3873810⟩,
  ⟨3591807,3873773⟩,
  ⟨3591766,3873736⟩,
  ⟨3591725,3873699⟩,
  ⟨3591684,3873662⟩,
  ⟨3591642,3873625⟩,
  ⟨3591601,3873588⟩,
  ⟨3591560,3873551⟩,
  ⟨3591519,3873513⟩,
  ⟨3591478,3873476⟩,
  ⟨3591437,3873439⟩,
  ⟨3591396,3873402⟩
]

theorem screenB531900Block13120_13152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13120 screenB531900Boundary13152 screenB531900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13120 screenB531900Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13152_13184 : List CellEndpoint := [
  ⟨3591355,3873365⟩,
  ⟨3591313,3873328⟩,
  ⟨3591272,3873291⟩,
  ⟨3591231,3873254⟩,
  ⟨3591190,3873217⟩,
  ⟨3591149,3873180⟩,
  ⟨3591108,3873143⟩,
  ⟨3591067,3873106⟩,
  ⟨3591026,3873069⟩,
  ⟨3590985,3873032⟩,
  ⟨3590943,3872995⟩,
  ⟨3590902,3872958⟩,
  ⟨3590861,3872921⟩,
  ⟨3590820,3872884⟩,
  ⟨3590779,3872847⟩,
  ⟨3590738,3872810⟩,
  ⟨3590697,3872773⟩,
  ⟨3590656,3872736⟩,
  ⟨3590615,3872699⟩,
  ⟨3590574,3872662⟩,
  ⟨3590533,3872625⟩,
  ⟨3590491,3872588⟩,
  ⟨3590450,3872551⟩,
  ⟨3590409,3872514⟩,
  ⟨3590368,3872477⟩,
  ⟨3590327,3872440⟩,
  ⟨3590286,3872403⟩,
  ⟨3590245,3872366⟩,
  ⟨3590204,3872329⟩,
  ⟨3590163,3872292⟩,
  ⟨3590122,3872255⟩,
  ⟨3590081,3872218⟩
]

theorem screenB531900Block13152_13184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13152 screenB531900Boundary13184 screenB531900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13152 screenB531900Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13184_13216 : List CellEndpoint := [
  ⟨3590040,3872181⟩,
  ⟨3589999,3872144⟩,
  ⟨3589958,3872107⟩,
  ⟨3589917,3872070⟩,
  ⟨3589876,3872033⟩,
  ⟨3589835,3871996⟩,
  ⟨3589794,3871959⟩,
  ⟨3589753,3871922⟩,
  ⟨3589712,3871886⟩,
  ⟨3589671,3871849⟩,
  ⟨3589630,3871812⟩,
  ⟨3589589,3871775⟩,
  ⟨3589548,3871738⟩,
  ⟨3589507,3871701⟩,
  ⟨3589465,3871664⟩,
  ⟨3589424,3871627⟩,
  ⟨3589383,3871590⟩,
  ⟨3589342,3871553⟩,
  ⟨3589301,3871516⟩,
  ⟨3589260,3871479⟩,
  ⟨3589219,3871442⟩,
  ⟨3589179,3871405⟩,
  ⟨3589138,3871369⟩,
  ⟨3589097,3871332⟩,
  ⟨3589056,3871295⟩,
  ⟨3589015,3871258⟩,
  ⟨3588974,3871221⟩,
  ⟨3588933,3871184⟩,
  ⟨3588892,3871147⟩,
  ⟨3588851,3871110⟩,
  ⟨3588810,3871073⟩,
  ⟨3588769,3871036⟩
]

theorem screenB531900Block13184_13216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13184 screenB531900Boundary13216 screenB531900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13184 screenB531900Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13216_13248 : List CellEndpoint := [
  ⟨3588728,3871000⟩,
  ⟨3588687,3870963⟩,
  ⟨3588646,3870926⟩,
  ⟨3588605,3870889⟩,
  ⟨3588564,3870852⟩,
  ⟨3588523,3870815⟩,
  ⟨3588482,3870778⟩,
  ⟨3588441,3870741⟩,
  ⟨3588400,3870705⟩,
  ⟨3588359,3870668⟩,
  ⟨3588318,3870631⟩,
  ⟨3588277,3870594⟩,
  ⟨3588236,3870557⟩,
  ⟨3588195,3870520⟩,
  ⟨3588154,3870483⟩,
  ⟨3588114,3870447⟩,
  ⟨3588073,3870410⟩,
  ⟨3588032,3870373⟩,
  ⟨3587991,3870336⟩,
  ⟨3587950,3870299⟩,
  ⟨3587909,3870262⟩,
  ⟨3587868,3870226⟩,
  ⟨3587827,3870189⟩,
  ⟨3587786,3870152⟩,
  ⟨3587745,3870115⟩,
  ⟨3587704,3870078⟩,
  ⟨3587663,3870041⟩,
  ⟨3587623,3870005⟩,
  ⟨3587582,3869968⟩,
  ⟨3587541,3869931⟩,
  ⟨3587500,3869894⟩,
  ⟨3587459,3869857⟩
]

theorem screenB531900Block13216_13248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13216 screenB531900Boundary13248 screenB531900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13216 screenB531900Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13248_13280 : List CellEndpoint := [
  ⟨3587418,3869821⟩,
  ⟨3587377,3869784⟩,
  ⟨3587336,3869747⟩,
  ⟨3587295,3869710⟩,
  ⟨3587255,3869673⟩,
  ⟨3587214,3869637⟩,
  ⟨3587173,3869600⟩,
  ⟨3587132,3869563⟩,
  ⟨3587091,3869526⟩,
  ⟨3587050,3869489⟩,
  ⟨3587009,3869453⟩,
  ⟨3586968,3869416⟩,
  ⟨3586928,3869379⟩,
  ⟨3586887,3869342⟩,
  ⟨3586846,3869305⟩,
  ⟨3586805,3869269⟩,
  ⟨3586764,3869232⟩,
  ⟨3586723,3869195⟩,
  ⟨3586683,3869158⟩,
  ⟨3586642,3869122⟩,
  ⟨3586601,3869085⟩,
  ⟨3586560,3869048⟩,
  ⟨3586519,3869011⟩,
  ⟨3586478,3868975⟩,
  ⟨3586438,3868938⟩,
  ⟨3586397,3868901⟩,
  ⟨3586356,3868864⟩,
  ⟨3586315,3868828⟩,
  ⟨3586274,3868791⟩,
  ⟨3586233,3868754⟩,
  ⟨3586193,3868717⟩,
  ⟨3586152,3868681⟩
]

theorem screenB531900Block13248_13280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13248 screenB531900Boundary13280 screenB531900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13248 screenB531900Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows13280_13312 : List CellEndpoint := [
  ⟨3586111,3868644⟩,
  ⟨3586070,3868607⟩,
  ⟨3586029,3868571⟩,
  ⟨3585989,3868534⟩,
  ⟨3585948,3868497⟩,
  ⟨3585907,3868460⟩,
  ⟨3585866,3868424⟩,
  ⟨3585825,3868387⟩,
  ⟨3585785,3868350⟩,
  ⟨3585744,3868314⟩,
  ⟨3585703,3868277⟩,
  ⟨3585662,3868240⟩,
  ⟨3585622,3868203⟩,
  ⟨3585581,3868167⟩,
  ⟨3585540,3868130⟩,
  ⟨3585499,3868093⟩,
  ⟨3585458,3868057⟩,
  ⟨3585418,3868020⟩,
  ⟨3585377,3867983⟩,
  ⟨3585336,3867947⟩,
  ⟨3585295,3867910⟩,
  ⟨3585255,3867873⟩,
  ⟨3585214,3867837⟩,
  ⟨3585173,3867800⟩,
  ⟨3585132,3867763⟩,
  ⟨3585092,3867727⟩,
  ⟨3585051,3867690⟩,
  ⟨3585010,3867653⟩,
  ⟨3584969,3867617⟩,
  ⟨3584929,3867580⟩,
  ⟨3584888,3867543⟩,
  ⟨3584847,3867507⟩
]

theorem screenB531900Block13280_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13280 screenB531900Boundary13312 screenB531900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 13280 screenB531900Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows12288_12352 : List CellEndpoint := screenB531900Rows12288_12320++screenB531900Rows12320_12352
theorem screenB531900Block12288_12352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary12352 screenB531900Rows12288_12352 :=
  screenB531900Block12288_12320.append screenB531900Block12320_12352

def screenB531900Rows12352_12416 : List CellEndpoint := screenB531900Rows12352_12384++screenB531900Rows12384_12416
theorem screenB531900Block12352_12416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12352 screenB531900Boundary12416 screenB531900Rows12352_12416 :=
  screenB531900Block12352_12384.append screenB531900Block12384_12416

def screenB531900Rows12288_12416 : List CellEndpoint := screenB531900Rows12288_12352++screenB531900Rows12352_12416
theorem screenB531900Block12288_12416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary12416 screenB531900Rows12288_12416 :=
  screenB531900Block12288_12352.append screenB531900Block12352_12416

def screenB531900Rows12416_12480 : List CellEndpoint := screenB531900Rows12416_12448++screenB531900Rows12448_12480
theorem screenB531900Block12416_12480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12416 screenB531900Boundary12480 screenB531900Rows12416_12480 :=
  screenB531900Block12416_12448.append screenB531900Block12448_12480

def screenB531900Rows12480_12544 : List CellEndpoint := screenB531900Rows12480_12512++screenB531900Rows12512_12544
theorem screenB531900Block12480_12544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12480 screenB531900Boundary12544 screenB531900Rows12480_12544 :=
  screenB531900Block12480_12512.append screenB531900Block12512_12544

def screenB531900Rows12416_12544 : List CellEndpoint := screenB531900Rows12416_12480++screenB531900Rows12480_12544
theorem screenB531900Block12416_12544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12416 screenB531900Boundary12544 screenB531900Rows12416_12544 :=
  screenB531900Block12416_12480.append screenB531900Block12480_12544

def screenB531900Rows12288_12544 : List CellEndpoint := screenB531900Rows12288_12416++screenB531900Rows12416_12544
theorem screenB531900Block12288_12544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary12544 screenB531900Rows12288_12544 :=
  screenB531900Block12288_12416.append screenB531900Block12416_12544

def screenB531900Rows12544_12608 : List CellEndpoint := screenB531900Rows12544_12576++screenB531900Rows12576_12608
theorem screenB531900Block12544_12608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12544 screenB531900Boundary12608 screenB531900Rows12544_12608 :=
  screenB531900Block12544_12576.append screenB531900Block12576_12608

def screenB531900Rows12608_12672 : List CellEndpoint := screenB531900Rows12608_12640++screenB531900Rows12640_12672
theorem screenB531900Block12608_12672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12608 screenB531900Boundary12672 screenB531900Rows12608_12672 :=
  screenB531900Block12608_12640.append screenB531900Block12640_12672

def screenB531900Rows12544_12672 : List CellEndpoint := screenB531900Rows12544_12608++screenB531900Rows12608_12672
theorem screenB531900Block12544_12672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12544 screenB531900Boundary12672 screenB531900Rows12544_12672 :=
  screenB531900Block12544_12608.append screenB531900Block12608_12672

def screenB531900Rows12672_12736 : List CellEndpoint := screenB531900Rows12672_12704++screenB531900Rows12704_12736
theorem screenB531900Block12672_12736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12672 screenB531900Boundary12736 screenB531900Rows12672_12736 :=
  screenB531900Block12672_12704.append screenB531900Block12704_12736

def screenB531900Rows12736_12800 : List CellEndpoint := screenB531900Rows12736_12768++screenB531900Rows12768_12800
theorem screenB531900Block12736_12800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12736 screenB531900Boundary12800 screenB531900Rows12736_12800 :=
  screenB531900Block12736_12768.append screenB531900Block12768_12800

def screenB531900Rows12672_12800 : List CellEndpoint := screenB531900Rows12672_12736++screenB531900Rows12736_12800
theorem screenB531900Block12672_12800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12672 screenB531900Boundary12800 screenB531900Rows12672_12800 :=
  screenB531900Block12672_12736.append screenB531900Block12736_12800

def screenB531900Rows12544_12800 : List CellEndpoint := screenB531900Rows12544_12672++screenB531900Rows12672_12800
theorem screenB531900Block12544_12800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12544 screenB531900Boundary12800 screenB531900Rows12544_12800 :=
  screenB531900Block12544_12672.append screenB531900Block12672_12800

def screenB531900Rows12288_12800 : List CellEndpoint := screenB531900Rows12288_12544++screenB531900Rows12544_12800
theorem screenB531900Block12288_12800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary12800 screenB531900Rows12288_12800 :=
  screenB531900Block12288_12544.append screenB531900Block12544_12800

def screenB531900Rows12800_12864 : List CellEndpoint := screenB531900Rows12800_12832++screenB531900Rows12832_12864
theorem screenB531900Block12800_12864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12800 screenB531900Boundary12864 screenB531900Rows12800_12864 :=
  screenB531900Block12800_12832.append screenB531900Block12832_12864

def screenB531900Rows12864_12928 : List CellEndpoint := screenB531900Rows12864_12896++screenB531900Rows12896_12928
theorem screenB531900Block12864_12928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12864 screenB531900Boundary12928 screenB531900Rows12864_12928 :=
  screenB531900Block12864_12896.append screenB531900Block12896_12928

def screenB531900Rows12800_12928 : List CellEndpoint := screenB531900Rows12800_12864++screenB531900Rows12864_12928
theorem screenB531900Block12800_12928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12800 screenB531900Boundary12928 screenB531900Rows12800_12928 :=
  screenB531900Block12800_12864.append screenB531900Block12864_12928

def screenB531900Rows12928_12992 : List CellEndpoint := screenB531900Rows12928_12960++screenB531900Rows12960_12992
theorem screenB531900Block12928_12992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12928 screenB531900Boundary12992 screenB531900Rows12928_12992 :=
  screenB531900Block12928_12960.append screenB531900Block12960_12992

def screenB531900Rows12992_13056 : List CellEndpoint := screenB531900Rows12992_13024++screenB531900Rows13024_13056
theorem screenB531900Block12992_13056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12992 screenB531900Boundary13056 screenB531900Rows12992_13056 :=
  screenB531900Block12992_13024.append screenB531900Block13024_13056

def screenB531900Rows12928_13056 : List CellEndpoint := screenB531900Rows12928_12992++screenB531900Rows12992_13056
theorem screenB531900Block12928_13056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12928 screenB531900Boundary13056 screenB531900Rows12928_13056 :=
  screenB531900Block12928_12992.append screenB531900Block12992_13056

def screenB531900Rows12800_13056 : List CellEndpoint := screenB531900Rows12800_12928++screenB531900Rows12928_13056
theorem screenB531900Block12800_13056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12800 screenB531900Boundary13056 screenB531900Rows12800_13056 :=
  screenB531900Block12800_12928.append screenB531900Block12928_13056

def screenB531900Rows13056_13120 : List CellEndpoint := screenB531900Rows13056_13088++screenB531900Rows13088_13120
theorem screenB531900Block13056_13120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13056 screenB531900Boundary13120 screenB531900Rows13056_13120 :=
  screenB531900Block13056_13088.append screenB531900Block13088_13120

def screenB531900Rows13120_13184 : List CellEndpoint := screenB531900Rows13120_13152++screenB531900Rows13152_13184
theorem screenB531900Block13120_13184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13120 screenB531900Boundary13184 screenB531900Rows13120_13184 :=
  screenB531900Block13120_13152.append screenB531900Block13152_13184

def screenB531900Rows13056_13184 : List CellEndpoint := screenB531900Rows13056_13120++screenB531900Rows13120_13184
theorem screenB531900Block13056_13184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13056 screenB531900Boundary13184 screenB531900Rows13056_13184 :=
  screenB531900Block13056_13120.append screenB531900Block13120_13184

def screenB531900Rows13184_13248 : List CellEndpoint := screenB531900Rows13184_13216++screenB531900Rows13216_13248
theorem screenB531900Block13184_13248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13184 screenB531900Boundary13248 screenB531900Rows13184_13248 :=
  screenB531900Block13184_13216.append screenB531900Block13216_13248

def screenB531900Rows13248_13312 : List CellEndpoint := screenB531900Rows13248_13280++screenB531900Rows13280_13312
theorem screenB531900Block13248_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13248 screenB531900Boundary13312 screenB531900Rows13248_13312 :=
  screenB531900Block13248_13280.append screenB531900Block13280_13312

def screenB531900Rows13184_13312 : List CellEndpoint := screenB531900Rows13184_13248++screenB531900Rows13248_13312
theorem screenB531900Block13184_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13184 screenB531900Boundary13312 screenB531900Rows13184_13312 :=
  screenB531900Block13184_13248.append screenB531900Block13248_13312

def screenB531900Rows13056_13312 : List CellEndpoint := screenB531900Rows13056_13184++screenB531900Rows13184_13312
theorem screenB531900Block13056_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary13056 screenB531900Boundary13312 screenB531900Rows13056_13312 :=
  screenB531900Block13056_13184.append screenB531900Block13184_13312

def screenB531900Rows12800_13312 : List CellEndpoint := screenB531900Rows12800_13056++screenB531900Rows13056_13312
theorem screenB531900Block12800_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12800 screenB531900Boundary13312 screenB531900Rows12800_13312 :=
  screenB531900Block12800_13056.append screenB531900Block13056_13312

def screenB531900Rows12288_13312 : List CellEndpoint := screenB531900Rows12288_12800++screenB531900Rows12800_13312
theorem screenB531900Block12288_13312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary13312 screenB531900Rows12288_13312 :=
  screenB531900Block12288_12800.append screenB531900Block12800_13312

end V8.RealModel.ScreenGrid
