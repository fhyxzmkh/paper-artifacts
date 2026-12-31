import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows07680_07712 : List CellEndpoint := [
  ⟨3783974,4049343⟩,
  ⟨3783909,4049282⟩,
  ⟨3783844,4049221⟩,
  ⟨3783779,4049160⟩,
  ⟨3783714,4049099⟩,
  ⟨3783649,4049038⟩,
  ⟨3783584,4048977⟩,
  ⟨3783519,4048916⟩,
  ⟨3783454,4048855⟩,
  ⟨3783389,4048795⟩,
  ⟨3783324,4048734⟩,
  ⟨3783259,4048673⟩,
  ⟨3783194,4048612⟩,
  ⟨3783129,4048551⟩,
  ⟨3783064,4048490⟩,
  ⟨3782999,4048429⟩,
  ⟨3782934,4048369⟩,
  ⟨3782869,4048308⟩,
  ⟨3782804,4048247⟩,
  ⟨3782739,4048186⟩,
  ⟨3782674,4048125⟩,
  ⟨3782609,4048064⟩,
  ⟨3782545,4048004⟩,
  ⟨3782480,4047943⟩,
  ⟨3782415,4047882⟩,
  ⟨3782350,4047821⟩,
  ⟨3782285,4047761⟩,
  ⟨3782220,4047700⟩,
  ⟨3782155,4047639⟩,
  ⟨3782090,4047578⟩,
  ⟨3782026,4047518⟩,
  ⟨3781961,4047457⟩
]

theorem screenA387000Block07680_07712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07680 screenA387000Boundary07712 screenA387000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7680 screenA387000Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07712_07744 : List CellEndpoint := [
  ⟨3781896,4047396⟩,
  ⟨3781831,4047335⟩,
  ⟨3781766,4047275⟩,
  ⟨3781701,4047214⟩,
  ⟨3781637,4047153⟩,
  ⟨3781572,4047093⟩,
  ⟨3781507,4047032⟩,
  ⟨3781442,4046971⟩,
  ⟨3781377,4046911⟩,
  ⟨3781313,4046850⟩,
  ⟨3781248,4046789⟩,
  ⟨3781183,4046729⟩,
  ⟨3781118,4046668⟩,
  ⟨3781054,4046607⟩,
  ⟨3780989,4046547⟩,
  ⟨3780924,4046486⟩,
  ⟨3780859,4046425⟩,
  ⟨3780795,4046365⟩,
  ⟨3780730,4046304⟩,
  ⟨3780665,4046244⟩,
  ⟨3780601,4046183⟩,
  ⟨3780536,4046122⟩,
  ⟨3780471,4046062⟩,
  ⟨3780407,4046001⟩,
  ⟨3780342,4045941⟩,
  ⟨3780277,4045880⟩,
  ⟨3780213,4045820⟩,
  ⟨3780148,4045759⟩,
  ⟨3780083,4045699⟩,
  ⟨3780019,4045638⟩,
  ⟨3779954,4045578⟩,
  ⟨3779889,4045517⟩
]

theorem screenA387000Block07712_07744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07712 screenA387000Boundary07744 screenA387000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7712 screenA387000Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07744_07776 : List CellEndpoint := [
  ⟨3779825,4045457⟩,
  ⟨3779760,4045396⟩,
  ⟨3779696,4045336⟩,
  ⟨3779631,4045275⟩,
  ⟨3779567,4045215⟩,
  ⟨3779502,4045154⟩,
  ⟨3779437,4045094⟩,
  ⟨3779373,4045033⟩,
  ⟨3779308,4044973⟩,
  ⟨3779244,4044912⟩,
  ⟨3779179,4044852⟩,
  ⟨3779115,4044792⟩,
  ⟨3779050,4044731⟩,
  ⟨3778986,4044671⟩,
  ⟨3778921,4044610⟩,
  ⟨3778857,4044550⟩,
  ⟨3778792,4044489⟩,
  ⟨3778728,4044429⟩,
  ⟨3778663,4044369⟩,
  ⟨3778599,4044308⟩,
  ⟨3778534,4044248⟩,
  ⟨3778470,4044188⟩,
  ⟨3778405,4044127⟩,
  ⟨3778341,4044067⟩,
  ⟨3778276,4044007⟩,
  ⟨3778212,4043946⟩,
  ⟨3778148,4043886⟩,
  ⟨3778083,4043826⟩,
  ⟨3778019,4043765⟩,
  ⟨3777954,4043705⟩,
  ⟨3777890,4043645⟩,
  ⟨3777826,4043584⟩
]

theorem screenA387000Block07744_07776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07744 screenA387000Boundary07776 screenA387000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7744 screenA387000Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07776_07808 : List CellEndpoint := [
  ⟨3777761,4043524⟩,
  ⟨3777697,4043464⟩,
  ⟨3777632,4043404⟩,
  ⟨3777568,4043343⟩,
  ⟨3777504,4043283⟩,
  ⟨3777439,4043223⟩,
  ⟨3777375,4043163⟩,
  ⟨3777311,4043102⟩,
  ⟨3777246,4043042⟩,
  ⟨3777182,4042982⟩,
  ⟨3777118,4042922⟩,
  ⟨3777054,4042862⟩,
  ⟨3776989,4042801⟩,
  ⟨3776925,4042741⟩,
  ⟨3776861,4042681⟩,
  ⟨3776796,4042621⟩,
  ⟨3776732,4042561⟩,
  ⟨3776668,4042501⟩,
  ⟨3776604,4042440⟩,
  ⟨3776539,4042380⟩,
  ⟨3776475,4042320⟩,
  ⟨3776411,4042260⟩,
  ⟨3776347,4042200⟩,
  ⟨3776282,4042140⟩,
  ⟨3776218,4042080⟩,
  ⟨3776154,4042019⟩,
  ⟨3776090,4041959⟩,
  ⟨3776026,4041899⟩,
  ⟨3775961,4041839⟩,
  ⟨3775897,4041779⟩,
  ⟨3775833,4041719⟩,
  ⟨3775769,4041659⟩
]

theorem screenA387000Block07776_07808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07776 screenA387000Boundary07808 screenA387000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7776 screenA387000Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07808_07840 : List CellEndpoint := [
  ⟨3775705,4041599⟩,
  ⟨3775641,4041539⟩,
  ⟨3775576,4041479⟩,
  ⟨3775512,4041419⟩,
  ⟨3775448,4041359⟩,
  ⟨3775384,4041299⟩,
  ⟨3775320,4041239⟩,
  ⟨3775256,4041179⟩,
  ⟨3775192,4041119⟩,
  ⟨3775128,4041059⟩,
  ⟨3775064,4040999⟩,
  ⟨3775000,4040939⟩,
  ⟨3774935,4040879⟩,
  ⟨3774871,4040819⟩,
  ⟨3774807,4040759⟩,
  ⟨3774743,4040699⟩,
  ⟨3774679,4040639⟩,
  ⟨3774615,4040579⟩,
  ⟨3774551,4040519⟩,
  ⟨3774487,4040459⟩,
  ⟨3774423,4040399⟩,
  ⟨3774359,4040339⟩,
  ⟨3774295,4040279⟩,
  ⟨3774231,4040219⟩,
  ⟨3774167,4040160⟩,
  ⟨3774103,4040100⟩,
  ⟨3774039,4040040⟩,
  ⟨3773975,4039980⟩,
  ⟨3773911,4039920⟩,
  ⟨3773847,4039860⟩,
  ⟨3773783,4039800⟩,
  ⟨3773720,4039741⟩
]

theorem screenA387000Block07808_07840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07808 screenA387000Boundary07840 screenA387000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7808 screenA387000Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07840_07872 : List CellEndpoint := [
  ⟨3773656,4039681⟩,
  ⟨3773592,4039621⟩,
  ⟨3773528,4039561⟩,
  ⟨3773464,4039501⟩,
  ⟨3773400,4039441⟩,
  ⟨3773336,4039382⟩,
  ⟨3773272,4039322⟩,
  ⟨3773208,4039262⟩,
  ⟨3773144,4039202⟩,
  ⟨3773081,4039142⟩,
  ⟨3773017,4039083⟩,
  ⟨3772953,4039023⟩,
  ⟨3772889,4038963⟩,
  ⟨3772825,4038903⟩,
  ⟨3772761,4038844⟩,
  ⟨3772697,4038784⟩,
  ⟨3772634,4038724⟩,
  ⟨3772570,4038665⟩,
  ⟨3772506,4038605⟩,
  ⟨3772442,4038545⟩,
  ⟨3772378,4038485⟩,
  ⟨3772315,4038426⟩,
  ⟨3772251,4038366⟩,
  ⟨3772187,4038306⟩,
  ⟨3772123,4038247⟩,
  ⟨3772060,4038187⟩,
  ⟨3771996,4038127⟩,
  ⟨3771932,4038068⟩,
  ⟨3771868,4038008⟩,
  ⟨3771805,4037948⟩,
  ⟨3771741,4037889⟩,
  ⟨3771677,4037829⟩
]

theorem screenA387000Block07840_07872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07840 screenA387000Boundary07872 screenA387000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7840 screenA387000Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07872_07904 : List CellEndpoint := [
  ⟨3771613,4037769⟩,
  ⟨3771550,4037710⟩,
  ⟨3771486,4037650⟩,
  ⟨3771422,4037591⟩,
  ⟨3771359,4037531⟩,
  ⟨3771295,4037471⟩,
  ⟨3771231,4037412⟩,
  ⟨3771168,4037352⟩,
  ⟨3771104,4037293⟩,
  ⟨3771040,4037233⟩,
  ⟨3770977,4037174⟩,
  ⟨3770913,4037114⟩,
  ⟨3770849,4037055⟩,
  ⟨3770786,4036995⟩,
  ⟨3770722,4036936⟩,
  ⟨3770659,4036876⟩,
  ⟨3770595,4036816⟩,
  ⟨3770531,4036757⟩,
  ⟨3770468,4036697⟩,
  ⟨3770404,4036638⟩,
  ⟨3770341,4036579⟩,
  ⟨3770277,4036519⟩,
  ⟨3770214,4036460⟩,
  ⟨3770150,4036400⟩,
  ⟨3770086,4036341⟩,
  ⟨3770023,4036281⟩,
  ⟨3769959,4036222⟩,
  ⟨3769896,4036162⟩,
  ⟨3769832,4036103⟩,
  ⟨3769769,4036043⟩,
  ⟨3769705,4035984⟩,
  ⟨3769642,4035925⟩
]

theorem screenA387000Block07872_07904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07872 screenA387000Boundary07904 screenA387000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7872 screenA387000Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07904_07936 : List CellEndpoint := [
  ⟨3769578,4035865⟩,
  ⟨3769515,4035806⟩,
  ⟨3769451,4035746⟩,
  ⟨3769388,4035687⟩,
  ⟨3769324,4035628⟩,
  ⟨3769261,4035568⟩,
  ⟨3769198,4035509⟩,
  ⟨3769134,4035450⟩,
  ⟨3769071,4035390⟩,
  ⟨3769007,4035331⟩,
  ⟨3768944,4035272⟩,
  ⟨3768880,4035212⟩,
  ⟨3768817,4035153⟩,
  ⟨3768754,4035094⟩,
  ⟨3768690,4035034⟩,
  ⟨3768627,4034975⟩,
  ⟨3768563,4034916⟩,
  ⟨3768500,4034856⟩,
  ⟨3768437,4034797⟩,
  ⟨3768373,4034738⟩,
  ⟨3768310,4034679⟩,
  ⟨3768247,4034619⟩,
  ⟨3768183,4034560⟩,
  ⟨3768120,4034501⟩,
  ⟨3768057,4034442⟩,
  ⟨3767993,4034382⟩,
  ⟨3767930,4034323⟩,
  ⟨3767867,4034264⟩,
  ⟨3767803,4034205⟩,
  ⟨3767740,4034145⟩,
  ⟨3767677,4034086⟩,
  ⟨3767614,4034027⟩
]

theorem screenA387000Block07904_07936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07904 screenA387000Boundary07936 screenA387000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7904 screenA387000Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07936_07968 : List CellEndpoint := [
  ⟨3767550,4033968⟩,
  ⟨3767487,4033909⟩,
  ⟨3767424,4033849⟩,
  ⟨3767361,4033790⟩,
  ⟨3767297,4033731⟩,
  ⟨3767234,4033672⟩,
  ⟨3767171,4033613⟩,
  ⟨3767108,4033554⟩,
  ⟨3767044,4033495⟩,
  ⟨3766981,4033435⟩,
  ⟨3766918,4033376⟩,
  ⟨3766855,4033317⟩,
  ⟨3766792,4033258⟩,
  ⟨3766728,4033199⟩,
  ⟨3766665,4033140⟩,
  ⟨3766602,4033081⟩,
  ⟨3766539,4033022⟩,
  ⟨3766476,4032963⟩,
  ⟨3766413,4032904⟩,
  ⟨3766350,4032844⟩,
  ⟨3766286,4032785⟩,
  ⟨3766223,4032726⟩,
  ⟨3766160,4032667⟩,
  ⟨3766097,4032608⟩,
  ⟨3766034,4032549⟩,
  ⟨3765971,4032490⟩,
  ⟨3765908,4032431⟩,
  ⟨3765845,4032372⟩,
  ⟨3765782,4032313⟩,
  ⟨3765719,4032254⟩,
  ⟨3765655,4032195⟩,
  ⟨3765592,4032136⟩
]

theorem screenA387000Block07936_07968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07936 screenA387000Boundary07968 screenA387000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7936 screenA387000Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07968_08000 : List CellEndpoint := [
  ⟨3765529,4032077⟩,
  ⟨3765466,4032018⟩,
  ⟨3765403,4031959⟩,
  ⟨3765340,4031900⟩,
  ⟨3765277,4031841⟩,
  ⟨3765214,4031782⟩,
  ⟨3765151,4031724⟩,
  ⟨3765088,4031665⟩,
  ⟨3765025,4031606⟩,
  ⟨3764962,4031547⟩,
  ⟨3764899,4031488⟩,
  ⟨3764836,4031429⟩,
  ⟨3764773,4031370⟩,
  ⟨3764710,4031311⟩,
  ⟨3764647,4031252⟩,
  ⟨3764584,4031193⟩,
  ⟨3764521,4031135⟩,
  ⟨3764458,4031076⟩,
  ⟨3764396,4031017⟩,
  ⟨3764333,4030958⟩,
  ⟨3764270,4030899⟩,
  ⟨3764207,4030840⟩,
  ⟨3764144,4030781⟩,
  ⟨3764081,4030723⟩,
  ⟨3764018,4030664⟩,
  ⟨3763955,4030605⟩,
  ⟨3763892,4030546⟩,
  ⟨3763829,4030487⟩,
  ⟨3763767,4030429⟩,
  ⟨3763704,4030370⟩,
  ⟨3763641,4030311⟩,
  ⟨3763578,4030252⟩
]

theorem screenA387000Block07968_08000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07968 screenA387000Boundary08000 screenA387000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7968 screenA387000Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08000_08032 : List CellEndpoint := [
  ⟨3763515,4030193⟩,
  ⟨3763452,4030135⟩,
  ⟨3763389,4030076⟩,
  ⟨3763327,4030017⟩,
  ⟨3763264,4029958⟩,
  ⟨3763201,4029900⟩,
  ⟨3763138,4029841⟩,
  ⟨3763075,4029782⟩,
  ⟨3763013,4029724⟩,
  ⟨3762950,4029665⟩,
  ⟨3762887,4029606⟩,
  ⟨3762824,4029547⟩,
  ⟨3762762,4029489⟩,
  ⟨3762699,4029430⟩,
  ⟨3762636,4029371⟩,
  ⟨3762573,4029313⟩,
  ⟨3762511,4029254⟩,
  ⟨3762448,4029195⟩,
  ⟨3762385,4029137⟩,
  ⟨3762322,4029078⟩,
  ⟨3762260,4029020⟩,
  ⟨3762197,4028961⟩,
  ⟨3762134,4028902⟩,
  ⟨3762072,4028844⟩,
  ⟨3762009,4028785⟩,
  ⟨3761946,4028726⟩,
  ⟨3761884,4028668⟩,
  ⟨3761821,4028609⟩,
  ⟨3761758,4028551⟩,
  ⟨3761696,4028492⟩,
  ⟨3761633,4028434⟩,
  ⟨3761570,4028375⟩
]

theorem screenA387000Block08000_08032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08000 screenA387000Boundary08032 screenA387000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8000 screenA387000Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08032_08064 : List CellEndpoint := [
  ⟨3761508,4028316⟩,
  ⟨3761445,4028258⟩,
  ⟨3761383,4028199⟩,
  ⟨3761320,4028141⟩,
  ⟨3761257,4028082⟩,
  ⟨3761195,4028024⟩,
  ⟨3761132,4027965⟩,
  ⟨3761070,4027907⟩,
  ⟨3761007,4027848⟩,
  ⟨3760944,4027790⟩,
  ⟨3760882,4027731⟩,
  ⟨3760819,4027673⟩,
  ⟨3760757,4027614⟩,
  ⟨3760694,4027556⟩,
  ⟨3760632,4027497⟩,
  ⟨3760569,4027439⟩,
  ⟨3760507,4027380⟩,
  ⟨3760444,4027322⟩,
  ⟨3760382,4027264⟩,
  ⟨3760319,4027205⟩,
  ⟨3760257,4027147⟩,
  ⟨3760194,4027088⟩,
  ⟨3760132,4027030⟩,
  ⟨3760069,4026971⟩,
  ⟨3760007,4026913⟩,
  ⟨3759944,4026855⟩,
  ⟨3759882,4026796⟩,
  ⟨3759819,4026738⟩,
  ⟨3759757,4026679⟩,
  ⟨3759695,4026621⟩,
  ⟨3759632,4026563⟩,
  ⟨3759570,4026504⟩
]

theorem screenA387000Block08032_08064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08032 screenA387000Boundary08064 screenA387000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8032 screenA387000Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08064_08096 : List CellEndpoint := [
  ⟨3759507,4026446⟩,
  ⟨3759445,4026388⟩,
  ⟨3759382,4026329⟩,
  ⟨3759320,4026271⟩,
  ⟨3759258,4026213⟩,
  ⟨3759195,4026154⟩,
  ⟨3759133,4026096⟩,
  ⟨3759071,4026038⟩,
  ⟨3759008,4025979⟩,
  ⟨3758946,4025921⟩,
  ⟨3758884,4025863⟩,
  ⟨3758821,4025805⟩,
  ⟨3758759,4025746⟩,
  ⟨3758697,4025688⟩,
  ⟨3758634,4025630⟩,
  ⟨3758572,4025572⟩,
  ⟨3758510,4025513⟩,
  ⟨3758447,4025455⟩,
  ⟨3758385,4025397⟩,
  ⟨3758323,4025339⟩,
  ⟨3758260,4025280⟩,
  ⟨3758198,4025222⟩,
  ⟨3758136,4025164⟩,
  ⟨3758074,4025106⟩,
  ⟨3758011,4025048⟩,
  ⟨3757949,4024989⟩,
  ⟨3757887,4024931⟩,
  ⟨3757825,4024873⟩,
  ⟨3757762,4024815⟩,
  ⟨3757700,4024757⟩,
  ⟨3757638,4024699⟩,
  ⟨3757576,4024640⟩
]

theorem screenA387000Block08064_08096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08064 screenA387000Boundary08096 screenA387000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8064 screenA387000Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08096_08128 : List CellEndpoint := [
  ⟨3757513,4024582⟩,
  ⟨3757451,4024524⟩,
  ⟨3757389,4024466⟩,
  ⟨3757327,4024408⟩,
  ⟨3757265,4024350⟩,
  ⟨3757203,4024292⟩,
  ⟨3757140,4024234⟩,
  ⟨3757078,4024175⟩,
  ⟨3757016,4024117⟩,
  ⟨3756954,4024059⟩,
  ⟨3756892,4024001⟩,
  ⟨3756830,4023943⟩,
  ⟨3756768,4023885⟩,
  ⟨3756705,4023827⟩,
  ⟨3756643,4023769⟩,
  ⟨3756581,4023711⟩,
  ⟨3756519,4023653⟩,
  ⟨3756457,4023595⟩,
  ⟨3756395,4023537⟩,
  ⟨3756333,4023479⟩,
  ⟨3756271,4023421⟩,
  ⟨3756209,4023363⟩,
  ⟨3756147,4023305⟩,
  ⟨3756085,4023247⟩,
  ⟨3756022,4023189⟩,
  ⟨3755960,4023131⟩,
  ⟨3755898,4023073⟩,
  ⟨3755836,4023015⟩,
  ⟨3755774,4022957⟩,
  ⟨3755712,4022899⟩,
  ⟨3755650,4022841⟩,
  ⟨3755588,4022783⟩
]

theorem screenA387000Block08096_08128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08096 screenA387000Boundary08128 screenA387000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8096 screenA387000Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08128_08160 : List CellEndpoint := [
  ⟨3755526,4022725⟩,
  ⟨3755464,4022667⟩,
  ⟨3755402,4022609⟩,
  ⟨3755340,4022551⟩,
  ⟨3755278,4022493⟩,
  ⟨3755216,4022436⟩,
  ⟨3755154,4022378⟩,
  ⟨3755092,4022320⟩,
  ⟨3755031,4022262⟩,
  ⟨3754969,4022204⟩,
  ⟨3754907,4022146⟩,
  ⟨3754845,4022088⟩,
  ⟨3754783,4022030⟩,
  ⟨3754721,4021973⟩,
  ⟨3754659,4021915⟩,
  ⟨3754597,4021857⟩,
  ⟨3754535,4021799⟩,
  ⟨3754473,4021741⟩,
  ⟨3754411,4021683⟩,
  ⟨3754350,4021626⟩,
  ⟨3754288,4021568⟩,
  ⟨3754226,4021510⟩,
  ⟨3754164,4021452⟩,
  ⟨3754102,4021394⟩,
  ⟨3754040,4021337⟩,
  ⟨3753978,4021279⟩,
  ⟨3753917,4021221⟩,
  ⟨3753855,4021163⟩,
  ⟨3753793,4021105⟩,
  ⟨3753731,4021048⟩,
  ⟨3753669,4020990⟩,
  ⟨3753608,4020932⟩
]

theorem screenA387000Block08128_08160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08128 screenA387000Boundary08160 screenA387000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8128 screenA387000Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08160_08192 : List CellEndpoint := [
  ⟨3753546,4020874⟩,
  ⟨3753484,4020817⟩,
  ⟨3753422,4020759⟩,
  ⟨3753361,4020701⟩,
  ⟨3753299,4020644⟩,
  ⟨3753237,4020586⟩,
  ⟨3753175,4020528⟩,
  ⟨3753114,4020471⟩,
  ⟨3753052,4020413⟩,
  ⟨3752990,4020355⟩,
  ⟨3752928,4020297⟩,
  ⟨3752867,4020240⟩,
  ⟨3752805,4020182⟩,
  ⟨3752743,4020125⟩,
  ⟨3752682,4020067⟩,
  ⟨3752620,4020009⟩,
  ⟨3752558,4019952⟩,
  ⟨3752496,4019894⟩,
  ⟨3752435,4019836⟩,
  ⟨3752373,4019779⟩,
  ⟨3752311,4019721⟩,
  ⟨3752250,4019664⟩,
  ⟨3752188,4019606⟩,
  ⟨3752127,4019548⟩,
  ⟨3752065,4019491⟩,
  ⟨3752003,4019433⟩,
  ⟨3751942,4019376⟩,
  ⟨3751880,4019318⟩,
  ⟨3751818,4019260⟩,
  ⟨3751757,4019203⟩,
  ⟨3751695,4019145⟩,
  ⟨3751634,4019088⟩
]

theorem screenA387000Block08160_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08160 screenA387000Boundary08192 screenA387000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8160 screenA387000Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07680_07744 : List CellEndpoint := screenA387000Rows07680_07712++screenA387000Rows07712_07744
theorem screenA387000Block07680_07744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07680 screenA387000Boundary07744 screenA387000Rows07680_07744 :=
  screenA387000Block07680_07712.append screenA387000Block07712_07744

def screenA387000Rows07744_07808 : List CellEndpoint := screenA387000Rows07744_07776++screenA387000Rows07776_07808
theorem screenA387000Block07744_07808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07744 screenA387000Boundary07808 screenA387000Rows07744_07808 :=
  screenA387000Block07744_07776.append screenA387000Block07776_07808

def screenA387000Rows07680_07808 : List CellEndpoint := screenA387000Rows07680_07744++screenA387000Rows07744_07808
theorem screenA387000Block07680_07808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07680 screenA387000Boundary07808 screenA387000Rows07680_07808 :=
  screenA387000Block07680_07744.append screenA387000Block07744_07808

def screenA387000Rows07808_07872 : List CellEndpoint := screenA387000Rows07808_07840++screenA387000Rows07840_07872
theorem screenA387000Block07808_07872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07808 screenA387000Boundary07872 screenA387000Rows07808_07872 :=
  screenA387000Block07808_07840.append screenA387000Block07840_07872

def screenA387000Rows07872_07936 : List CellEndpoint := screenA387000Rows07872_07904++screenA387000Rows07904_07936
theorem screenA387000Block07872_07936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07872 screenA387000Boundary07936 screenA387000Rows07872_07936 :=
  screenA387000Block07872_07904.append screenA387000Block07904_07936

def screenA387000Rows07808_07936 : List CellEndpoint := screenA387000Rows07808_07872++screenA387000Rows07872_07936
theorem screenA387000Block07808_07936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07808 screenA387000Boundary07936 screenA387000Rows07808_07936 :=
  screenA387000Block07808_07872.append screenA387000Block07872_07936

def screenA387000Rows07680_07936 : List CellEndpoint := screenA387000Rows07680_07808++screenA387000Rows07808_07936
theorem screenA387000Block07680_07936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07680 screenA387000Boundary07936 screenA387000Rows07680_07936 :=
  screenA387000Block07680_07808.append screenA387000Block07808_07936

def screenA387000Rows07936_08000 : List CellEndpoint := screenA387000Rows07936_07968++screenA387000Rows07968_08000
theorem screenA387000Block07936_08000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07936 screenA387000Boundary08000 screenA387000Rows07936_08000 :=
  screenA387000Block07936_07968.append screenA387000Block07968_08000

def screenA387000Rows08000_08064 : List CellEndpoint := screenA387000Rows08000_08032++screenA387000Rows08032_08064
theorem screenA387000Block08000_08064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08000 screenA387000Boundary08064 screenA387000Rows08000_08064 :=
  screenA387000Block08000_08032.append screenA387000Block08032_08064

def screenA387000Rows07936_08064 : List CellEndpoint := screenA387000Rows07936_08000++screenA387000Rows08000_08064
theorem screenA387000Block07936_08064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07936 screenA387000Boundary08064 screenA387000Rows07936_08064 :=
  screenA387000Block07936_08000.append screenA387000Block08000_08064

def screenA387000Rows08064_08128 : List CellEndpoint := screenA387000Rows08064_08096++screenA387000Rows08096_08128
theorem screenA387000Block08064_08128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08064 screenA387000Boundary08128 screenA387000Rows08064_08128 :=
  screenA387000Block08064_08096.append screenA387000Block08096_08128

def screenA387000Rows08128_08192 : List CellEndpoint := screenA387000Rows08128_08160++screenA387000Rows08160_08192
theorem screenA387000Block08128_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08128 screenA387000Boundary08192 screenA387000Rows08128_08192 :=
  screenA387000Block08128_08160.append screenA387000Block08160_08192

def screenA387000Rows08064_08192 : List CellEndpoint := screenA387000Rows08064_08128++screenA387000Rows08128_08192
theorem screenA387000Block08064_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08064 screenA387000Boundary08192 screenA387000Rows08064_08192 :=
  screenA387000Block08064_08128.append screenA387000Block08128_08192

def screenA387000Rows07936_08192 : List CellEndpoint := screenA387000Rows07936_08064++screenA387000Rows08064_08192
theorem screenA387000Block07936_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07936 screenA387000Boundary08192 screenA387000Rows07936_08192 :=
  screenA387000Block07936_08064.append screenA387000Block08064_08192

def screenA387000Rows07680_08192 : List CellEndpoint := screenA387000Rows07680_07936++screenA387000Rows07936_08192
theorem screenA387000Block07680_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07680 screenA387000Boundary08192 screenA387000Rows07680_08192 :=
  screenA387000Block07680_07936.append screenA387000Block07936_08192

end V8.RealModel.ScreenGrid
