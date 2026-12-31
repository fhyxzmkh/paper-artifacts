import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows08704_08736 : List CellEndpoint := [
  ⟨3778626,4044483⟩,
  ⟨3778569,4044429⟩,
  ⟨3778511,4044376⟩,
  ⟨3778453,4044322⟩,
  ⟨3778396,4044268⟩,
  ⟨3778338,4044214⟩,
  ⟨3778281,4044160⟩,
  ⟨3778223,4044107⟩,
  ⟨3778165,4044053⟩,
  ⟨3778108,4043999⟩,
  ⟨3778050,4043945⟩,
  ⟨3777993,4043891⟩,
  ⟨3777935,4043838⟩,
  ⟨3777877,4043784⟩,
  ⟨3777820,4043730⟩,
  ⟨3777762,4043676⟩,
  ⟨3777705,4043623⟩,
  ⟨3777647,4043569⟩,
  ⟨3777590,4043515⟩,
  ⟨3777532,4043461⟩,
  ⟨3777475,4043408⟩,
  ⟨3777417,4043354⟩,
  ⟨3777360,4043300⟩,
  ⟨3777302,4043247⟩,
  ⟨3777245,4043193⟩,
  ⟨3777187,4043139⟩,
  ⟨3777130,4043085⟩,
  ⟨3777072,4043032⟩,
  ⟨3777015,4042978⟩,
  ⟨3776957,4042924⟩,
  ⟨3776900,4042871⟩,
  ⟨3776842,4042817⟩
]

theorem screenA482200Block08704_08736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08704 screenA482200Boundary08736 screenA482200Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8704 screenA482200Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08736_08768 : List CellEndpoint := [
  ⟨3776785,4042763⟩,
  ⟨3776727,4042710⟩,
  ⟨3776670,4042656⟩,
  ⟨3776612,4042602⟩,
  ⟨3776555,4042549⟩,
  ⟨3776498,4042495⟩,
  ⟨3776440,4042441⟩,
  ⟨3776383,4042388⟩,
  ⟨3776325,4042334⟩,
  ⟨3776268,4042281⟩,
  ⟨3776211,4042227⟩,
  ⟨3776153,4042173⟩,
  ⟨3776096,4042120⟩,
  ⟨3776038,4042066⟩,
  ⟨3775981,4042013⟩,
  ⟨3775924,4041959⟩,
  ⟨3775866,4041905⟩,
  ⟨3775809,4041852⟩,
  ⟨3775752,4041798⟩,
  ⟨3775694,4041745⟩,
  ⟨3775637,4041691⟩,
  ⟨3775580,4041638⟩,
  ⟨3775522,4041584⟩,
  ⟨3775465,4041531⟩,
  ⟨3775408,4041477⟩,
  ⟨3775350,4041424⟩,
  ⟨3775293,4041370⟩,
  ⟨3775236,4041317⟩,
  ⟨3775178,4041263⟩,
  ⟨3775121,4041210⟩,
  ⟨3775064,4041156⟩,
  ⟨3775006,4041103⟩
]

theorem screenA482200Block08736_08768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08736 screenA482200Boundary08768 screenA482200Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8736 screenA482200Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08768_08800 : List CellEndpoint := [
  ⟨3774949,4041049⟩,
  ⟨3774892,4040996⟩,
  ⟨3774835,4040942⟩,
  ⟨3774777,4040889⟩,
  ⟨3774720,4040835⟩,
  ⟨3774663,4040782⟩,
  ⟨3774606,4040728⟩,
  ⟨3774548,4040675⟩,
  ⟨3774491,4040621⟩,
  ⟨3774434,4040568⟩,
  ⟨3774377,4040514⟩,
  ⟨3774319,4040461⟩,
  ⟨3774262,4040408⟩,
  ⟨3774205,4040354⟩,
  ⟨3774148,4040301⟩,
  ⟨3774091,4040247⟩,
  ⟨3774033,4040194⟩,
  ⟨3773976,4040141⟩,
  ⟨3773919,4040087⟩,
  ⟨3773862,4040034⟩,
  ⟨3773805,4039980⟩,
  ⟨3773747,4039927⟩,
  ⟨3773690,4039874⟩,
  ⟨3773633,4039820⟩,
  ⟨3773576,4039767⟩,
  ⟨3773519,4039714⟩,
  ⟨3773462,4039660⟩,
  ⟨3773405,4039607⟩,
  ⟨3773347,4039554⟩,
  ⟨3773290,4039500⟩,
  ⟨3773233,4039447⟩,
  ⟨3773176,4039394⟩
]

theorem screenA482200Block08768_08800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08768 screenA482200Boundary08800 screenA482200Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8768 screenA482200Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08800_08832 : List CellEndpoint := [
  ⟨3773119,4039340⟩,
  ⟨3773062,4039287⟩,
  ⟨3773005,4039234⟩,
  ⟨3772948,4039180⟩,
  ⟨3772891,4039127⟩,
  ⟨3772834,4039074⟩,
  ⟨3772776,4039021⟩,
  ⟨3772719,4038967⟩,
  ⟨3772662,4038914⟩,
  ⟨3772605,4038861⟩,
  ⟨3772548,4038807⟩,
  ⟨3772491,4038754⟩,
  ⟨3772434,4038701⟩,
  ⟨3772377,4038648⟩,
  ⟨3772320,4038594⟩,
  ⟨3772263,4038541⟩,
  ⟨3772206,4038488⟩,
  ⟨3772149,4038435⟩,
  ⟨3772092,4038382⟩,
  ⟨3772035,4038328⟩,
  ⟨3771978,4038275⟩,
  ⟨3771921,4038222⟩,
  ⟨3771864,4038169⟩,
  ⟨3771807,4038116⟩,
  ⟨3771750,4038062⟩,
  ⟨3771693,4038009⟩,
  ⟨3771636,4037956⟩,
  ⟨3771579,4037903⟩,
  ⟨3771522,4037850⟩,
  ⟨3771465,4037797⟩,
  ⟨3771408,4037743⟩,
  ⟨3771351,4037690⟩
]

theorem screenA482200Block08800_08832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08800 screenA482200Boundary08832 screenA482200Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8800 screenA482200Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08832_08864 : List CellEndpoint := [
  ⟨3771294,4037637⟩,
  ⟨3771237,4037584⟩,
  ⟨3771180,4037531⟩,
  ⟨3771124,4037478⟩,
  ⟨3771067,4037425⟩,
  ⟨3771010,4037371⟩,
  ⟨3770953,4037318⟩,
  ⟨3770896,4037265⟩,
  ⟨3770839,4037212⟩,
  ⟨3770782,4037159⟩,
  ⟨3770725,4037106⟩,
  ⟨3770668,4037053⟩,
  ⟨3770612,4037000⟩,
  ⟨3770555,4036947⟩,
  ⟨3770498,4036894⟩,
  ⟨3770441,4036841⟩,
  ⟨3770384,4036788⟩,
  ⟨3770327,4036735⟩,
  ⟨3770270,4036681⟩,
  ⟨3770214,4036628⟩,
  ⟨3770157,4036575⟩,
  ⟨3770100,4036522⟩,
  ⟨3770043,4036469⟩,
  ⟨3769986,4036416⟩,
  ⟨3769930,4036363⟩,
  ⟨3769873,4036310⟩,
  ⟨3769816,4036257⟩,
  ⟨3769759,4036204⟩,
  ⟨3769702,4036151⟩,
  ⟨3769646,4036098⟩,
  ⟨3769589,4036045⟩,
  ⟨3769532,4035992⟩
]

theorem screenA482200Block08832_08864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08832 screenA482200Boundary08864 screenA482200Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8832 screenA482200Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08864_08896 : List CellEndpoint := [
  ⟨3769475,4035939⟩,
  ⟨3769419,4035886⟩,
  ⟨3769362,4035833⟩,
  ⟨3769305,4035781⟩,
  ⟨3769248,4035728⟩,
  ⟨3769192,4035675⟩,
  ⟨3769135,4035622⟩,
  ⟨3769078,4035569⟩,
  ⟨3769021,4035516⟩,
  ⟨3768965,4035463⟩,
  ⟨3768908,4035410⟩,
  ⟨3768851,4035357⟩,
  ⟨3768795,4035304⟩,
  ⟨3768738,4035251⟩,
  ⟨3768681,4035198⟩,
  ⟨3768625,4035146⟩,
  ⟨3768568,4035093⟩,
  ⟨3768511,4035040⟩,
  ⟨3768455,4034987⟩,
  ⟨3768398,4034934⟩,
  ⟨3768341,4034881⟩,
  ⟨3768285,4034828⟩,
  ⟨3768228,4034775⟩,
  ⟨3768171,4034723⟩,
  ⟨3768115,4034670⟩,
  ⟨3768058,4034617⟩,
  ⟨3768001,4034564⟩,
  ⟨3767945,4034511⟩,
  ⟨3767888,4034458⟩,
  ⟨3767832,4034406⟩,
  ⟨3767775,4034353⟩,
  ⟨3767718,4034300⟩
]

theorem screenA482200Block08864_08896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08864 screenA482200Boundary08896 screenA482200Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8864 screenA482200Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08896_08928 : List CellEndpoint := [
  ⟨3767662,4034247⟩,
  ⟨3767605,4034194⟩,
  ⟨3767549,4034142⟩,
  ⟨3767492,4034089⟩,
  ⟨3767435,4034036⟩,
  ⟨3767379,4033983⟩,
  ⟨3767322,4033931⟩,
  ⟨3767266,4033878⟩,
  ⟨3767209,4033825⟩,
  ⟨3767153,4033772⟩,
  ⟨3767096,4033720⟩,
  ⟨3767040,4033667⟩,
  ⟨3766983,4033614⟩,
  ⟨3766927,4033561⟩,
  ⟨3766870,4033509⟩,
  ⟨3766814,4033456⟩,
  ⟨3766757,4033403⟩,
  ⟨3766701,4033350⟩,
  ⟨3766644,4033298⟩,
  ⟨3766588,4033245⟩,
  ⟨3766531,4033192⟩,
  ⟨3766475,4033140⟩,
  ⟨3766418,4033087⟩,
  ⟨3766362,4033034⟩,
  ⟨3766305,4032982⟩,
  ⟨3766249,4032929⟩,
  ⟨3766192,4032876⟩,
  ⟨3766136,4032824⟩,
  ⟨3766079,4032771⟩,
  ⟨3766023,4032718⟩,
  ⟨3765967,4032666⟩,
  ⟨3765910,4032613⟩
]

theorem screenA482200Block08896_08928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08896 screenA482200Boundary08928 screenA482200Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8896 screenA482200Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08928_08960 : List CellEndpoint := [
  ⟨3765854,4032560⟩,
  ⟨3765797,4032508⟩,
  ⟨3765741,4032455⟩,
  ⟨3765685,4032403⟩,
  ⟨3765628,4032350⟩,
  ⟨3765572,4032297⟩,
  ⟨3765515,4032245⟩,
  ⟨3765459,4032192⟩,
  ⟨3765403,4032140⟩,
  ⟨3765346,4032087⟩,
  ⟨3765290,4032034⟩,
  ⟨3765233,4031982⟩,
  ⟨3765177,4031929⟩,
  ⟨3765121,4031877⟩,
  ⟨3765064,4031824⟩,
  ⟨3765008,4031772⟩,
  ⟨3764952,4031719⟩,
  ⟨3764895,4031667⟩,
  ⟨3764839,4031614⟩,
  ⟨3764783,4031561⟩,
  ⟨3764726,4031509⟩,
  ⟨3764670,4031456⟩,
  ⟨3764614,4031404⟩,
  ⟨3764558,4031351⟩,
  ⟨3764501,4031299⟩,
  ⟨3764445,4031246⟩,
  ⟨3764389,4031194⟩,
  ⟨3764332,4031141⟩,
  ⟨3764276,4031089⟩,
  ⟨3764220,4031036⟩,
  ⟨3764164,4030984⟩,
  ⟨3764107,4030932⟩
]

theorem screenA482200Block08928_08960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08928 screenA482200Boundary08960 screenA482200Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8928 screenA482200Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08960_08992 : List CellEndpoint := [
  ⟨3764051,4030879⟩,
  ⟨3763995,4030827⟩,
  ⟨3763939,4030774⟩,
  ⟨3763882,4030722⟩,
  ⟨3763826,4030669⟩,
  ⟨3763770,4030617⟩,
  ⟨3763714,4030564⟩,
  ⟨3763658,4030512⟩,
  ⟨3763601,4030460⟩,
  ⟨3763545,4030407⟩,
  ⟨3763489,4030355⟩,
  ⟨3763433,4030302⟩,
  ⟨3763377,4030250⟩,
  ⟨3763320,4030198⟩,
  ⟨3763264,4030145⟩,
  ⟨3763208,4030093⟩,
  ⟨3763152,4030040⟩,
  ⟨3763096,4029988⟩,
  ⟨3763039,4029936⟩,
  ⟨3762983,4029883⟩,
  ⟨3762927,4029831⟩,
  ⟨3762871,4029779⟩,
  ⟨3762815,4029726⟩,
  ⟨3762759,4029674⟩,
  ⟨3762703,4029622⟩,
  ⟨3762647,4029569⟩,
  ⟨3762590,4029517⟩,
  ⟨3762534,4029465⟩,
  ⟨3762478,4029412⟩,
  ⟨3762422,4029360⟩,
  ⟨3762366,4029308⟩,
  ⟨3762310,4029255⟩
]

theorem screenA482200Block08960_08992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08960 screenA482200Boundary08992 screenA482200Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8960 screenA482200Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08992_09024 : List CellEndpoint := [
  ⟨3762254,4029203⟩,
  ⟨3762198,4029151⟩,
  ⟨3762142,4029099⟩,
  ⟨3762086,4029046⟩,
  ⟨3762030,4028994⟩,
  ⟨3761973,4028942⟩,
  ⟨3761917,4028889⟩,
  ⟨3761861,4028837⟩,
  ⟨3761805,4028785⟩,
  ⟨3761749,4028733⟩,
  ⟨3761693,4028680⟩,
  ⟨3761637,4028628⟩,
  ⟨3761581,4028576⟩,
  ⟨3761525,4028524⟩,
  ⟨3761469,4028472⟩,
  ⟨3761413,4028419⟩,
  ⟨3761357,4028367⟩,
  ⟨3761301,4028315⟩,
  ⟨3761245,4028263⟩,
  ⟨3761189,4028210⟩,
  ⟨3761133,4028158⟩,
  ⟨3761077,4028106⟩,
  ⟨3761021,4028054⟩,
  ⟨3760965,4028002⟩,
  ⟨3760909,4027950⟩,
  ⟨3760853,4027897⟩,
  ⟨3760797,4027845⟩,
  ⟨3760742,4027793⟩,
  ⟨3760686,4027741⟩,
  ⟨3760630,4027689⟩,
  ⟨3760574,4027637⟩,
  ⟨3760518,4027585⟩
]

theorem screenA482200Block08992_09024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08992 screenA482200Boundary09024 screenA482200Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8992 screenA482200Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09024_09056 : List CellEndpoint := [
  ⟨3760462,4027532⟩,
  ⟨3760406,4027480⟩,
  ⟨3760350,4027428⟩,
  ⟨3760294,4027376⟩,
  ⟨3760238,4027324⟩,
  ⟨3760182,4027272⟩,
  ⟨3760126,4027220⟩,
  ⟨3760071,4027168⟩,
  ⟨3760015,4027116⟩,
  ⟨3759959,4027063⟩,
  ⟨3759903,4027011⟩,
  ⟨3759847,4026959⟩,
  ⟨3759791,4026907⟩,
  ⟨3759735,4026855⟩,
  ⟨3759680,4026803⟩,
  ⟨3759624,4026751⟩,
  ⟨3759568,4026699⟩,
  ⟨3759512,4026647⟩,
  ⟨3759456,4026595⟩,
  ⟨3759400,4026543⟩,
  ⟨3759345,4026491⟩,
  ⟨3759289,4026439⟩,
  ⟨3759233,4026387⟩,
  ⟨3759177,4026335⟩,
  ⟨3759121,4026283⟩,
  ⟨3759066,4026231⟩,
  ⟨3759010,4026179⟩,
  ⟨3758954,4026127⟩,
  ⟨3758898,4026075⟩,
  ⟨3758843,4026023⟩,
  ⟨3758787,4025971⟩,
  ⟨3758731,4025919⟩
]

theorem screenA482200Block09024_09056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09024 screenA482200Boundary09056 screenA482200Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9024 screenA482200Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09056_09088 : List CellEndpoint := [
  ⟨3758675,4025867⟩,
  ⟨3758620,4025815⟩,
  ⟨3758564,4025763⟩,
  ⟨3758508,4025711⟩,
  ⟨3758452,4025659⟩,
  ⟨3758397,4025607⟩,
  ⟨3758341,4025555⟩,
  ⟨3758285,4025503⟩,
  ⟨3758229,4025451⟩,
  ⟨3758174,4025400⟩,
  ⟨3758118,4025348⟩,
  ⟨3758062,4025296⟩,
  ⟨3758007,4025244⟩,
  ⟨3757951,4025192⟩,
  ⟨3757895,4025140⟩,
  ⟨3757840,4025088⟩,
  ⟨3757784,4025036⟩,
  ⟨3757728,4024984⟩,
  ⟨3757673,4024933⟩,
  ⟨3757617,4024881⟩,
  ⟨3757561,4024829⟩,
  ⟨3757506,4024777⟩,
  ⟨3757450,4024725⟩,
  ⟨3757394,4024673⟩,
  ⟨3757339,4024621⟩,
  ⟨3757283,4024570⟩,
  ⟨3757228,4024518⟩,
  ⟨3757172,4024466⟩,
  ⟨3757116,4024414⟩,
  ⟨3757061,4024362⟩,
  ⟨3757005,4024310⟩,
  ⟨3756950,4024259⟩
]

theorem screenA482200Block09056_09088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09056 screenA482200Boundary09088 screenA482200Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9056 screenA482200Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09088_09120 : List CellEndpoint := [
  ⟨3756894,4024207⟩,
  ⟨3756838,4024155⟩,
  ⟨3756783,4024103⟩,
  ⟨3756727,4024052⟩,
  ⟨3756672,4024000⟩,
  ⟨3756616,4023948⟩,
  ⟨3756561,4023896⟩,
  ⟨3756505,4023844⟩,
  ⟨3756449,4023793⟩,
  ⟨3756394,4023741⟩,
  ⟨3756338,4023689⟩,
  ⟨3756283,4023637⟩,
  ⟨3756227,4023586⟩,
  ⟨3756172,4023534⟩,
  ⟨3756116,4023482⟩,
  ⟨3756061,4023431⟩,
  ⟨3756005,4023379⟩,
  ⟨3755950,4023327⟩,
  ⟨3755894,4023275⟩,
  ⟨3755839,4023224⟩,
  ⟨3755783,4023172⟩,
  ⟨3755728,4023120⟩,
  ⟨3755672,4023069⟩,
  ⟨3755617,4023017⟩,
  ⟨3755561,4022965⟩,
  ⟨3755506,4022914⟩,
  ⟨3755450,4022862⟩,
  ⟨3755395,4022810⟩,
  ⟨3755340,4022759⟩,
  ⟨3755284,4022707⟩,
  ⟨3755229,4022655⟩,
  ⟨3755173,4022604⟩
]

theorem screenA482200Block09088_09120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09088 screenA482200Boundary09120 screenA482200Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9088 screenA482200Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09120_09152 : List CellEndpoint := [
  ⟨3755118,4022552⟩,
  ⟨3755062,4022500⟩,
  ⟨3755007,4022449⟩,
  ⟨3754952,4022397⟩,
  ⟨3754896,4022345⟩,
  ⟨3754841,4022294⟩,
  ⟨3754785,4022242⟩,
  ⟨3754730,4022191⟩,
  ⟨3754675,4022139⟩,
  ⟨3754619,4022087⟩,
  ⟨3754564,4022036⟩,
  ⟨3754509,4021984⟩,
  ⟨3754453,4021933⟩,
  ⟨3754398,4021881⟩,
  ⟨3754342,4021830⟩,
  ⟨3754287,4021778⟩,
  ⟨3754232,4021726⟩,
  ⟨3754176,4021675⟩,
  ⟨3754121,4021623⟩,
  ⟨3754066,4021572⟩,
  ⟨3754010,4021520⟩,
  ⟨3753955,4021469⟩,
  ⟨3753900,4021417⟩,
  ⟨3753844,4021366⟩,
  ⟨3753789,4021314⟩,
  ⟨3753734,4021263⟩,
  ⟨3753679,4021211⟩,
  ⟨3753623,4021160⟩,
  ⟨3753568,4021108⟩,
  ⟨3753513,4021057⟩,
  ⟨3753457,4021005⟩,
  ⟨3753402,4020954⟩
]

theorem screenA482200Block09120_09152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09120 screenA482200Boundary09152 screenA482200Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9120 screenA482200Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09152_09184 : List CellEndpoint := [
  ⟨3753347,4020902⟩,
  ⟨3753292,4020851⟩,
  ⟨3753236,4020799⟩,
  ⟨3753181,4020748⟩,
  ⟨3753126,4020696⟩,
  ⟨3753071,4020645⟩,
  ⟨3753015,4020594⟩,
  ⟨3752960,4020542⟩,
  ⟨3752905,4020491⟩,
  ⟨3752850,4020439⟩,
  ⟨3752795,4020388⟩,
  ⟨3752739,4020336⟩,
  ⟨3752684,4020285⟩,
  ⟨3752629,4020234⟩,
  ⟨3752574,4020182⟩,
  ⟨3752519,4020131⟩,
  ⟨3752463,4020079⟩,
  ⟨3752408,4020028⟩,
  ⟨3752353,4019977⟩,
  ⟨3752298,4019925⟩,
  ⟨3752243,4019874⟩,
  ⟨3752188,4019822⟩,
  ⟨3752132,4019771⟩,
  ⟨3752077,4019720⟩,
  ⟨3752022,4019668⟩,
  ⟨3751967,4019617⟩,
  ⟨3751912,4019566⟩,
  ⟨3751857,4019514⟩,
  ⟨3751802,4019463⟩,
  ⟨3751747,4019412⟩,
  ⟨3751691,4019360⟩,
  ⟨3751636,4019309⟩
]

theorem screenA482200Block09152_09184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09152 screenA482200Boundary09184 screenA482200Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9152 screenA482200Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09184_09216 : List CellEndpoint := [
  ⟨3751581,4019258⟩,
  ⟨3751526,4019206⟩,
  ⟨3751471,4019155⟩,
  ⟨3751416,4019104⟩,
  ⟨3751361,4019052⟩,
  ⟨3751306,4019001⟩,
  ⟨3751251,4018950⟩,
  ⟨3751196,4018899⟩,
  ⟨3751141,4018847⟩,
  ⟨3751086,4018796⟩,
  ⟨3751030,4018745⟩,
  ⟨3750975,4018694⟩,
  ⟨3750920,4018642⟩,
  ⟨3750865,4018591⟩,
  ⟨3750810,4018540⟩,
  ⟨3750755,4018489⟩,
  ⟨3750700,4018437⟩,
  ⟨3750645,4018386⟩,
  ⟨3750590,4018335⟩,
  ⟨3750535,4018284⟩,
  ⟨3750480,4018232⟩,
  ⟨3750425,4018181⟩,
  ⟨3750370,4018130⟩,
  ⟨3750315,4018079⟩,
  ⟨3750260,4018028⟩,
  ⟨3750205,4017976⟩,
  ⟨3750150,4017925⟩,
  ⟨3750095,4017874⟩,
  ⟨3750040,4017823⟩,
  ⟨3749985,4017772⟩,
  ⟨3749930,4017721⟩,
  ⟨3749875,4017669⟩
]

theorem screenA482200Block09184_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09184 screenA482200Boundary09216 screenA482200Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9184 screenA482200Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08704_08768 : List CellEndpoint := screenA482200Rows08704_08736++screenA482200Rows08736_08768
theorem screenA482200Block08704_08768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08704 screenA482200Boundary08768 screenA482200Rows08704_08768 :=
  screenA482200Block08704_08736.append screenA482200Block08736_08768

def screenA482200Rows08768_08832 : List CellEndpoint := screenA482200Rows08768_08800++screenA482200Rows08800_08832
theorem screenA482200Block08768_08832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08768 screenA482200Boundary08832 screenA482200Rows08768_08832 :=
  screenA482200Block08768_08800.append screenA482200Block08800_08832

def screenA482200Rows08704_08832 : List CellEndpoint := screenA482200Rows08704_08768++screenA482200Rows08768_08832
theorem screenA482200Block08704_08832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08704 screenA482200Boundary08832 screenA482200Rows08704_08832 :=
  screenA482200Block08704_08768.append screenA482200Block08768_08832

def screenA482200Rows08832_08896 : List CellEndpoint := screenA482200Rows08832_08864++screenA482200Rows08864_08896
theorem screenA482200Block08832_08896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08832 screenA482200Boundary08896 screenA482200Rows08832_08896 :=
  screenA482200Block08832_08864.append screenA482200Block08864_08896

def screenA482200Rows08896_08960 : List CellEndpoint := screenA482200Rows08896_08928++screenA482200Rows08928_08960
theorem screenA482200Block08896_08960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08896 screenA482200Boundary08960 screenA482200Rows08896_08960 :=
  screenA482200Block08896_08928.append screenA482200Block08928_08960

def screenA482200Rows08832_08960 : List CellEndpoint := screenA482200Rows08832_08896++screenA482200Rows08896_08960
theorem screenA482200Block08832_08960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08832 screenA482200Boundary08960 screenA482200Rows08832_08960 :=
  screenA482200Block08832_08896.append screenA482200Block08896_08960

def screenA482200Rows08704_08960 : List CellEndpoint := screenA482200Rows08704_08832++screenA482200Rows08832_08960
theorem screenA482200Block08704_08960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08704 screenA482200Boundary08960 screenA482200Rows08704_08960 :=
  screenA482200Block08704_08832.append screenA482200Block08832_08960

def screenA482200Rows08960_09024 : List CellEndpoint := screenA482200Rows08960_08992++screenA482200Rows08992_09024
theorem screenA482200Block08960_09024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08960 screenA482200Boundary09024 screenA482200Rows08960_09024 :=
  screenA482200Block08960_08992.append screenA482200Block08992_09024

def screenA482200Rows09024_09088 : List CellEndpoint := screenA482200Rows09024_09056++screenA482200Rows09056_09088
theorem screenA482200Block09024_09088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09024 screenA482200Boundary09088 screenA482200Rows09024_09088 :=
  screenA482200Block09024_09056.append screenA482200Block09056_09088

def screenA482200Rows08960_09088 : List CellEndpoint := screenA482200Rows08960_09024++screenA482200Rows09024_09088
theorem screenA482200Block08960_09088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08960 screenA482200Boundary09088 screenA482200Rows08960_09088 :=
  screenA482200Block08960_09024.append screenA482200Block09024_09088

def screenA482200Rows09088_09152 : List CellEndpoint := screenA482200Rows09088_09120++screenA482200Rows09120_09152
theorem screenA482200Block09088_09152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09088 screenA482200Boundary09152 screenA482200Rows09088_09152 :=
  screenA482200Block09088_09120.append screenA482200Block09120_09152

def screenA482200Rows09152_09216 : List CellEndpoint := screenA482200Rows09152_09184++screenA482200Rows09184_09216
theorem screenA482200Block09152_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09152 screenA482200Boundary09216 screenA482200Rows09152_09216 :=
  screenA482200Block09152_09184.append screenA482200Block09184_09216

def screenA482200Rows09088_09216 : List CellEndpoint := screenA482200Rows09088_09152++screenA482200Rows09152_09216
theorem screenA482200Block09088_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09088 screenA482200Boundary09216 screenA482200Rows09088_09216 :=
  screenA482200Block09088_09152.append screenA482200Block09152_09216

def screenA482200Rows08960_09216 : List CellEndpoint := screenA482200Rows08960_09088++screenA482200Rows09088_09216
theorem screenA482200Block08960_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08960 screenA482200Boundary09216 screenA482200Rows08960_09216 :=
  screenA482200Block08960_09088.append screenA482200Block09088_09216

def screenA482200Rows08704_09216 : List CellEndpoint := screenA482200Rows08704_08960++screenA482200Rows08960_09216
theorem screenA482200Block08704_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08704 screenA482200Boundary09216 screenA482200Rows08704_09216 :=
  screenA482200Block08704_08960.append screenA482200Block08960_09216

end V8.RealModel.ScreenGrid
