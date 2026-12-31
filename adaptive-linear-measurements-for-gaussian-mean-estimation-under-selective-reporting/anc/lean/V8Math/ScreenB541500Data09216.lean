import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows09216_09248 : List CellEndpoint := [
  ⟨3781456,4047553⟩,
  ⟨3781401,4047502⟩,
  ⟨3781347,4047451⟩,
  ⟨3781292,4047401⟩,
  ⟨3781237,4047350⟩,
  ⟨3781183,4047299⟩,
  ⟨3781128,4047248⟩,
  ⟨3781074,4047198⟩,
  ⟨3781019,4047147⟩,
  ⟨3780964,4047096⟩,
  ⟨3780910,4047045⟩,
  ⟨3780855,4046994⟩,
  ⟨3780801,4046944⟩,
  ⟨3780746,4046893⟩,
  ⟨3780692,4046842⟩,
  ⟨3780637,4046791⟩,
  ⟨3780582,4046741⟩,
  ⟨3780528,4046690⟩,
  ⟨3780473,4046639⟩,
  ⟨3780419,4046589⟩,
  ⟨3780364,4046538⟩,
  ⟨3780310,4046487⟩,
  ⟨3780255,4046436⟩,
  ⟨3780201,4046386⟩,
  ⟨3780146,4046335⟩,
  ⟨3780092,4046284⟩,
  ⟨3780037,4046234⟩,
  ⟨3779983,4046183⟩,
  ⟨3779928,4046132⟩,
  ⟨3779874,4046082⟩,
  ⟨3779819,4046031⟩,
  ⟨3779765,4045980⟩
]

theorem screenB541500Block09216_09248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary09248 screenB541500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9216 screenB541500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09248_09280 : List CellEndpoint := [
  ⟨3779710,4045930⟩,
  ⟨3779656,4045879⟩,
  ⟨3779601,4045828⟩,
  ⟨3779547,4045778⟩,
  ⟨3779492,4045727⟩,
  ⟨3779438,4045676⟩,
  ⟨3779384,4045626⟩,
  ⟨3779329,4045575⟩,
  ⟨3779275,4045525⟩,
  ⟨3779220,4045474⟩,
  ⟨3779166,4045423⟩,
  ⟨3779111,4045373⟩,
  ⟨3779057,4045322⟩,
  ⟨3779003,4045272⟩,
  ⟨3778948,4045221⟩,
  ⟨3778894,4045170⟩,
  ⟨3778839,4045120⟩,
  ⟨3778785,4045069⟩,
  ⟨3778731,4045019⟩,
  ⟨3778676,4044968⟩,
  ⟨3778622,4044918⟩,
  ⟨3778567,4044867⟩,
  ⟨3778513,4044816⟩,
  ⟨3778459,4044766⟩,
  ⟨3778404,4044715⟩,
  ⟨3778350,4044665⟩,
  ⟨3778296,4044614⟩,
  ⟨3778241,4044564⟩,
  ⟨3778187,4044513⟩,
  ⟨3778133,4044463⟩,
  ⟨3778078,4044412⟩,
  ⟨3778024,4044362⟩
]

theorem screenB541500Block09248_09280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09248 screenB541500Boundary09280 screenB541500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9248 screenB541500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09280_09312 : List CellEndpoint := [
  ⟨3777970,4044311⟩,
  ⟨3777915,4044261⟩,
  ⟨3777861,4044210⟩,
  ⟨3777807,4044160⟩,
  ⟨3777753,4044109⟩,
  ⟨3777698,4044059⟩,
  ⟨3777644,4044008⟩,
  ⟨3777590,4043958⟩,
  ⟨3777535,4043907⟩,
  ⟨3777481,4043857⟩,
  ⟨3777427,4043806⟩,
  ⟨3777373,4043756⟩,
  ⟨3777318,4043706⟩,
  ⟨3777264,4043655⟩,
  ⟨3777210,4043605⟩,
  ⟨3777156,4043554⟩,
  ⟨3777101,4043504⟩,
  ⟨3777047,4043453⟩,
  ⟨3776993,4043403⟩,
  ⟨3776939,4043353⟩,
  ⟨3776884,4043302⟩,
  ⟨3776830,4043252⟩,
  ⟨3776776,4043201⟩,
  ⟨3776722,4043151⟩,
  ⟨3776668,4043101⟩,
  ⟨3776613,4043050⟩,
  ⟨3776559,4043000⟩,
  ⟨3776505,4042950⟩,
  ⟨3776451,4042899⟩,
  ⟨3776397,4042849⟩,
  ⟨3776343,4042798⟩,
  ⟨3776288,4042748⟩
]

theorem screenB541500Block09280_09312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09280 screenB541500Boundary09312 screenB541500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9280 screenB541500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09312_09344 : List CellEndpoint := [
  ⟨3776234,4042698⟩,
  ⟨3776180,4042647⟩,
  ⟨3776126,4042597⟩,
  ⟨3776072,4042547⟩,
  ⟨3776018,4042496⟩,
  ⟨3775963,4042446⟩,
  ⟨3775909,4042396⟩,
  ⟨3775855,4042345⟩,
  ⟨3775801,4042295⟩,
  ⟨3775747,4042245⟩,
  ⟨3775693,4042195⟩,
  ⟨3775639,4042144⟩,
  ⟨3775585,4042094⟩,
  ⟨3775531,4042044⟩,
  ⟨3775477,4041993⟩,
  ⟨3775422,4041943⟩,
  ⟨3775368,4041893⟩,
  ⟨3775314,4041843⟩,
  ⟨3775260,4041792⟩,
  ⟨3775206,4041742⟩,
  ⟨3775152,4041692⟩,
  ⟨3775098,4041642⟩,
  ⟨3775044,4041591⟩,
  ⟨3774990,4041541⟩,
  ⟨3774936,4041491⟩,
  ⟨3774882,4041441⟩,
  ⟨3774828,4041390⟩,
  ⟨3774774,4041340⟩,
  ⟨3774720,4041290⟩,
  ⟨3774666,4041240⟩,
  ⟨3774612,4041190⟩,
  ⟨3774558,4041139⟩
]

theorem screenB541500Block09312_09344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09312 screenB541500Boundary09344 screenB541500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9312 screenB541500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09344_09376 : List CellEndpoint := [
  ⟨3774504,4041089⟩,
  ⟨3774450,4041039⟩,
  ⟨3774396,4040989⟩,
  ⟨3774342,4040939⟩,
  ⟨3774288,4040889⟩,
  ⟨3774234,4040838⟩,
  ⟨3774180,4040788⟩,
  ⟨3774126,4040738⟩,
  ⟨3774072,4040688⟩,
  ⟨3774018,4040638⟩,
  ⟨3773964,4040588⟩,
  ⟨3773910,4040537⟩,
  ⟨3773856,4040487⟩,
  ⟨3773802,4040437⟩,
  ⟨3773748,4040387⟩,
  ⟨3773694,4040337⟩,
  ⟨3773640,4040287⟩,
  ⟨3773586,4040237⟩,
  ⟨3773532,4040187⟩,
  ⟨3773478,4040137⟩,
  ⟨3773425,4040086⟩,
  ⟨3773371,4040036⟩,
  ⟨3773317,4039986⟩,
  ⟨3773263,4039936⟩,
  ⟨3773209,4039886⟩,
  ⟨3773155,4039836⟩,
  ⟨3773101,4039786⟩,
  ⟨3773047,4039736⟩,
  ⟨3772993,4039686⟩,
  ⟨3772939,4039636⟩,
  ⟨3772886,4039586⟩,
  ⟨3772832,4039536⟩
]

theorem screenB541500Block09344_09376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09344 screenB541500Boundary09376 screenB541500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9344 screenB541500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09376_09408 : List CellEndpoint := [
  ⟨3772778,4039486⟩,
  ⟨3772724,4039436⟩,
  ⟨3772670,4039386⟩,
  ⟨3772616,4039336⟩,
  ⟨3772562,4039286⟩,
  ⟨3772509,4039236⟩,
  ⟨3772455,4039186⟩,
  ⟨3772401,4039136⟩,
  ⟨3772347,4039086⟩,
  ⟨3772293,4039036⟩,
  ⟨3772240,4038986⟩,
  ⟨3772186,4038936⟩,
  ⟨3772132,4038886⟩,
  ⟨3772078,4038836⟩,
  ⟨3772024,4038786⟩,
  ⟨3771971,4038736⟩,
  ⟨3771917,4038686⟩,
  ⟨3771863,4038636⟩,
  ⟨3771809,4038586⟩,
  ⟨3771755,4038536⟩,
  ⟨3771702,4038486⟩,
  ⟨3771648,4038436⟩,
  ⟨3771594,4038386⟩,
  ⟨3771540,4038336⟩,
  ⟨3771487,4038286⟩,
  ⟨3771433,4038236⟩,
  ⟨3771379,4038186⟩,
  ⟨3771325,4038137⟩,
  ⟨3771272,4038087⟩,
  ⟨3771218,4038037⟩,
  ⟨3771164,4037987⟩,
  ⟨3771111,4037937⟩
]

theorem screenB541500Block09376_09408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09376 screenB541500Boundary09408 screenB541500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9376 screenB541500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09408_09440 : List CellEndpoint := [
  ⟨3771057,4037887⟩,
  ⟨3771003,4037837⟩,
  ⟨3770950,4037787⟩,
  ⟨3770896,4037737⟩,
  ⟨3770842,4037688⟩,
  ⟨3770788,4037638⟩,
  ⟨3770735,4037588⟩,
  ⟨3770681,4037538⟩,
  ⟨3770627,4037488⟩,
  ⟨3770574,4037438⟩,
  ⟨3770520,4037388⟩,
  ⟨3770466,4037339⟩,
  ⟨3770413,4037289⟩,
  ⟨3770359,4037239⟩,
  ⟨3770306,4037189⟩,
  ⟨3770252,4037139⟩,
  ⟨3770198,4037090⟩,
  ⟨3770145,4037040⟩,
  ⟨3770091,4036990⟩,
  ⟨3770037,4036940⟩,
  ⟨3769984,4036890⟩,
  ⟨3769930,4036841⟩,
  ⟨3769877,4036791⟩,
  ⟨3769823,4036741⟩,
  ⟨3769769,4036691⟩,
  ⟨3769716,4036641⟩,
  ⟨3769662,4036592⟩,
  ⟨3769609,4036542⟩,
  ⟨3769555,4036492⟩,
  ⟨3769502,4036442⟩,
  ⟨3769448,4036393⟩,
  ⟨3769394,4036343⟩
]

theorem screenB541500Block09408_09440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09408 screenB541500Boundary09440 screenB541500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9408 screenB541500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09440_09472 : List CellEndpoint := [
  ⟨3769341,4036293⟩,
  ⟨3769287,4036244⟩,
  ⟨3769234,4036194⟩,
  ⟨3769180,4036144⟩,
  ⟨3769127,4036094⟩,
  ⟨3769073,4036045⟩,
  ⟨3769020,4035995⟩,
  ⟨3768966,4035945⟩,
  ⟨3768913,4035896⟩,
  ⟨3768859,4035846⟩,
  ⟨3768806,4035796⟩,
  ⟨3768752,4035746⟩,
  ⟨3768699,4035697⟩,
  ⟨3768645,4035647⟩,
  ⟨3768592,4035597⟩,
  ⟨3768538,4035548⟩,
  ⟨3768485,4035498⟩,
  ⟨3768431,4035448⟩,
  ⟨3768378,4035399⟩,
  ⟨3768324,4035349⟩,
  ⟨3768271,4035300⟩,
  ⟨3768217,4035250⟩,
  ⟨3768164,4035200⟩,
  ⟨3768111,4035151⟩,
  ⟨3768057,4035101⟩,
  ⟨3768004,4035051⟩,
  ⟨3767950,4035002⟩,
  ⟨3767897,4034952⟩,
  ⟨3767843,4034903⟩,
  ⟨3767790,4034853⟩,
  ⟨3767737,4034803⟩,
  ⟨3767683,4034754⟩
]

theorem screenB541500Block09440_09472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09440 screenB541500Boundary09472 screenB541500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9440 screenB541500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09472_09504 : List CellEndpoint := [
  ⟨3767630,4034704⟩,
  ⟨3767576,4034655⟩,
  ⟨3767523,4034605⟩,
  ⟨3767470,4034556⟩,
  ⟨3767416,4034506⟩,
  ⟨3767363,4034456⟩,
  ⟨3767310,4034407⟩,
  ⟨3767256,4034357⟩,
  ⟨3767203,4034308⟩,
  ⟨3767149,4034258⟩,
  ⟨3767096,4034209⟩,
  ⟨3767043,4034159⟩,
  ⟨3766989,4034110⟩,
  ⟨3766936,4034060⟩,
  ⟨3766883,4034011⟩,
  ⟨3766829,4033961⟩,
  ⟨3766776,4033912⟩,
  ⟨3766723,4033862⟩,
  ⟨3766669,4033813⟩,
  ⟨3766616,4033763⟩,
  ⟨3766563,4033714⟩,
  ⟨3766509,4033664⟩,
  ⟨3766456,4033615⟩,
  ⟨3766403,4033565⟩,
  ⟨3766349,4033516⟩,
  ⟨3766296,4033466⟩,
  ⟨3766243,4033417⟩,
  ⟨3766190,4033367⟩,
  ⟨3766136,4033318⟩,
  ⟨3766083,4033268⟩,
  ⟨3766030,4033219⟩,
  ⟨3765976,4033170⟩
]

theorem screenB541500Block09472_09504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09472 screenB541500Boundary09504 screenB541500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9472 screenB541500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09504_09536 : List CellEndpoint := [
  ⟨3765923,4033120⟩,
  ⟨3765870,4033071⟩,
  ⟨3765817,4033021⟩,
  ⟨3765763,4032972⟩,
  ⟨3765710,4032922⟩,
  ⟨3765657,4032873⟩,
  ⟨3765604,4032824⟩,
  ⟨3765551,4032774⟩,
  ⟨3765497,4032725⟩,
  ⟨3765444,4032675⟩,
  ⟨3765391,4032626⟩,
  ⟨3765338,4032577⟩,
  ⟨3765284,4032527⟩,
  ⟨3765231,4032478⟩,
  ⟨3765178,4032428⟩,
  ⟨3765125,4032379⟩,
  ⟨3765072,4032330⟩,
  ⟨3765018,4032280⟩,
  ⟨3764965,4032231⟩,
  ⟨3764912,4032182⟩,
  ⟨3764859,4032132⟩,
  ⟨3764806,4032083⟩,
  ⟨3764753,4032034⟩,
  ⟨3764699,4031984⟩,
  ⟨3764646,4031935⟩,
  ⟨3764593,4031886⟩,
  ⟨3764540,4031836⟩,
  ⟨3764487,4031787⟩,
  ⟨3764434,4031738⟩,
  ⟨3764381,4031689⟩,
  ⟨3764328,4031639⟩,
  ⟨3764274,4031590⟩
]

theorem screenB541500Block09504_09536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09504 screenB541500Boundary09536 screenB541500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9504 screenB541500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09536_09568 : List CellEndpoint := [
  ⟨3764221,4031541⟩,
  ⟨3764168,4031491⟩,
  ⟨3764115,4031442⟩,
  ⟨3764062,4031393⟩,
  ⟨3764009,4031344⟩,
  ⟨3763956,4031294⟩,
  ⟨3763903,4031245⟩,
  ⟨3763850,4031196⟩,
  ⟨3763797,4031147⟩,
  ⟨3763744,4031097⟩,
  ⟨3763690,4031048⟩,
  ⟨3763637,4030999⟩,
  ⟨3763584,4030950⟩,
  ⟨3763531,4030900⟩,
  ⟨3763478,4030851⟩,
  ⟨3763425,4030802⟩,
  ⟨3763372,4030753⟩,
  ⟨3763319,4030704⟩,
  ⟨3763266,4030654⟩,
  ⟨3763213,4030605⟩,
  ⟨3763160,4030556⟩,
  ⟨3763107,4030507⟩,
  ⟨3763054,4030458⟩,
  ⟨3763001,4030408⟩,
  ⟨3762948,4030359⟩,
  ⟨3762895,4030310⟩,
  ⟨3762842,4030261⟩,
  ⟨3762789,4030212⟩,
  ⟨3762736,4030163⟩,
  ⟨3762683,4030113⟩,
  ⟨3762630,4030064⟩,
  ⟨3762577,4030015⟩
]

theorem screenB541500Block09536_09568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09536 screenB541500Boundary09568 screenB541500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9536 screenB541500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09568_09600 : List CellEndpoint := [
  ⟨3762524,4029966⟩,
  ⟨3762471,4029917⟩,
  ⟨3762418,4029868⟩,
  ⟨3762365,4029819⟩,
  ⟨3762313,4029769⟩,
  ⟨3762260,4029720⟩,
  ⟨3762207,4029671⟩,
  ⟨3762154,4029622⟩,
  ⟨3762101,4029573⟩,
  ⟨3762048,4029524⟩,
  ⟨3761995,4029475⟩,
  ⟨3761942,4029426⟩,
  ⟨3761889,4029377⟩,
  ⟨3761836,4029328⟩,
  ⟨3761783,4029279⟩,
  ⟨3761731,4029229⟩,
  ⟨3761678,4029180⟩,
  ⟨3761625,4029131⟩,
  ⟨3761572,4029082⟩,
  ⟨3761519,4029033⟩,
  ⟨3761466,4028984⟩,
  ⟨3761413,4028935⟩,
  ⟨3761361,4028886⟩,
  ⟨3761308,4028837⟩,
  ⟨3761255,4028788⟩,
  ⟨3761202,4028739⟩,
  ⟨3761149,4028690⟩,
  ⟨3761096,4028641⟩,
  ⟨3761043,4028592⟩,
  ⟨3760991,4028543⟩,
  ⟨3760938,4028494⟩,
  ⟨3760885,4028445⟩
]

theorem screenB541500Block09568_09600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09568 screenB541500Boundary09600 screenB541500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9568 screenB541500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09600_09632 : List CellEndpoint := [
  ⟨3760832,4028396⟩,
  ⟨3760779,4028347⟩,
  ⟨3760727,4028298⟩,
  ⟨3760674,4028249⟩,
  ⟨3760621,4028200⟩,
  ⟨3760568,4028151⟩,
  ⟨3760515,4028102⟩,
  ⟨3760463,4028053⟩,
  ⟨3760410,4028004⟩,
  ⟨3760357,4027955⟩,
  ⟨3760304,4027906⟩,
  ⟨3760251,4027857⟩,
  ⟨3760199,4027808⟩,
  ⟨3760146,4027760⟩,
  ⟨3760093,4027711⟩,
  ⟨3760040,4027662⟩,
  ⟨3759988,4027613⟩,
  ⟨3759935,4027564⟩,
  ⟨3759882,4027515⟩,
  ⟨3759829,4027466⟩,
  ⟨3759777,4027417⟩,
  ⟨3759724,4027368⟩,
  ⟨3759671,4027319⟩,
  ⟨3759618,4027270⟩,
  ⟨3759566,4027222⟩,
  ⟨3759513,4027173⟩,
  ⟨3759460,4027124⟩,
  ⟨3759408,4027075⟩,
  ⟨3759355,4027026⟩,
  ⟨3759302,4026977⟩,
  ⟨3759250,4026928⟩,
  ⟨3759197,4026880⟩
]

theorem screenB541500Block09600_09632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09600 screenB541500Boundary09632 screenB541500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9600 screenB541500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09632_09664 : List CellEndpoint := [
  ⟨3759144,4026831⟩,
  ⟨3759091,4026782⟩,
  ⟨3759039,4026733⟩,
  ⟨3758986,4026684⟩,
  ⟨3758933,4026635⟩,
  ⟨3758881,4026587⟩,
  ⟨3758828,4026538⟩,
  ⟨3758776,4026489⟩,
  ⟨3758723,4026440⟩,
  ⟨3758670,4026391⟩,
  ⟨3758618,4026342⟩,
  ⟨3758565,4026294⟩,
  ⟨3758512,4026245⟩,
  ⟨3758460,4026196⟩,
  ⟨3758407,4026147⟩,
  ⟨3758355,4026099⟩,
  ⟨3758302,4026050⟩,
  ⟨3758249,4026001⟩,
  ⟨3758197,4025952⟩,
  ⟨3758144,4025903⟩,
  ⟨3758092,4025855⟩,
  ⟨3758039,4025806⟩,
  ⟨3757986,4025757⟩,
  ⟨3757934,4025708⟩,
  ⟨3757881,4025660⟩,
  ⟨3757829,4025611⟩,
  ⟨3757776,4025562⟩,
  ⟨3757724,4025514⟩,
  ⟨3757671,4025465⟩,
  ⟨3757619,4025416⟩,
  ⟨3757566,4025367⟩,
  ⟨3757513,4025319⟩
]

theorem screenB541500Block09632_09664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09632 screenB541500Boundary09664 screenB541500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9632 screenB541500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09664_09696 : List CellEndpoint := [
  ⟨3757461,4025270⟩,
  ⟨3757408,4025221⟩,
  ⟨3757356,4025173⟩,
  ⟨3757303,4025124⟩,
  ⟨3757251,4025075⟩,
  ⟨3757198,4025027⟩,
  ⟨3757146,4024978⟩,
  ⟨3757093,4024929⟩,
  ⟨3757041,4024881⟩,
  ⟨3756988,4024832⟩,
  ⟨3756936,4024783⟩,
  ⟨3756883,4024735⟩,
  ⟨3756831,4024686⟩,
  ⟨3756778,4024637⟩,
  ⟨3756726,4024589⟩,
  ⟨3756674,4024540⟩,
  ⟨3756621,4024491⟩,
  ⟨3756569,4024443⟩,
  ⟨3756516,4024394⟩,
  ⟨3756464,4024346⟩,
  ⟨3756411,4024297⟩,
  ⟨3756359,4024248⟩,
  ⟨3756307,4024200⟩,
  ⟨3756254,4024151⟩,
  ⟨3756202,4024103⟩,
  ⟨3756149,4024054⟩,
  ⟨3756097,4024005⟩,
  ⟨3756044,4023957⟩,
  ⟨3755992,4023908⟩,
  ⟨3755940,4023860⟩,
  ⟨3755887,4023811⟩,
  ⟨3755835,4023763⟩
]

theorem screenB541500Block09664_09696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09664 screenB541500Boundary09696 screenB541500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9664 screenB541500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09696_09728 : List CellEndpoint := [
  ⟨3755783,4023714⟩,
  ⟨3755730,4023665⟩,
  ⟨3755678,4023617⟩,
  ⟨3755625,4023568⟩,
  ⟨3755573,4023520⟩,
  ⟨3755521,4023471⟩,
  ⟨3755468,4023423⟩,
  ⟨3755416,4023374⟩,
  ⟨3755364,4023326⟩,
  ⟨3755311,4023277⟩,
  ⟨3755259,4023229⟩,
  ⟨3755207,4023180⟩,
  ⟨3755154,4023132⟩,
  ⟨3755102,4023083⟩,
  ⟨3755050,4023035⟩,
  ⟨3754997,4022986⟩,
  ⟨3754945,4022938⟩,
  ⟨3754893,4022889⟩,
  ⟨3754840,4022841⟩,
  ⟨3754788,4022792⟩,
  ⟨3754736,4022744⟩,
  ⟨3754684,4022695⟩,
  ⟨3754631,4022647⟩,
  ⟨3754579,4022598⟩,
  ⟨3754527,4022550⟩,
  ⟨3754474,4022502⟩,
  ⟨3754422,4022453⟩,
  ⟨3754370,4022405⟩,
  ⟨3754318,4022356⟩,
  ⟨3754265,4022308⟩,
  ⟨3754213,4022259⟩,
  ⟨3754161,4022211⟩
]

theorem screenB541500Block09696_09728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09696 screenB541500Boundary09728 screenB541500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9696 screenB541500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09728_09760 : List CellEndpoint := [
  ⟨3754108,4022163⟩,
  ⟨3754056,4022114⟩,
  ⟨3754004,4022066⟩,
  ⟨3753952,4022017⟩,
  ⟨3753900,4021969⟩,
  ⟨3753847,4021921⟩,
  ⟨3753795,4021872⟩,
  ⟨3753743,4021824⟩,
  ⟨3753691,4021775⟩,
  ⟨3753638,4021727⟩,
  ⟨3753586,4021679⟩,
  ⟨3753534,4021630⟩,
  ⟨3753482,4021582⟩,
  ⟨3753430,4021534⟩,
  ⟨3753377,4021485⟩,
  ⟨3753325,4021437⟩,
  ⟨3753273,4021389⟩,
  ⟨3753221,4021340⟩,
  ⟨3753169,4021292⟩,
  ⟨3753117,4021244⟩,
  ⟨3753064,4021195⟩,
  ⟨3753012,4021147⟩,
  ⟨3752960,4021099⟩,
  ⟨3752908,4021050⟩,
  ⟨3752856,4021002⟩,
  ⟨3752804,4020954⟩,
  ⟨3752751,4020905⟩,
  ⟨3752699,4020857⟩,
  ⟨3752647,4020809⟩,
  ⟨3752595,4020760⟩,
  ⟨3752543,4020712⟩,
  ⟨3752491,4020664⟩
]

theorem screenB541500Block09728_09760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09728 screenB541500Boundary09760 screenB541500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9728 screenB541500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09760_09792 : List CellEndpoint := [
  ⟨3752439,4020616⟩,
  ⟨3752387,4020567⟩,
  ⟨3752335,4020519⟩,
  ⟨3752282,4020471⟩,
  ⟨3752230,4020423⟩,
  ⟨3752178,4020374⟩,
  ⟨3752126,4020326⟩,
  ⟨3752074,4020278⟩,
  ⟨3752022,4020230⟩,
  ⟨3751970,4020181⟩,
  ⟨3751918,4020133⟩,
  ⟨3751866,4020085⟩,
  ⟨3751814,4020037⟩,
  ⟨3751762,4019988⟩,
  ⟨3751710,4019940⟩,
  ⟨3751658,4019892⟩,
  ⟨3751606,4019844⟩,
  ⟨3751554,4019796⟩,
  ⟨3751502,4019747⟩,
  ⟨3751450,4019699⟩,
  ⟨3751398,4019651⟩,
  ⟨3751346,4019603⟩,
  ⟨3751294,4019555⟩,
  ⟨3751242,4019507⟩,
  ⟨3751190,4019458⟩,
  ⟨3751138,4019410⟩,
  ⟨3751086,4019362⟩,
  ⟨3751034,4019314⟩,
  ⟨3750982,4019266⟩,
  ⟨3750930,4019218⟩,
  ⟨3750878,4019170⟩,
  ⟨3750826,4019121⟩
]

theorem screenB541500Block09760_09792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09760 screenB541500Boundary09792 screenB541500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9760 screenB541500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09792_09824 : List CellEndpoint := [
  ⟨3750774,4019073⟩,
  ⟨3750722,4019025⟩,
  ⟨3750670,4018977⟩,
  ⟨3750618,4018929⟩,
  ⟨3750566,4018881⟩,
  ⟨3750514,4018833⟩,
  ⟨3750462,4018785⟩,
  ⟨3750410,4018736⟩,
  ⟨3750358,4018688⟩,
  ⟨3750306,4018640⟩,
  ⟨3750254,4018592⟩,
  ⟨3750202,4018544⟩,
  ⟨3750151,4018496⟩,
  ⟨3750099,4018448⟩,
  ⟨3750047,4018400⟩,
  ⟨3749995,4018352⟩,
  ⟨3749943,4018304⟩,
  ⟨3749891,4018256⟩,
  ⟨3749839,4018208⟩,
  ⟨3749787,4018160⟩,
  ⟨3749735,4018112⟩,
  ⟨3749684,4018064⟩,
  ⟨3749632,4018015⟩,
  ⟨3749580,4017967⟩,
  ⟨3749528,4017919⟩,
  ⟨3749476,4017871⟩,
  ⟨3749424,4017823⟩,
  ⟨3749372,4017775⟩,
  ⟨3749321,4017727⟩,
  ⟨3749269,4017679⟩,
  ⟨3749217,4017631⟩,
  ⟨3749165,4017583⟩
]

theorem screenB541500Block09792_09824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09792 screenB541500Boundary09824 screenB541500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9792 screenB541500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09824_09856 : List CellEndpoint := [
  ⟨3749113,4017535⟩,
  ⟨3749061,4017487⟩,
  ⟨3749010,4017439⟩,
  ⟨3748958,4017391⟩,
  ⟨3748906,4017343⟩,
  ⟨3748854,4017295⟩,
  ⟨3748802,4017248⟩,
  ⟨3748751,4017200⟩,
  ⟨3748699,4017152⟩,
  ⟨3748647,4017104⟩,
  ⟨3748595,4017056⟩,
  ⟨3748543,4017008⟩,
  ⟨3748492,4016960⟩,
  ⟨3748440,4016912⟩,
  ⟨3748388,4016864⟩,
  ⟨3748336,4016816⟩,
  ⟨3748285,4016768⟩,
  ⟨3748233,4016720⟩,
  ⟨3748181,4016672⟩,
  ⟨3748129,4016624⟩,
  ⟨3748078,4016576⟩,
  ⟨3748026,4016529⟩,
  ⟨3747974,4016481⟩,
  ⟨3747922,4016433⟩,
  ⟨3747871,4016385⟩,
  ⟨3747819,4016337⟩,
  ⟨3747767,4016289⟩,
  ⟨3747716,4016241⟩,
  ⟨3747664,4016193⟩,
  ⟨3747612,4016146⟩,
  ⟨3747560,4016098⟩,
  ⟨3747509,4016050⟩
]

theorem screenB541500Block09824_09856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09824 screenB541500Boundary09856 screenB541500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9824 screenB541500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09856_09888 : List CellEndpoint := [
  ⟨3747457,4016002⟩,
  ⟨3747405,4015954⟩,
  ⟨3747354,4015906⟩,
  ⟨3747302,4015858⟩,
  ⟨3747250,4015811⟩,
  ⟨3747199,4015763⟩,
  ⟨3747147,4015715⟩,
  ⟨3747095,4015667⟩,
  ⟨3747044,4015619⟩,
  ⟨3746992,4015572⟩,
  ⟨3746940,4015524⟩,
  ⟨3746889,4015476⟩,
  ⟨3746837,4015428⟩,
  ⟨3746785,4015380⟩,
  ⟨3746734,4015333⟩,
  ⟨3746682,4015285⟩,
  ⟨3746631,4015237⟩,
  ⟨3746579,4015189⟩,
  ⟨3746527,4015141⟩,
  ⟨3746476,4015094⟩,
  ⟨3746424,4015046⟩,
  ⟨3746373,4014998⟩,
  ⟨3746321,4014950⟩,
  ⟨3746269,4014903⟩,
  ⟨3746218,4014855⟩,
  ⟨3746166,4014807⟩,
  ⟨3746115,4014759⟩,
  ⟨3746063,4014712⟩,
  ⟨3746011,4014664⟩,
  ⟨3745960,4014616⟩,
  ⟨3745908,4014568⟩,
  ⟨3745857,4014521⟩
]

theorem screenB541500Block09856_09888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09856 screenB541500Boundary09888 screenB541500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9856 screenB541500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09888_09920 : List CellEndpoint := [
  ⟨3745805,4014473⟩,
  ⟨3745754,4014425⟩,
  ⟨3745702,4014378⟩,
  ⟨3745651,4014330⟩,
  ⟨3745599,4014282⟩,
  ⟨3745547,4014235⟩,
  ⟨3745496,4014187⟩,
  ⟨3745444,4014139⟩,
  ⟨3745393,4014091⟩,
  ⟨3745341,4014044⟩,
  ⟨3745290,4013996⟩,
  ⟨3745238,4013948⟩,
  ⟨3745187,4013901⟩,
  ⟨3745135,4013853⟩,
  ⟨3745084,4013805⟩,
  ⟨3745032,4013758⟩,
  ⟨3744981,4013710⟩,
  ⟨3744929,4013663⟩,
  ⟨3744878,4013615⟩,
  ⟨3744826,4013567⟩,
  ⟨3744775,4013520⟩,
  ⟨3744724,4013472⟩,
  ⟨3744672,4013424⟩,
  ⟨3744621,4013377⟩,
  ⟨3744569,4013329⟩,
  ⟨3744518,4013282⟩,
  ⟨3744466,4013234⟩,
  ⟨3744415,4013186⟩,
  ⟨3744363,4013139⟩,
  ⟨3744312,4013091⟩,
  ⟨3744261,4013044⟩,
  ⟨3744209,4012996⟩
]

theorem screenB541500Block09888_09920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09888 screenB541500Boundary09920 screenB541500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9888 screenB541500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09920_09952 : List CellEndpoint := [
  ⟨3744158,4012948⟩,
  ⟨3744106,4012901⟩,
  ⟨3744055,4012853⟩,
  ⟨3744004,4012806⟩,
  ⟨3743952,4012758⟩,
  ⟨3743901,4012711⟩,
  ⟨3743849,4012663⟩,
  ⟨3743798,4012616⟩,
  ⟨3743747,4012568⟩,
  ⟨3743695,4012520⟩,
  ⟨3743644,4012473⟩,
  ⟨3743593,4012425⟩,
  ⟨3743541,4012378⟩,
  ⟨3743490,4012330⟩,
  ⟨3743438,4012283⟩,
  ⟨3743387,4012235⟩,
  ⟨3743336,4012188⟩,
  ⟨3743284,4012140⟩,
  ⟨3743233,4012093⟩,
  ⟨3743182,4012045⟩,
  ⟨3743130,4011998⟩,
  ⟨3743079,4011950⟩,
  ⟨3743028,4011903⟩,
  ⟨3742976,4011855⟩,
  ⟨3742925,4011808⟩,
  ⟨3742874,4011760⟩,
  ⟨3742822,4011713⟩,
  ⟨3742771,4011666⟩,
  ⟨3742720,4011618⟩,
  ⟨3742669,4011571⟩,
  ⟨3742617,4011523⟩,
  ⟨3742566,4011476⟩
]

theorem screenB541500Block09920_09952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09920 screenB541500Boundary09952 screenB541500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9920 screenB541500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09952_09984 : List CellEndpoint := [
  ⟨3742515,4011428⟩,
  ⟨3742463,4011381⟩,
  ⟨3742412,4011333⟩,
  ⟨3742361,4011286⟩,
  ⟨3742310,4011239⟩,
  ⟨3742258,4011191⟩,
  ⟨3742207,4011144⟩,
  ⟨3742156,4011096⟩,
  ⟨3742105,4011049⟩,
  ⟨3742053,4011002⟩,
  ⟨3742002,4010954⟩,
  ⟨3741951,4010907⟩,
  ⟨3741900,4010859⟩,
  ⟨3741848,4010812⟩,
  ⟨3741797,4010765⟩,
  ⟨3741746,4010717⟩,
  ⟨3741695,4010670⟩,
  ⟨3741644,4010623⟩,
  ⟨3741592,4010575⟩,
  ⟨3741541,4010528⟩,
  ⟨3741490,4010480⟩,
  ⟨3741439,4010433⟩,
  ⟨3741388,4010386⟩,
  ⟨3741336,4010338⟩,
  ⟨3741285,4010291⟩,
  ⟨3741234,4010244⟩,
  ⟨3741183,4010196⟩,
  ⟨3741132,4010149⟩,
  ⟨3741080,4010102⟩,
  ⟨3741029,4010054⟩,
  ⟨3740978,4010007⟩,
  ⟨3740927,4009960⟩
]

theorem screenB541500Block09952_09984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09952 screenB541500Boundary09984 screenB541500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9952 screenB541500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09984_10016 : List CellEndpoint := [
  ⟨3740876,4009913⟩,
  ⟨3740825,4009865⟩,
  ⟨3740774,4009818⟩,
  ⟨3740722,4009771⟩,
  ⟨3740671,4009723⟩,
  ⟨3740620,4009676⟩,
  ⟨3740569,4009629⟩,
  ⟨3740518,4009582⟩,
  ⟨3740467,4009534⟩,
  ⟨3740416,4009487⟩,
  ⟨3740365,4009440⟩,
  ⟨3740314,4009392⟩,
  ⟨3740262,4009345⟩,
  ⟨3740211,4009298⟩,
  ⟨3740160,4009251⟩,
  ⟨3740109,4009203⟩,
  ⟨3740058,4009156⟩,
  ⟨3740007,4009109⟩,
  ⟨3739956,4009062⟩,
  ⟨3739905,4009015⟩,
  ⟨3739854,4008967⟩,
  ⟨3739803,4008920⟩,
  ⟨3739752,4008873⟩,
  ⟨3739701,4008826⟩,
  ⟨3739650,4008779⟩,
  ⟨3739599,4008731⟩,
  ⟨3739548,4008684⟩,
  ⟨3739497,4008637⟩,
  ⟨3739446,4008590⟩,
  ⟨3739395,4008543⟩,
  ⟨3739343,4008495⟩,
  ⟨3739292,4008448⟩
]

theorem screenB541500Block09984_10016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09984 screenB541500Boundary10016 screenB541500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9984 screenB541500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10016_10048 : List CellEndpoint := [
  ⟨3739241,4008401⟩,
  ⟨3739190,4008354⟩,
  ⟨3739139,4008307⟩,
  ⟨3739088,4008260⟩,
  ⟨3739037,4008212⟩,
  ⟨3738987,4008165⟩,
  ⟨3738936,4008118⟩,
  ⟨3738885,4008071⟩,
  ⟨3738834,4008024⟩,
  ⟨3738783,4007977⟩,
  ⟨3738732,4007930⟩,
  ⟨3738681,4007883⟩,
  ⟨3738630,4007835⟩,
  ⟨3738579,4007788⟩,
  ⟨3738528,4007741⟩,
  ⟨3738477,4007694⟩,
  ⟨3738426,4007647⟩,
  ⟨3738375,4007600⟩,
  ⟨3738324,4007553⟩,
  ⟨3738273,4007506⟩,
  ⟨3738222,4007459⟩,
  ⟨3738171,4007412⟩,
  ⟨3738120,4007364⟩,
  ⟨3738069,4007317⟩,
  ⟨3738018,4007270⟩,
  ⟨3737968,4007223⟩,
  ⟨3737917,4007176⟩,
  ⟨3737866,4007129⟩,
  ⟨3737815,4007082⟩,
  ⟨3737764,4007035⟩,
  ⟨3737713,4006988⟩,
  ⟨3737662,4006941⟩
]

theorem screenB541500Block10016_10048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10016 screenB541500Boundary10048 screenB541500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10016 screenB541500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10048_10080 : List CellEndpoint := [
  ⟨3737611,4006894⟩,
  ⟨3737560,4006847⟩,
  ⟨3737510,4006800⟩,
  ⟨3737459,4006753⟩,
  ⟨3737408,4006706⟩,
  ⟨3737357,4006659⟩,
  ⟨3737306,4006612⟩,
  ⟨3737255,4006565⟩,
  ⟨3737204,4006518⟩,
  ⟨3737153,4006471⟩,
  ⟨3737103,4006424⟩,
  ⟨3737052,4006377⟩,
  ⟨3737001,4006330⟩,
  ⟨3736950,4006283⟩,
  ⟨3736899,4006236⟩,
  ⟨3736848,4006189⟩,
  ⟨3736798,4006142⟩,
  ⟨3736747,4006095⟩,
  ⟨3736696,4006048⟩,
  ⟨3736645,4006001⟩,
  ⟨3736594,4005954⟩,
  ⟨3736544,4005907⟩,
  ⟨3736493,4005860⟩,
  ⟨3736442,4005813⟩,
  ⟨3736391,4005766⟩,
  ⟨3736340,4005719⟩,
  ⟨3736290,4005673⟩,
  ⟨3736239,4005626⟩,
  ⟨3736188,4005579⟩,
  ⟨3736137,4005532⟩,
  ⟨3736087,4005485⟩,
  ⟨3736036,4005438⟩
]

theorem screenB541500Block10048_10080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10048 screenB541500Boundary10080 screenB541500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10048 screenB541500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10080_10112 : List CellEndpoint := [
  ⟨3735985,4005391⟩,
  ⟨3735934,4005344⟩,
  ⟨3735884,4005297⟩,
  ⟨3735833,4005250⟩,
  ⟨3735782,4005204⟩,
  ⟨3735731,4005157⟩,
  ⟨3735681,4005110⟩,
  ⟨3735630,4005063⟩,
  ⟨3735579,4005016⟩,
  ⟨3735529,4004969⟩,
  ⟨3735478,4004922⟩,
  ⟨3735427,4004875⟩,
  ⟨3735376,4004829⟩,
  ⟨3735326,4004782⟩,
  ⟨3735275,4004735⟩,
  ⟨3735224,4004688⟩,
  ⟨3735174,4004641⟩,
  ⟨3735123,4004594⟩,
  ⟨3735072,4004548⟩,
  ⟨3735022,4004501⟩,
  ⟨3734971,4004454⟩,
  ⟨3734920,4004407⟩,
  ⟨3734870,4004360⟩,
  ⟨3734819,4004314⟩,
  ⟨3734768,4004267⟩,
  ⟨3734718,4004220⟩,
  ⟨3734667,4004173⟩,
  ⟨3734616,4004126⟩,
  ⟨3734566,4004080⟩,
  ⟨3734515,4004033⟩,
  ⟨3734465,4003986⟩,
  ⟨3734414,4003939⟩
]

theorem screenB541500Block10080_10112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10080 screenB541500Boundary10112 screenB541500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10080 screenB541500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10112_10144 : List CellEndpoint := [
  ⟨3734363,4003892⟩,
  ⟨3734313,4003846⟩,
  ⟨3734262,4003799⟩,
  ⟨3734211,4003752⟩,
  ⟨3734161,4003705⟩,
  ⟨3734110,4003659⟩,
  ⟨3734060,4003612⟩,
  ⟨3734009,4003565⟩,
  ⟨3733958,4003518⟩,
  ⟨3733908,4003472⟩,
  ⟨3733857,4003425⟩,
  ⟨3733807,4003378⟩,
  ⟨3733756,4003332⟩,
  ⟨3733706,4003285⟩,
  ⟨3733655,4003238⟩,
  ⟨3733605,4003191⟩,
  ⟨3733554,4003145⟩,
  ⟨3733503,4003098⟩,
  ⟨3733453,4003051⟩,
  ⟨3733402,4003005⟩,
  ⟨3733352,4002958⟩,
  ⟨3733301,4002911⟩,
  ⟨3733251,4002865⟩,
  ⟨3733200,4002818⟩,
  ⟨3733150,4002771⟩,
  ⟨3733099,4002725⟩,
  ⟨3733049,4002678⟩,
  ⟨3732998,4002631⟩,
  ⟨3732948,4002585⟩,
  ⟨3732897,4002538⟩,
  ⟨3732847,4002491⟩,
  ⟨3732796,4002445⟩
]

theorem screenB541500Block10112_10144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10112 screenB541500Boundary10144 screenB541500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10112 screenB541500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10144_10176 : List CellEndpoint := [
  ⟨3732746,4002398⟩,
  ⟨3732695,4002351⟩,
  ⟨3732645,4002305⟩,
  ⟨3732594,4002258⟩,
  ⟨3732544,4002212⟩,
  ⟨3732493,4002165⟩,
  ⟨3732443,4002118⟩,
  ⟨3732392,4002072⟩,
  ⟨3732342,4002025⟩,
  ⟨3732292,4001979⟩,
  ⟨3732241,4001932⟩,
  ⟨3732191,4001885⟩,
  ⟨3732140,4001839⟩,
  ⟨3732090,4001792⟩,
  ⟨3732039,4001746⟩,
  ⟨3731989,4001699⟩,
  ⟨3731939,4001652⟩,
  ⟨3731888,4001606⟩,
  ⟨3731838,4001559⟩,
  ⟨3731787,4001513⟩,
  ⟨3731737,4001466⟩,
  ⟨3731687,4001420⟩,
  ⟨3731636,4001373⟩,
  ⟨3731586,4001327⟩,
  ⟨3731535,4001280⟩,
  ⟨3731485,4001234⟩,
  ⟨3731435,4001187⟩,
  ⟨3731384,4001140⟩,
  ⟨3731334,4001094⟩,
  ⟨3731283,4001047⟩,
  ⟨3731233,4001001⟩,
  ⟨3731183,4000954⟩
]

theorem screenB541500Block10144_10176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10144 screenB541500Boundary10176 screenB541500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10144 screenB541500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10176_10208 : List CellEndpoint := [
  ⟨3731132,4000908⟩,
  ⟨3731082,4000861⟩,
  ⟨3731032,4000815⟩,
  ⟨3730981,4000768⟩,
  ⟨3730931,4000722⟩,
  ⟨3730881,4000675⟩,
  ⟨3730830,4000629⟩,
  ⟨3730780,4000582⟩,
  ⟨3730730,4000536⟩,
  ⟨3730679,4000490⟩,
  ⟨3730629,4000443⟩,
  ⟨3730579,4000397⟩,
  ⟨3730528,4000350⟩,
  ⟨3730478,4000304⟩,
  ⟨3730428,4000257⟩,
  ⟨3730377,4000211⟩,
  ⟨3730327,4000164⟩,
  ⟨3730277,4000118⟩,
  ⟨3730226,4000072⟩,
  ⟨3730176,4000025⟩,
  ⟨3730126,3999979⟩,
  ⟨3730076,3999932⟩,
  ⟨3730025,3999886⟩,
  ⟨3729975,3999839⟩,
  ⟨3729925,3999793⟩,
  ⟨3729875,3999747⟩,
  ⟨3729824,3999700⟩,
  ⟨3729774,3999654⟩,
  ⟨3729724,3999607⟩,
  ⟨3729674,3999561⟩,
  ⟨3729623,3999515⟩,
  ⟨3729573,3999468⟩
]

theorem screenB541500Block10176_10208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10176 screenB541500Boundary10208 screenB541500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10176 screenB541500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10208_10240 : List CellEndpoint := [
  ⟨3729523,3999422⟩,
  ⟨3729473,3999376⟩,
  ⟨3729422,3999329⟩,
  ⟨3729372,3999283⟩,
  ⟨3729322,3999236⟩,
  ⟨3729272,3999190⟩,
  ⟨3729222,3999144⟩,
  ⟨3729171,3999097⟩,
  ⟨3729121,3999051⟩,
  ⟨3729071,3999005⟩,
  ⟨3729021,3998958⟩,
  ⟨3728971,3998912⟩,
  ⟨3728920,3998866⟩,
  ⟨3728870,3998819⟩,
  ⟨3728820,3998773⟩,
  ⟨3728770,3998727⟩,
  ⟨3728720,3998680⟩,
  ⟨3728669,3998634⟩,
  ⟨3728619,3998588⟩,
  ⟨3728569,3998542⟩,
  ⟨3728519,3998495⟩,
  ⟨3728469,3998449⟩,
  ⟨3728419,3998403⟩,
  ⟨3728369,3998356⟩,
  ⟨3728318,3998310⟩,
  ⟨3728268,3998264⟩,
  ⟨3728218,3998218⟩,
  ⟨3728168,3998171⟩,
  ⟨3728118,3998125⟩,
  ⟨3728068,3998079⟩,
  ⟨3728018,3998033⟩,
  ⟨3727968,3997986⟩
]

theorem screenB541500Block10208_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10208 screenB541500Boundary10240 screenB541500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10208 screenB541500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09216_09280 : List CellEndpoint := screenB541500Rows09216_09248++screenB541500Rows09248_09280
theorem screenB541500Block09216_09280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary09280 screenB541500Rows09216_09280 :=
  screenB541500Block09216_09248.append screenB541500Block09248_09280

def screenB541500Rows09280_09344 : List CellEndpoint := screenB541500Rows09280_09312++screenB541500Rows09312_09344
theorem screenB541500Block09280_09344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09280 screenB541500Boundary09344 screenB541500Rows09280_09344 :=
  screenB541500Block09280_09312.append screenB541500Block09312_09344

def screenB541500Rows09216_09344 : List CellEndpoint := screenB541500Rows09216_09280++screenB541500Rows09280_09344
theorem screenB541500Block09216_09344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary09344 screenB541500Rows09216_09344 :=
  screenB541500Block09216_09280.append screenB541500Block09280_09344

def screenB541500Rows09344_09408 : List CellEndpoint := screenB541500Rows09344_09376++screenB541500Rows09376_09408
theorem screenB541500Block09344_09408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09344 screenB541500Boundary09408 screenB541500Rows09344_09408 :=
  screenB541500Block09344_09376.append screenB541500Block09376_09408

def screenB541500Rows09408_09472 : List CellEndpoint := screenB541500Rows09408_09440++screenB541500Rows09440_09472
theorem screenB541500Block09408_09472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09408 screenB541500Boundary09472 screenB541500Rows09408_09472 :=
  screenB541500Block09408_09440.append screenB541500Block09440_09472

def screenB541500Rows09344_09472 : List CellEndpoint := screenB541500Rows09344_09408++screenB541500Rows09408_09472
theorem screenB541500Block09344_09472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09344 screenB541500Boundary09472 screenB541500Rows09344_09472 :=
  screenB541500Block09344_09408.append screenB541500Block09408_09472

def screenB541500Rows09216_09472 : List CellEndpoint := screenB541500Rows09216_09344++screenB541500Rows09344_09472
theorem screenB541500Block09216_09472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary09472 screenB541500Rows09216_09472 :=
  screenB541500Block09216_09344.append screenB541500Block09344_09472

def screenB541500Rows09472_09536 : List CellEndpoint := screenB541500Rows09472_09504++screenB541500Rows09504_09536
theorem screenB541500Block09472_09536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09472 screenB541500Boundary09536 screenB541500Rows09472_09536 :=
  screenB541500Block09472_09504.append screenB541500Block09504_09536

def screenB541500Rows09536_09600 : List CellEndpoint := screenB541500Rows09536_09568++screenB541500Rows09568_09600
theorem screenB541500Block09536_09600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09536 screenB541500Boundary09600 screenB541500Rows09536_09600 :=
  screenB541500Block09536_09568.append screenB541500Block09568_09600

def screenB541500Rows09472_09600 : List CellEndpoint := screenB541500Rows09472_09536++screenB541500Rows09536_09600
theorem screenB541500Block09472_09600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09472 screenB541500Boundary09600 screenB541500Rows09472_09600 :=
  screenB541500Block09472_09536.append screenB541500Block09536_09600

def screenB541500Rows09600_09664 : List CellEndpoint := screenB541500Rows09600_09632++screenB541500Rows09632_09664
theorem screenB541500Block09600_09664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09600 screenB541500Boundary09664 screenB541500Rows09600_09664 :=
  screenB541500Block09600_09632.append screenB541500Block09632_09664

def screenB541500Rows09664_09728 : List CellEndpoint := screenB541500Rows09664_09696++screenB541500Rows09696_09728
theorem screenB541500Block09664_09728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09664 screenB541500Boundary09728 screenB541500Rows09664_09728 :=
  screenB541500Block09664_09696.append screenB541500Block09696_09728

def screenB541500Rows09600_09728 : List CellEndpoint := screenB541500Rows09600_09664++screenB541500Rows09664_09728
theorem screenB541500Block09600_09728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09600 screenB541500Boundary09728 screenB541500Rows09600_09728 :=
  screenB541500Block09600_09664.append screenB541500Block09664_09728

def screenB541500Rows09472_09728 : List CellEndpoint := screenB541500Rows09472_09600++screenB541500Rows09600_09728
theorem screenB541500Block09472_09728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09472 screenB541500Boundary09728 screenB541500Rows09472_09728 :=
  screenB541500Block09472_09600.append screenB541500Block09600_09728

def screenB541500Rows09216_09728 : List CellEndpoint := screenB541500Rows09216_09472++screenB541500Rows09472_09728
theorem screenB541500Block09216_09728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary09728 screenB541500Rows09216_09728 :=
  screenB541500Block09216_09472.append screenB541500Block09472_09728

def screenB541500Rows09728_09792 : List CellEndpoint := screenB541500Rows09728_09760++screenB541500Rows09760_09792
theorem screenB541500Block09728_09792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09728 screenB541500Boundary09792 screenB541500Rows09728_09792 :=
  screenB541500Block09728_09760.append screenB541500Block09760_09792

def screenB541500Rows09792_09856 : List CellEndpoint := screenB541500Rows09792_09824++screenB541500Rows09824_09856
theorem screenB541500Block09792_09856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09792 screenB541500Boundary09856 screenB541500Rows09792_09856 :=
  screenB541500Block09792_09824.append screenB541500Block09824_09856

def screenB541500Rows09728_09856 : List CellEndpoint := screenB541500Rows09728_09792++screenB541500Rows09792_09856
theorem screenB541500Block09728_09856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09728 screenB541500Boundary09856 screenB541500Rows09728_09856 :=
  screenB541500Block09728_09792.append screenB541500Block09792_09856

def screenB541500Rows09856_09920 : List CellEndpoint := screenB541500Rows09856_09888++screenB541500Rows09888_09920
theorem screenB541500Block09856_09920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09856 screenB541500Boundary09920 screenB541500Rows09856_09920 :=
  screenB541500Block09856_09888.append screenB541500Block09888_09920

def screenB541500Rows09920_09984 : List CellEndpoint := screenB541500Rows09920_09952++screenB541500Rows09952_09984
theorem screenB541500Block09920_09984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09920 screenB541500Boundary09984 screenB541500Rows09920_09984 :=
  screenB541500Block09920_09952.append screenB541500Block09952_09984

def screenB541500Rows09856_09984 : List CellEndpoint := screenB541500Rows09856_09920++screenB541500Rows09920_09984
theorem screenB541500Block09856_09984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09856 screenB541500Boundary09984 screenB541500Rows09856_09984 :=
  screenB541500Block09856_09920.append screenB541500Block09920_09984

def screenB541500Rows09728_09984 : List CellEndpoint := screenB541500Rows09728_09856++screenB541500Rows09856_09984
theorem screenB541500Block09728_09984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09728 screenB541500Boundary09984 screenB541500Rows09728_09984 :=
  screenB541500Block09728_09856.append screenB541500Block09856_09984

def screenB541500Rows09984_10048 : List CellEndpoint := screenB541500Rows09984_10016++screenB541500Rows10016_10048
theorem screenB541500Block09984_10048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09984 screenB541500Boundary10048 screenB541500Rows09984_10048 :=
  screenB541500Block09984_10016.append screenB541500Block10016_10048

def screenB541500Rows10048_10112 : List CellEndpoint := screenB541500Rows10048_10080++screenB541500Rows10080_10112
theorem screenB541500Block10048_10112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10048 screenB541500Boundary10112 screenB541500Rows10048_10112 :=
  screenB541500Block10048_10080.append screenB541500Block10080_10112

def screenB541500Rows09984_10112 : List CellEndpoint := screenB541500Rows09984_10048++screenB541500Rows10048_10112
theorem screenB541500Block09984_10112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09984 screenB541500Boundary10112 screenB541500Rows09984_10112 :=
  screenB541500Block09984_10048.append screenB541500Block10048_10112

def screenB541500Rows10112_10176 : List CellEndpoint := screenB541500Rows10112_10144++screenB541500Rows10144_10176
theorem screenB541500Block10112_10176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10112 screenB541500Boundary10176 screenB541500Rows10112_10176 :=
  screenB541500Block10112_10144.append screenB541500Block10144_10176

def screenB541500Rows10176_10240 : List CellEndpoint := screenB541500Rows10176_10208++screenB541500Rows10208_10240
theorem screenB541500Block10176_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10176 screenB541500Boundary10240 screenB541500Rows10176_10240 :=
  screenB541500Block10176_10208.append screenB541500Block10208_10240

def screenB541500Rows10112_10240 : List CellEndpoint := screenB541500Rows10112_10176++screenB541500Rows10176_10240
theorem screenB541500Block10112_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10112 screenB541500Boundary10240 screenB541500Rows10112_10240 :=
  screenB541500Block10112_10176.append screenB541500Block10176_10240

def screenB541500Rows09984_10240 : List CellEndpoint := screenB541500Rows09984_10112++screenB541500Rows10112_10240
theorem screenB541500Block09984_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09984 screenB541500Boundary10240 screenB541500Rows09984_10240 :=
  screenB541500Block09984_10112.append screenB541500Block10112_10240

def screenB541500Rows09728_10240 : List CellEndpoint := screenB541500Rows09728_09984++screenB541500Rows09984_10240
theorem screenB541500Block09728_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09728 screenB541500Boundary10240 screenB541500Rows09728_10240 :=
  screenB541500Block09728_09984.append screenB541500Block09984_10240

def screenB541500Rows09216_10240 : List CellEndpoint := screenB541500Rows09216_09728++screenB541500Rows09728_10240
theorem screenB541500Block09216_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09216 screenB541500Boundary10240 screenB541500Rows09216_10240 :=
  screenB541500Block09216_09728.append screenB541500Block09728_10240

end V8.RealModel.ScreenGrid
