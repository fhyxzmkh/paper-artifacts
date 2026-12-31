import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows10752_10784 : List CellEndpoint := [
  ⟨3701010,3973159⟩,
  ⟨3700962,3973114⟩,
  ⟨3700913,3973070⟩,
  ⟨3700865,3973026⟩,
  ⟨3700817,3972981⟩,
  ⟨3700769,3972937⟩,
  ⟨3700721,3972893⟩,
  ⟨3700673,3972849⟩,
  ⟨3700624,3972804⟩,
  ⟨3700576,3972760⟩,
  ⟨3700528,3972716⟩,
  ⟨3700480,3972672⟩,
  ⟨3700432,3972627⟩,
  ⟨3700384,3972583⟩,
  ⟨3700335,3972539⟩,
  ⟨3700287,3972495⟩,
  ⟨3700239,3972450⟩,
  ⟨3700191,3972406⟩,
  ⟨3700143,3972362⟩,
  ⟨3700095,3972318⟩,
  ⟨3700047,3972274⟩,
  ⟨3699999,3972229⟩,
  ⟨3699950,3972185⟩,
  ⟨3699902,3972141⟩,
  ⟨3699854,3972097⟩,
  ⟨3699806,3972053⟩,
  ⟨3699758,3972008⟩,
  ⟨3699710,3971964⟩,
  ⟨3699662,3971920⟩,
  ⟨3699614,3971876⟩,
  ⟨3699566,3971832⟩,
  ⟨3699518,3971787⟩
]

theorem screenA537900Block10752_10784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10752 screenA537900Boundary10784 screenA537900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10752 screenA537900Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10784_10816 : List CellEndpoint := [
  ⟨3699470,3971743⟩,
  ⟨3699422,3971699⟩,
  ⟨3699373,3971655⟩,
  ⟨3699325,3971611⟩,
  ⟨3699277,3971567⟩,
  ⟨3699229,3971522⟩,
  ⟨3699181,3971478⟩,
  ⟨3699133,3971434⟩,
  ⟨3699085,3971390⟩,
  ⟨3699037,3971346⟩,
  ⟨3698989,3971302⟩,
  ⟨3698941,3971258⟩,
  ⟨3698893,3971213⟩,
  ⟨3698845,3971169⟩,
  ⟨3698797,3971125⟩,
  ⟨3698749,3971081⟩,
  ⟨3698701,3971037⟩,
  ⟨3698653,3970993⟩,
  ⟨3698605,3970949⟩,
  ⟨3698557,3970905⟩,
  ⟨3698509,3970861⟩,
  ⟨3698461,3970816⟩,
  ⟨3698413,3970772⟩,
  ⟨3698365,3970728⟩,
  ⟨3698317,3970684⟩,
  ⟨3698269,3970640⟩,
  ⟨3698221,3970596⟩,
  ⟨3698173,3970552⟩,
  ⟨3698125,3970508⟩,
  ⟨3698077,3970464⟩,
  ⟨3698029,3970420⟩,
  ⟨3697981,3970376⟩
]

theorem screenA537900Block10784_10816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10784 screenA537900Boundary10816 screenA537900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10784 screenA537900Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10816_10848 : List CellEndpoint := [
  ⟨3697933,3970332⟩,
  ⟨3697885,3970288⟩,
  ⟨3697837,3970244⟩,
  ⟨3697789,3970200⟩,
  ⟨3697741,3970155⟩,
  ⟨3697693,3970111⟩,
  ⟨3697645,3970067⟩,
  ⟨3697597,3970023⟩,
  ⟨3697549,3969979⟩,
  ⟨3697501,3969935⟩,
  ⟨3697453,3969891⟩,
  ⟨3697405,3969847⟩,
  ⟨3697358,3969803⟩,
  ⟨3697310,3969759⟩,
  ⟨3697262,3969715⟩,
  ⟨3697214,3969671⟩,
  ⟨3697166,3969627⟩,
  ⟨3697118,3969583⟩,
  ⟨3697070,3969539⟩,
  ⟨3697022,3969495⟩,
  ⟨3696974,3969451⟩,
  ⟨3696926,3969407⟩,
  ⟨3696878,3969363⟩,
  ⟨3696831,3969319⟩,
  ⟨3696783,3969275⟩,
  ⟨3696735,3969231⟩,
  ⟨3696687,3969187⟩,
  ⟨3696639,3969144⟩,
  ⟨3696591,3969100⟩,
  ⟨3696543,3969056⟩,
  ⟨3696495,3969012⟩,
  ⟨3696448,3968968⟩
]

theorem screenA537900Block10816_10848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10816 screenA537900Boundary10848 screenA537900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10816 screenA537900Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10848_10880 : List CellEndpoint := [
  ⟨3696400,3968924⟩,
  ⟨3696352,3968880⟩,
  ⟨3696304,3968836⟩,
  ⟨3696256,3968792⟩,
  ⟨3696208,3968748⟩,
  ⟨3696160,3968704⟩,
  ⟨3696113,3968660⟩,
  ⟨3696065,3968616⟩,
  ⟨3696017,3968572⟩,
  ⟨3695969,3968528⟩,
  ⟨3695921,3968485⟩,
  ⟨3695874,3968441⟩,
  ⟨3695826,3968397⟩,
  ⟨3695778,3968353⟩,
  ⟨3695730,3968309⟩,
  ⟨3695682,3968265⟩,
  ⟨3695634,3968221⟩,
  ⟨3695587,3968177⟩,
  ⟨3695539,3968133⟩,
  ⟨3695491,3968090⟩,
  ⟨3695443,3968046⟩,
  ⟨3695396,3968002⟩,
  ⟨3695348,3967958⟩,
  ⟨3695300,3967914⟩,
  ⟨3695252,3967870⟩,
  ⟨3695204,3967826⟩,
  ⟨3695157,3967783⟩,
  ⟨3695109,3967739⟩,
  ⟨3695061,3967695⟩,
  ⟨3695013,3967651⟩,
  ⟨3694966,3967607⟩,
  ⟨3694918,3967563⟩
]

theorem screenA537900Block10848_10880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10848 screenA537900Boundary10880 screenA537900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10848 screenA537900Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10880_10912 : List CellEndpoint := [
  ⟨3694870,3967520⟩,
  ⟨3694822,3967476⟩,
  ⟨3694775,3967432⟩,
  ⟨3694727,3967388⟩,
  ⟨3694679,3967344⟩,
  ⟨3694632,3967301⟩,
  ⟨3694584,3967257⟩,
  ⟨3694536,3967213⟩,
  ⟨3694488,3967169⟩,
  ⟨3694441,3967125⟩,
  ⟨3694393,3967082⟩,
  ⟨3694345,3967038⟩,
  ⟨3694298,3966994⟩,
  ⟨3694250,3966950⟩,
  ⟨3694202,3966906⟩,
  ⟨3694155,3966863⟩,
  ⟨3694107,3966819⟩,
  ⟨3694059,3966775⟩,
  ⟨3694012,3966731⟩,
  ⟨3693964,3966688⟩,
  ⟨3693916,3966644⟩,
  ⟨3693869,3966600⟩,
  ⟨3693821,3966556⟩,
  ⟨3693773,3966513⟩,
  ⟨3693726,3966469⟩,
  ⟨3693678,3966425⟩,
  ⟨3693630,3966381⟩,
  ⟨3693583,3966338⟩,
  ⟨3693535,3966294⟩,
  ⟨3693487,3966250⟩,
  ⟨3693440,3966207⟩,
  ⟨3693392,3966163⟩
]

theorem screenA537900Block10880_10912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10880 screenA537900Boundary10912 screenA537900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10880 screenA537900Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10912_10944 : List CellEndpoint := [
  ⟨3693345,3966119⟩,
  ⟨3693297,3966075⟩,
  ⟨3693249,3966032⟩,
  ⟨3693202,3965988⟩,
  ⟨3693154,3965944⟩,
  ⟨3693106,3965901⟩,
  ⟨3693059,3965857⟩,
  ⟨3693011,3965813⟩,
  ⟨3692964,3965770⟩,
  ⟨3692916,3965726⟩,
  ⟨3692868,3965682⟩,
  ⟨3692821,3965639⟩,
  ⟨3692773,3965595⟩,
  ⟨3692726,3965551⟩,
  ⟨3692678,3965508⟩,
  ⟨3692631,3965464⟩,
  ⟨3692583,3965420⟩,
  ⟨3692535,3965377⟩,
  ⟨3692488,3965333⟩,
  ⟨3692440,3965289⟩,
  ⟨3692393,3965246⟩,
  ⟨3692345,3965202⟩,
  ⟨3692298,3965158⟩,
  ⟨3692250,3965115⟩,
  ⟨3692203,3965071⟩,
  ⟨3692155,3965027⟩,
  ⟨3692107,3964984⟩,
  ⟨3692060,3964940⟩,
  ⟨3692012,3964897⟩,
  ⟨3691965,3964853⟩,
  ⟨3691917,3964809⟩,
  ⟨3691870,3964766⟩
]

theorem screenA537900Block10912_10944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10912 screenA537900Boundary10944 screenA537900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10912 screenA537900Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10944_10976 : List CellEndpoint := [
  ⟨3691822,3964722⟩,
  ⟨3691775,3964679⟩,
  ⟨3691727,3964635⟩,
  ⟨3691680,3964591⟩,
  ⟨3691632,3964548⟩,
  ⟨3691585,3964504⟩,
  ⟨3691537,3964461⟩,
  ⟨3691490,3964417⟩,
  ⟨3691442,3964374⟩,
  ⟨3691395,3964330⟩,
  ⟨3691347,3964286⟩,
  ⟨3691300,3964243⟩,
  ⟨3691252,3964199⟩,
  ⟨3691205,3964156⟩,
  ⟨3691158,3964112⟩,
  ⟨3691110,3964069⟩,
  ⟨3691063,3964025⟩,
  ⟨3691015,3963982⟩,
  ⟨3690968,3963938⟩,
  ⟨3690920,3963895⟩,
  ⟨3690873,3963851⟩,
  ⟨3690825,3963808⟩,
  ⟨3690778,3963764⟩,
  ⟨3690730,3963720⟩,
  ⟨3690683,3963677⟩,
  ⟨3690636,3963633⟩,
  ⟨3690588,3963590⟩,
  ⟨3690541,3963546⟩,
  ⟨3690493,3963503⟩,
  ⟨3690446,3963459⟩,
  ⟨3690398,3963416⟩,
  ⟨3690351,3963372⟩
]

theorem screenA537900Block10944_10976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10944 screenA537900Boundary10976 screenA537900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10944 screenA537900Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10976_11008 : List CellEndpoint := [
  ⟨3690304,3963329⟩,
  ⟨3690256,3963286⟩,
  ⟨3690209,3963242⟩,
  ⟨3690161,3963199⟩,
  ⟨3690114,3963155⟩,
  ⟨3690067,3963112⟩,
  ⟨3690019,3963068⟩,
  ⟨3689972,3963025⟩,
  ⟨3689924,3962981⟩,
  ⟨3689877,3962938⟩,
  ⟨3689830,3962894⟩,
  ⟨3689782,3962851⟩,
  ⟨3689735,3962807⟩,
  ⟨3689688,3962764⟩,
  ⟨3689640,3962721⟩,
  ⟨3689593,3962677⟩,
  ⟨3689546,3962634⟩,
  ⟨3689498,3962590⟩,
  ⟨3689451,3962547⟩,
  ⟨3689404,3962504⟩,
  ⟨3689356,3962460⟩,
  ⟨3689309,3962417⟩,
  ⟨3689262,3962373⟩,
  ⟨3689214,3962330⟩,
  ⟨3689167,3962286⟩,
  ⟨3689120,3962243⟩,
  ⟨3689072,3962200⟩,
  ⟨3689025,3962156⟩,
  ⟨3688978,3962113⟩,
  ⟨3688930,3962070⟩,
  ⟨3688883,3962026⟩,
  ⟨3688836,3961983⟩
]

theorem screenA537900Block10976_11008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10976 screenA537900Boundary11008 screenA537900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10976 screenA537900Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11008_11040 : List CellEndpoint := [
  ⟨3688788,3961939⟩,
  ⟨3688741,3961896⟩,
  ⟨3688694,3961853⟩,
  ⟨3688647,3961809⟩,
  ⟨3688599,3961766⟩,
  ⟨3688552,3961723⟩,
  ⟨3688505,3961679⟩,
  ⟨3688458,3961636⟩,
  ⟨3688410,3961593⟩,
  ⟨3688363,3961549⟩,
  ⟨3688316,3961506⟩,
  ⟨3688268,3961463⟩,
  ⟨3688221,3961419⟩,
  ⟨3688174,3961376⟩,
  ⟨3688127,3961333⟩,
  ⟨3688079,3961289⟩,
  ⟨3688032,3961246⟩,
  ⟨3687985,3961203⟩,
  ⟨3687938,3961159⟩,
  ⟨3687891,3961116⟩,
  ⟨3687843,3961073⟩,
  ⟨3687796,3961029⟩,
  ⟨3687749,3960986⟩,
  ⟨3687702,3960943⟩,
  ⟨3687655,3960900⟩,
  ⟨3687607,3960856⟩,
  ⟨3687560,3960813⟩,
  ⟨3687513,3960770⟩,
  ⟨3687466,3960726⟩,
  ⟨3687419,3960683⟩,
  ⟨3687371,3960640⟩,
  ⟨3687324,3960597⟩
]

theorem screenA537900Block11008_11040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11008 screenA537900Boundary11040 screenA537900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11008 screenA537900Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11040_11072 : List CellEndpoint := [
  ⟨3687277,3960553⟩,
  ⟨3687230,3960510⟩,
  ⟨3687183,3960467⟩,
  ⟨3687135,3960424⟩,
  ⟨3687088,3960380⟩,
  ⟨3687041,3960337⟩,
  ⟨3686994,3960294⟩,
  ⟨3686947,3960251⟩,
  ⟨3686900,3960207⟩,
  ⟨3686852,3960164⟩,
  ⟨3686805,3960121⟩,
  ⟨3686758,3960078⟩,
  ⟨3686711,3960035⟩,
  ⟨3686664,3959991⟩,
  ⟨3686617,3959948⟩,
  ⟨3686570,3959905⟩,
  ⟨3686522,3959862⟩,
  ⟨3686475,3959819⟩,
  ⟨3686428,3959775⟩,
  ⟨3686381,3959732⟩,
  ⟨3686334,3959689⟩,
  ⟨3686287,3959646⟩,
  ⟨3686240,3959603⟩,
  ⟨3686193,3959559⟩,
  ⟨3686146,3959516⟩,
  ⟨3686098,3959473⟩,
  ⟨3686051,3959430⟩,
  ⟨3686004,3959387⟩,
  ⟨3685957,3959344⟩,
  ⟨3685910,3959300⟩,
  ⟨3685863,3959257⟩,
  ⟨3685816,3959214⟩
]

theorem screenA537900Block11040_11072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11040 screenA537900Boundary11072 screenA537900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11040 screenA537900Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11072_11104 : List CellEndpoint := [
  ⟨3685769,3959171⟩,
  ⟨3685722,3959128⟩,
  ⟨3685675,3959085⟩,
  ⟨3685628,3959042⟩,
  ⟨3685581,3958998⟩,
  ⟨3685534,3958955⟩,
  ⟨3685486,3958912⟩,
  ⟨3685439,3958869⟩,
  ⟨3685392,3958826⟩,
  ⟨3685345,3958783⟩,
  ⟨3685298,3958740⟩,
  ⟨3685251,3958697⟩,
  ⟨3685204,3958653⟩,
  ⟨3685157,3958610⟩,
  ⟨3685110,3958567⟩,
  ⟨3685063,3958524⟩,
  ⟨3685016,3958481⟩,
  ⟨3684969,3958438⟩,
  ⟨3684922,3958395⟩,
  ⟨3684875,3958352⟩,
  ⟨3684828,3958309⟩,
  ⟨3684781,3958266⟩,
  ⟨3684734,3958223⟩,
  ⟨3684687,3958180⟩,
  ⟨3684640,3958136⟩,
  ⟨3684593,3958093⟩,
  ⟨3684546,3958050⟩,
  ⟨3684499,3958007⟩,
  ⟨3684452,3957964⟩,
  ⟨3684405,3957921⟩,
  ⟨3684358,3957878⟩,
  ⟨3684311,3957835⟩
]

theorem screenA537900Block11072_11104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11072 screenA537900Boundary11104 screenA537900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11072 screenA537900Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11104_11136 : List CellEndpoint := [
  ⟨3684264,3957792⟩,
  ⟨3684217,3957749⟩,
  ⟨3684170,3957706⟩,
  ⟨3684123,3957663⟩,
  ⟨3684076,3957620⟩,
  ⟨3684029,3957577⟩,
  ⟨3683983,3957534⟩,
  ⟨3683936,3957491⟩,
  ⟨3683889,3957448⟩,
  ⟨3683842,3957405⟩,
  ⟨3683795,3957362⟩,
  ⟨3683748,3957319⟩,
  ⟨3683701,3957276⟩,
  ⟨3683654,3957233⟩,
  ⟨3683607,3957190⟩,
  ⟨3683560,3957147⟩,
  ⟨3683513,3957104⟩,
  ⟨3683466,3957061⟩,
  ⟨3683419,3957018⟩,
  ⟨3683373,3956975⟩,
  ⟨3683326,3956932⟩,
  ⟨3683279,3956889⟩,
  ⟨3683232,3956846⟩,
  ⟨3683185,3956803⟩,
  ⟨3683138,3956760⟩,
  ⟨3683091,3956717⟩,
  ⟨3683044,3956674⟩,
  ⟨3682998,3956631⟩,
  ⟨3682951,3956588⟩,
  ⟨3682904,3956546⟩,
  ⟨3682857,3956503⟩,
  ⟨3682810,3956460⟩
]

theorem screenA537900Block11104_11136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11104 screenA537900Boundary11136 screenA537900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11104 screenA537900Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11136_11168 : List CellEndpoint := [
  ⟨3682763,3956417⟩,
  ⟨3682716,3956374⟩,
  ⟨3682670,3956331⟩,
  ⟨3682623,3956288⟩,
  ⟨3682576,3956245⟩,
  ⟨3682529,3956202⟩,
  ⟨3682482,3956159⟩,
  ⟨3682435,3956116⟩,
  ⟨3682388,3956073⟩,
  ⟨3682342,3956031⟩,
  ⟨3682295,3955988⟩,
  ⟨3682248,3955945⟩,
  ⟨3682201,3955902⟩,
  ⟨3682154,3955859⟩,
  ⟨3682108,3955816⟩,
  ⟨3682061,3955773⟩,
  ⟨3682014,3955730⟩,
  ⟨3681967,3955688⟩,
  ⟨3681920,3955645⟩,
  ⟨3681874,3955602⟩,
  ⟨3681827,3955559⟩,
  ⟨3681780,3955516⟩,
  ⟨3681733,3955473⟩,
  ⟨3681686,3955430⟩,
  ⟨3681640,3955388⟩,
  ⟨3681593,3955345⟩,
  ⟨3681546,3955302⟩,
  ⟨3681499,3955259⟩,
  ⟨3681453,3955216⟩,
  ⟨3681406,3955173⟩,
  ⟨3681359,3955131⟩,
  ⟨3681312,3955088⟩
]

theorem screenA537900Block11136_11168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11136 screenA537900Boundary11168 screenA537900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11136 screenA537900Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11168_11200 : List CellEndpoint := [
  ⟨3681266,3955045⟩,
  ⟨3681219,3955002⟩,
  ⟨3681172,3954959⟩,
  ⟨3681125,3954917⟩,
  ⟨3681079,3954874⟩,
  ⟨3681032,3954831⟩,
  ⟨3680985,3954788⟩,
  ⟨3680938,3954745⟩,
  ⟨3680892,3954703⟩,
  ⟨3680845,3954660⟩,
  ⟨3680798,3954617⟩,
  ⟨3680751,3954574⟩,
  ⟨3680705,3954531⟩,
  ⟨3680658,3954489⟩,
  ⟨3680611,3954446⟩,
  ⟨3680565,3954403⟩,
  ⟨3680518,3954360⟩,
  ⟨3680471,3954318⟩,
  ⟨3680425,3954275⟩,
  ⟨3680378,3954232⟩,
  ⟨3680331,3954189⟩,
  ⟨3680284,3954147⟩,
  ⟨3680238,3954104⟩,
  ⟨3680191,3954061⟩,
  ⟨3680144,3954018⟩,
  ⟨3680098,3953976⟩,
  ⟨3680051,3953933⟩,
  ⟨3680004,3953890⟩,
  ⟨3679958,3953847⟩,
  ⟨3679911,3953805⟩,
  ⟨3679864,3953762⟩,
  ⟨3679818,3953719⟩
]

theorem screenA537900Block11168_11200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11168 screenA537900Boundary11200 screenA537900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11168 screenA537900Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11200_11232 : List CellEndpoint := [
  ⟨3679771,3953677⟩,
  ⟨3679725,3953634⟩,
  ⟨3679678,3953591⟩,
  ⟨3679631,3953549⟩,
  ⟨3679585,3953506⟩,
  ⟨3679538,3953463⟩,
  ⟨3679491,3953420⟩,
  ⟨3679445,3953378⟩,
  ⟨3679398,3953335⟩,
  ⟨3679352,3953292⟩,
  ⟨3679305,3953250⟩,
  ⟨3679258,3953207⟩,
  ⟨3679212,3953164⟩,
  ⟨3679165,3953122⟩,
  ⟨3679119,3953079⟩,
  ⟨3679072,3953036⟩,
  ⟨3679025,3952994⟩,
  ⟨3678979,3952951⟩,
  ⟨3678932,3952908⟩,
  ⟨3678886,3952866⟩,
  ⟨3678839,3952823⟩,
  ⟨3678792,3952781⟩,
  ⟨3678746,3952738⟩,
  ⟨3678699,3952695⟩,
  ⟨3678653,3952653⟩,
  ⟨3678606,3952610⟩,
  ⟨3678560,3952567⟩,
  ⟨3678513,3952525⟩,
  ⟨3678467,3952482⟩,
  ⟨3678420,3952440⟩,
  ⟨3678374,3952397⟩,
  ⟨3678327,3952354⟩
]

theorem screenA537900Block11200_11232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11200 screenA537900Boundary11232 screenA537900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11200 screenA537900Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11232_11264 : List CellEndpoint := [
  ⟨3678280,3952312⟩,
  ⟨3678234,3952269⟩,
  ⟨3678187,3952227⟩,
  ⟨3678141,3952184⟩,
  ⟨3678094,3952141⟩,
  ⟨3678048,3952099⟩,
  ⟨3678001,3952056⟩,
  ⟨3677955,3952014⟩,
  ⟨3677908,3951971⟩,
  ⟨3677862,3951929⟩,
  ⟨3677815,3951886⟩,
  ⟨3677769,3951843⟩,
  ⟨3677722,3951801⟩,
  ⟨3677676,3951758⟩,
  ⟨3677629,3951716⟩,
  ⟨3677583,3951673⟩,
  ⟨3677536,3951631⟩,
  ⟨3677490,3951588⟩,
  ⟨3677443,3951546⟩,
  ⟨3677397,3951503⟩,
  ⟨3677350,3951461⟩,
  ⟨3677304,3951418⟩,
  ⟨3677257,3951375⟩,
  ⟨3677211,3951333⟩,
  ⟨3677165,3951290⟩,
  ⟨3677118,3951248⟩,
  ⟨3677072,3951205⟩,
  ⟨3677025,3951163⟩,
  ⟨3676979,3951120⟩,
  ⟨3676932,3951078⟩,
  ⟨3676886,3951035⟩,
  ⟨3676840,3950993⟩
]

theorem screenA537900Block11232_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11232 screenA537900Boundary11264 screenA537900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11232 screenA537900Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10752_10816 : List CellEndpoint := screenA537900Rows10752_10784++screenA537900Rows10784_10816
theorem screenA537900Block10752_10816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10752 screenA537900Boundary10816 screenA537900Rows10752_10816 :=
  screenA537900Block10752_10784.append screenA537900Block10784_10816

def screenA537900Rows10816_10880 : List CellEndpoint := screenA537900Rows10816_10848++screenA537900Rows10848_10880
theorem screenA537900Block10816_10880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10816 screenA537900Boundary10880 screenA537900Rows10816_10880 :=
  screenA537900Block10816_10848.append screenA537900Block10848_10880

def screenA537900Rows10752_10880 : List CellEndpoint := screenA537900Rows10752_10816++screenA537900Rows10816_10880
theorem screenA537900Block10752_10880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10752 screenA537900Boundary10880 screenA537900Rows10752_10880 :=
  screenA537900Block10752_10816.append screenA537900Block10816_10880

def screenA537900Rows10880_10944 : List CellEndpoint := screenA537900Rows10880_10912++screenA537900Rows10912_10944
theorem screenA537900Block10880_10944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10880 screenA537900Boundary10944 screenA537900Rows10880_10944 :=
  screenA537900Block10880_10912.append screenA537900Block10912_10944

def screenA537900Rows10944_11008 : List CellEndpoint := screenA537900Rows10944_10976++screenA537900Rows10976_11008
theorem screenA537900Block10944_11008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10944 screenA537900Boundary11008 screenA537900Rows10944_11008 :=
  screenA537900Block10944_10976.append screenA537900Block10976_11008

def screenA537900Rows10880_11008 : List CellEndpoint := screenA537900Rows10880_10944++screenA537900Rows10944_11008
theorem screenA537900Block10880_11008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10880 screenA537900Boundary11008 screenA537900Rows10880_11008 :=
  screenA537900Block10880_10944.append screenA537900Block10944_11008

def screenA537900Rows10752_11008 : List CellEndpoint := screenA537900Rows10752_10880++screenA537900Rows10880_11008
theorem screenA537900Block10752_11008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10752 screenA537900Boundary11008 screenA537900Rows10752_11008 :=
  screenA537900Block10752_10880.append screenA537900Block10880_11008

def screenA537900Rows11008_11072 : List CellEndpoint := screenA537900Rows11008_11040++screenA537900Rows11040_11072
theorem screenA537900Block11008_11072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11008 screenA537900Boundary11072 screenA537900Rows11008_11072 :=
  screenA537900Block11008_11040.append screenA537900Block11040_11072

def screenA537900Rows11072_11136 : List CellEndpoint := screenA537900Rows11072_11104++screenA537900Rows11104_11136
theorem screenA537900Block11072_11136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11072 screenA537900Boundary11136 screenA537900Rows11072_11136 :=
  screenA537900Block11072_11104.append screenA537900Block11104_11136

def screenA537900Rows11008_11136 : List CellEndpoint := screenA537900Rows11008_11072++screenA537900Rows11072_11136
theorem screenA537900Block11008_11136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11008 screenA537900Boundary11136 screenA537900Rows11008_11136 :=
  screenA537900Block11008_11072.append screenA537900Block11072_11136

def screenA537900Rows11136_11200 : List CellEndpoint := screenA537900Rows11136_11168++screenA537900Rows11168_11200
theorem screenA537900Block11136_11200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11136 screenA537900Boundary11200 screenA537900Rows11136_11200 :=
  screenA537900Block11136_11168.append screenA537900Block11168_11200

def screenA537900Rows11200_11264 : List CellEndpoint := screenA537900Rows11200_11232++screenA537900Rows11232_11264
theorem screenA537900Block11200_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11200 screenA537900Boundary11264 screenA537900Rows11200_11264 :=
  screenA537900Block11200_11232.append screenA537900Block11232_11264

def screenA537900Rows11136_11264 : List CellEndpoint := screenA537900Rows11136_11200++screenA537900Rows11200_11264
theorem screenA537900Block11136_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11136 screenA537900Boundary11264 screenA537900Rows11136_11264 :=
  screenA537900Block11136_11200.append screenA537900Block11200_11264

def screenA537900Rows11008_11264 : List CellEndpoint := screenA537900Rows11008_11136++screenA537900Rows11136_11264
theorem screenA537900Block11008_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11008 screenA537900Boundary11264 screenA537900Rows11008_11264 :=
  screenA537900Block11008_11136.append screenA537900Block11136_11264

def screenA537900Rows10752_11264 : List CellEndpoint := screenA537900Rows10752_11008++screenA537900Rows11008_11264
theorem screenA537900Block10752_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10752 screenA537900Boundary11264 screenA537900Rows10752_11264 :=
  screenA537900Block10752_11008.append screenA537900Block11008_11264

end V8.RealModel.ScreenGrid
