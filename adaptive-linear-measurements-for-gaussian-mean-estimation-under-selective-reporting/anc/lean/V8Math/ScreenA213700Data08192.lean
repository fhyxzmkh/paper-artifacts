import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows08192_08224 : List CellEndpoint := [
  ⟨3590235,3867864⟩,
  ⟨3590171,3867804⟩,
  ⟨3590107,3867745⟩,
  ⟨3590043,3867685⟩,
  ⟨3589979,3867626⟩,
  ⟨3589915,3867566⟩,
  ⟨3589851,3867507⟩,
  ⟨3589787,3867447⟩,
  ⟨3589723,3867388⟩,
  ⟨3589658,3867328⟩,
  ⟨3589594,3867269⟩,
  ⟨3589530,3867209⟩,
  ⟨3589466,3867150⟩,
  ⟨3589402,3867090⟩,
  ⟨3589338,3867031⟩,
  ⟨3589274,3866971⟩,
  ⟨3589210,3866912⟩,
  ⟨3589146,3866852⟩,
  ⟨3589082,3866793⟩,
  ⟨3589018,3866734⟩,
  ⟨3588954,3866674⟩,
  ⟨3588890,3866615⟩,
  ⟨3588826,3866555⟩,
  ⟨3588762,3866496⟩,
  ⟨3588698,3866437⟩,
  ⟨3588634,3866377⟩,
  ⟨3588570,3866318⟩,
  ⟨3588506,3866258⟩,
  ⟨3588443,3866199⟩,
  ⟨3588379,3866140⟩,
  ⟨3588315,3866080⟩,
  ⟨3588251,3866021⟩
]

theorem screenA213700Block08192_08224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary08224 screenA213700Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8192 screenA213700Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08224_08256 : List CellEndpoint := [
  ⟨3588187,3865962⟩,
  ⟨3588123,3865902⟩,
  ⟨3588059,3865843⟩,
  ⟨3587995,3865784⟩,
  ⟨3587931,3865724⟩,
  ⟨3587867,3865665⟩,
  ⟨3587803,3865606⟩,
  ⟨3587740,3865546⟩,
  ⟨3587676,3865487⟩,
  ⟨3587612,3865428⟩,
  ⟨3587548,3865368⟩,
  ⟨3587484,3865309⟩,
  ⟨3587420,3865250⟩,
  ⟨3587356,3865191⟩,
  ⟨3587292,3865131⟩,
  ⟨3587229,3865072⟩,
  ⟨3587165,3865013⟩,
  ⟨3587101,3864954⟩,
  ⟨3587037,3864894⟩,
  ⟨3586973,3864835⟩,
  ⟨3586910,3864776⟩,
  ⟨3586846,3864717⟩,
  ⟨3586782,3864658⟩,
  ⟨3586718,3864598⟩,
  ⟨3586654,3864539⟩,
  ⟨3586591,3864480⟩,
  ⟨3586527,3864421⟩,
  ⟨3586463,3864362⟩,
  ⟨3586399,3864302⟩,
  ⟨3586336,3864243⟩,
  ⟨3586272,3864184⟩,
  ⟨3586208,3864125⟩
]

theorem screenA213700Block08224_08256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08224 screenA213700Boundary08256 screenA213700Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8224 screenA213700Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08256_08288 : List CellEndpoint := [
  ⟨3586145,3864066⟩,
  ⟨3586081,3864007⟩,
  ⟨3586017,3863948⟩,
  ⟨3585953,3863888⟩,
  ⟨3585890,3863829⟩,
  ⟨3585826,3863770⟩,
  ⟨3585762,3863711⟩,
  ⟨3585699,3863652⟩,
  ⟨3585635,3863593⟩,
  ⟨3585571,3863534⟩,
  ⟨3585508,3863475⟩,
  ⟨3585444,3863416⟩,
  ⟨3585380,3863357⟩,
  ⟨3585317,3863298⟩,
  ⟨3585253,3863239⟩,
  ⟨3585190,3863179⟩,
  ⟨3585126,3863120⟩,
  ⟨3585062,3863061⟩,
  ⟨3584999,3863002⟩,
  ⟨3584935,3862943⟩,
  ⟨3584872,3862884⟩,
  ⟨3584808,3862825⟩,
  ⟨3584744,3862766⟩,
  ⟨3584681,3862707⟩,
  ⟨3584617,3862648⟩,
  ⟨3584554,3862589⟩,
  ⟨3584490,3862530⟩,
  ⟨3584427,3862471⟩,
  ⟨3584363,3862412⟩,
  ⟨3584300,3862353⟩,
  ⟨3584236,3862295⟩,
  ⟨3584173,3862236⟩
]

theorem screenA213700Block08256_08288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08256 screenA213700Boundary08288 screenA213700Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8256 screenA213700Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08288_08320 : List CellEndpoint := [
  ⟨3584109,3862177⟩,
  ⟨3584046,3862118⟩,
  ⟨3583982,3862059⟩,
  ⟨3583919,3862000⟩,
  ⟨3583855,3861941⟩,
  ⟨3583792,3861882⟩,
  ⟨3583728,3861823⟩,
  ⟨3583665,3861764⟩,
  ⟨3583601,3861705⟩,
  ⟨3583538,3861646⟩,
  ⟨3583474,3861588⟩,
  ⟨3583411,3861529⟩,
  ⟨3583347,3861470⟩,
  ⟨3583284,3861411⟩,
  ⟨3583221,3861352⟩,
  ⟨3583157,3861293⟩,
  ⟨3583094,3861234⟩,
  ⟨3583030,3861176⟩,
  ⟨3582967,3861117⟩,
  ⟨3582904,3861058⟩,
  ⟨3582840,3860999⟩,
  ⟨3582777,3860940⟩,
  ⟨3582714,3860882⟩,
  ⟨3582650,3860823⟩,
  ⟨3582587,3860764⟩,
  ⟨3582524,3860705⟩,
  ⟨3582460,3860646⟩,
  ⟨3582397,3860588⟩,
  ⟨3582334,3860529⟩,
  ⟨3582270,3860470⟩,
  ⟨3582207,3860411⟩,
  ⟨3582144,3860353⟩
]

theorem screenA213700Block08288_08320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08288 screenA213700Boundary08320 screenA213700Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8288 screenA213700Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08320_08352 : List CellEndpoint := [
  ⟨3582080,3860294⟩,
  ⟨3582017,3860235⟩,
  ⟨3581954,3860176⟩,
  ⟨3581890,3860118⟩,
  ⟨3581827,3860059⟩,
  ⟨3581764,3860000⟩,
  ⟨3581701,3859942⟩,
  ⟨3581637,3859883⟩,
  ⟨3581574,3859824⟩,
  ⟨3581511,3859765⟩,
  ⟨3581448,3859707⟩,
  ⟨3581384,3859648⟩,
  ⟨3581321,3859589⟩,
  ⟨3581258,3859531⟩,
  ⟨3581195,3859472⟩,
  ⟨3581132,3859414⟩,
  ⟨3581068,3859355⟩,
  ⟨3581005,3859296⟩,
  ⟨3580942,3859238⟩,
  ⟨3580879,3859179⟩,
  ⟨3580816,3859120⟩,
  ⟨3580752,3859062⟩,
  ⟨3580689,3859003⟩,
  ⟨3580626,3858945⟩,
  ⟨3580563,3858886⟩,
  ⟨3580500,3858827⟩,
  ⟨3580437,3858769⟩,
  ⟨3580374,3858710⟩,
  ⟨3580310,3858652⟩,
  ⟨3580247,3858593⟩,
  ⟨3580184,3858535⟩,
  ⟨3580121,3858476⟩
]

theorem screenA213700Block08320_08352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08320 screenA213700Boundary08352 screenA213700Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8320 screenA213700Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08352_08384 : List CellEndpoint := [
  ⟨3580058,3858417⟩,
  ⟨3579995,3858359⟩,
  ⟨3579932,3858300⟩,
  ⟨3579869,3858242⟩,
  ⟨3579805,3858183⟩,
  ⟨3579742,3858125⟩,
  ⟨3579679,3858066⟩,
  ⟨3579616,3858008⟩,
  ⟨3579553,3857949⟩,
  ⟨3579490,3857891⟩,
  ⟨3579427,3857832⟩,
  ⟨3579364,3857774⟩,
  ⟨3579301,3857715⟩,
  ⟨3579238,3857657⟩,
  ⟨3579175,3857599⟩,
  ⟨3579112,3857540⟩,
  ⟨3579049,3857482⟩,
  ⟨3578986,3857423⟩,
  ⟨3578923,3857365⟩,
  ⟨3578860,3857306⟩,
  ⟨3578797,3857248⟩,
  ⟨3578734,3857190⟩,
  ⟨3578671,3857131⟩,
  ⟨3578608,3857073⟩,
  ⟨3578545,3857014⟩,
  ⟨3578482,3856956⟩,
  ⟨3578419,3856898⟩,
  ⟨3578356,3856839⟩,
  ⟨3578293,3856781⟩,
  ⟨3578230,3856723⟩,
  ⟨3578168,3856664⟩,
  ⟨3578105,3856606⟩
]

theorem screenA213700Block08352_08384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08352 screenA213700Boundary08384 screenA213700Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8352 screenA213700Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08384_08416 : List CellEndpoint := [
  ⟨3578042,3856547⟩,
  ⟨3577979,3856489⟩,
  ⟨3577916,3856431⟩,
  ⟨3577853,3856372⟩,
  ⟨3577790,3856314⟩,
  ⟨3577727,3856256⟩,
  ⟨3577664,3856198⟩,
  ⟨3577602,3856139⟩,
  ⟨3577539,3856081⟩,
  ⟨3577476,3856023⟩,
  ⟨3577413,3855964⟩,
  ⟨3577350,3855906⟩,
  ⟨3577287,3855848⟩,
  ⟨3577225,3855790⟩,
  ⟨3577162,3855731⟩,
  ⟨3577099,3855673⟩,
  ⟨3577036,3855615⟩,
  ⟨3576973,3855557⟩,
  ⟨3576910,3855498⟩,
  ⟨3576848,3855440⟩,
  ⟨3576785,3855382⟩,
  ⟨3576722,3855324⟩,
  ⟨3576659,3855266⟩,
  ⟨3576597,3855207⟩,
  ⟨3576534,3855149⟩,
  ⟨3576471,3855091⟩,
  ⟨3576408,3855033⟩,
  ⟨3576346,3854975⟩,
  ⟨3576283,3854916⟩,
  ⟨3576220,3854858⟩,
  ⟨3576158,3854800⟩,
  ⟨3576095,3854742⟩
]

theorem screenA213700Block08384_08416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08384 screenA213700Boundary08416 screenA213700Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8384 screenA213700Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08416_08448 : List CellEndpoint := [
  ⟨3576032,3854684⟩,
  ⟨3575969,3854626⟩,
  ⟨3575907,3854568⟩,
  ⟨3575844,3854509⟩,
  ⟨3575781,3854451⟩,
  ⟨3575719,3854393⟩,
  ⟨3575656,3854335⟩,
  ⟨3575593,3854277⟩,
  ⟨3575531,3854219⟩,
  ⟨3575468,3854161⟩,
  ⟨3575405,3854103⟩,
  ⟨3575343,3854045⟩,
  ⟨3575280,3853987⟩,
  ⟨3575218,3853928⟩,
  ⟨3575155,3853870⟩,
  ⟨3575092,3853812⟩,
  ⟨3575030,3853754⟩,
  ⟨3574967,3853696⟩,
  ⟨3574905,3853638⟩,
  ⟨3574842,3853580⟩,
  ⟨3574779,3853522⟩,
  ⟨3574717,3853464⟩,
  ⟨3574654,3853406⟩,
  ⟨3574592,3853348⟩,
  ⟨3574529,3853290⟩,
  ⟨3574467,3853232⟩,
  ⟨3574404,3853174⟩,
  ⟨3574341,3853116⟩,
  ⟨3574279,3853058⟩,
  ⟨3574216,3853000⟩,
  ⟨3574154,3852942⟩,
  ⟨3574091,3852884⟩
]

theorem screenA213700Block08416_08448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08416 screenA213700Boundary08448 screenA213700Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8416 screenA213700Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08448_08480 : List CellEndpoint := [
  ⟨3574029,3852826⟩,
  ⟨3573966,3852768⟩,
  ⟨3573904,3852710⟩,
  ⟨3573841,3852653⟩,
  ⟨3573779,3852595⟩,
  ⟨3573716,3852537⟩,
  ⟨3573654,3852479⟩,
  ⟨3573592,3852421⟩,
  ⟨3573529,3852363⟩,
  ⟨3573467,3852305⟩,
  ⟨3573404,3852247⟩,
  ⟨3573342,3852189⟩,
  ⟨3573279,3852131⟩,
  ⟨3573217,3852074⟩,
  ⟨3573154,3852016⟩,
  ⟨3573092,3851958⟩,
  ⟨3573030,3851900⟩,
  ⟨3572967,3851842⟩,
  ⟨3572905,3851784⟩,
  ⟨3572842,3851726⟩,
  ⟨3572780,3851669⟩,
  ⟨3572718,3851611⟩,
  ⟨3572655,3851553⟩,
  ⟨3572593,3851495⟩,
  ⟨3572531,3851437⟩,
  ⟨3572468,3851380⟩,
  ⟨3572406,3851322⟩,
  ⟨3572343,3851264⟩,
  ⟨3572281,3851206⟩,
  ⟨3572219,3851148⟩,
  ⟨3572156,3851091⟩,
  ⟨3572094,3851033⟩
]

theorem screenA213700Block08448_08480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08448 screenA213700Boundary08480 screenA213700Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8448 screenA213700Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08480_08512 : List CellEndpoint := [
  ⟨3572032,3850975⟩,
  ⟨3571969,3850917⟩,
  ⟨3571907,3850860⟩,
  ⟨3571845,3850802⟩,
  ⟨3571783,3850744⟩,
  ⟨3571720,3850686⟩,
  ⟨3571658,3850629⟩,
  ⟨3571596,3850571⟩,
  ⟨3571533,3850513⟩,
  ⟨3571471,3850456⟩,
  ⟨3571409,3850398⟩,
  ⟨3571347,3850340⟩,
  ⟨3571284,3850283⟩,
  ⟨3571222,3850225⟩,
  ⟨3571160,3850167⟩,
  ⟨3571098,3850110⟩,
  ⟨3571036,3850052⟩,
  ⟨3570973,3849994⟩,
  ⟨3570911,3849937⟩,
  ⟨3570849,3849879⟩,
  ⟨3570787,3849821⟩,
  ⟨3570725,3849764⟩,
  ⟨3570662,3849706⟩,
  ⟨3570600,3849648⟩,
  ⟨3570538,3849591⟩,
  ⟨3570476,3849533⟩,
  ⟨3570414,3849476⟩,
  ⟨3570352,3849418⟩,
  ⟨3570289,3849360⟩,
  ⟨3570227,3849303⟩,
  ⟨3570165,3849245⟩,
  ⟨3570103,3849188⟩
]

theorem screenA213700Block08480_08512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08480 screenA213700Boundary08512 screenA213700Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8480 screenA213700Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08512_08544 : List CellEndpoint := [
  ⟨3570041,3849130⟩,
  ⟨3569979,3849073⟩,
  ⟨3569917,3849015⟩,
  ⟨3569855,3848957⟩,
  ⟨3569793,3848900⟩,
  ⟨3569730,3848842⟩,
  ⟨3569668,3848785⟩,
  ⟨3569606,3848727⟩,
  ⟨3569544,3848670⟩,
  ⟨3569482,3848612⟩,
  ⟨3569420,3848555⟩,
  ⟨3569358,3848497⟩,
  ⟨3569296,3848440⟩,
  ⟨3569234,3848382⟩,
  ⟨3569172,3848325⟩,
  ⟨3569110,3848267⟩,
  ⟨3569048,3848210⟩,
  ⟨3568986,3848152⟩,
  ⟨3568924,3848095⟩,
  ⟨3568862,3848038⟩,
  ⟨3568800,3847980⟩,
  ⟨3568738,3847923⟩,
  ⟨3568676,3847865⟩,
  ⟨3568614,3847808⟩,
  ⟨3568552,3847750⟩,
  ⟨3568490,3847693⟩,
  ⟨3568428,3847636⟩,
  ⟨3568366,3847578⟩,
  ⟨3568304,3847521⟩,
  ⟨3568242,3847463⟩,
  ⟨3568180,3847406⟩,
  ⟨3568118,3847349⟩
]

theorem screenA213700Block08512_08544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08512 screenA213700Boundary08544 screenA213700Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8512 screenA213700Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08544_08576 : List CellEndpoint := [
  ⟨3568056,3847291⟩,
  ⟨3567994,3847234⟩,
  ⟨3567933,3847177⟩,
  ⟨3567871,3847119⟩,
  ⟨3567809,3847062⟩,
  ⟨3567747,3847004⟩,
  ⟨3567685,3846947⟩,
  ⟨3567623,3846890⟩,
  ⟨3567561,3846832⟩,
  ⟨3567499,3846775⟩,
  ⟨3567437,3846718⟩,
  ⟨3567376,3846661⟩,
  ⟨3567314,3846603⟩,
  ⟨3567252,3846546⟩,
  ⟨3567190,3846489⟩,
  ⟨3567128,3846431⟩,
  ⟨3567066,3846374⟩,
  ⟨3567005,3846317⟩,
  ⟨3566943,3846260⟩,
  ⟨3566881,3846202⟩,
  ⟨3566819,3846145⟩,
  ⟨3566757,3846088⟩,
  ⟨3566696,3846031⟩,
  ⟨3566634,3845973⟩,
  ⟨3566572,3845916⟩,
  ⟨3566510,3845859⟩,
  ⟨3566448,3845802⟩,
  ⟨3566387,3845744⟩,
  ⟨3566325,3845687⟩,
  ⟨3566263,3845630⟩,
  ⟨3566201,3845573⟩,
  ⟨3566140,3845516⟩
]

theorem screenA213700Block08544_08576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08544 screenA213700Boundary08576 screenA213700Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8544 screenA213700Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08576_08608 : List CellEndpoint := [
  ⟨3566078,3845458⟩,
  ⟨3566016,3845401⟩,
  ⟨3565954,3845344⟩,
  ⟨3565893,3845287⟩,
  ⟨3565831,3845230⟩,
  ⟨3565769,3845173⟩,
  ⟨3565708,3845115⟩,
  ⟨3565646,3845058⟩,
  ⟨3565584,3845001⟩,
  ⟨3565523,3844944⟩,
  ⟨3565461,3844887⟩,
  ⟨3565399,3844830⟩,
  ⟨3565338,3844773⟩,
  ⟨3565276,3844716⟩,
  ⟨3565214,3844659⟩,
  ⟨3565153,3844601⟩,
  ⟨3565091,3844544⟩,
  ⟨3565029,3844487⟩,
  ⟨3564968,3844430⟩,
  ⟨3564906,3844373⟩,
  ⟨3564844,3844316⟩,
  ⟨3564783,3844259⟩,
  ⟨3564721,3844202⟩,
  ⟨3564660,3844145⟩,
  ⟨3564598,3844088⟩,
  ⟨3564536,3844031⟩,
  ⟨3564475,3843974⟩,
  ⟨3564413,3843917⟩,
  ⟨3564352,3843860⟩,
  ⟨3564290,3843803⟩,
  ⟨3564229,3843746⟩,
  ⟨3564167,3843689⟩
]

theorem screenA213700Block08576_08608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08576 screenA213700Boundary08608 screenA213700Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8576 screenA213700Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08608_08640 : List CellEndpoint := [
  ⟨3564106,3843632⟩,
  ⟨3564044,3843575⟩,
  ⟨3563982,3843518⟩,
  ⟨3563921,3843461⟩,
  ⟨3563859,3843404⟩,
  ⟨3563798,3843347⟩,
  ⟨3563736,3843290⟩,
  ⟨3563675,3843233⟩,
  ⟨3563613,3843176⟩,
  ⟨3563552,3843119⟩,
  ⟨3563490,3843062⟩,
  ⟨3563429,3843005⟩,
  ⟨3563367,3842948⟩,
  ⟨3563306,3842891⟩,
  ⟨3563245,3842834⟩,
  ⟨3563183,3842777⟩,
  ⟨3563122,3842721⟩,
  ⟨3563060,3842664⟩,
  ⟨3562999,3842607⟩,
  ⟨3562937,3842550⟩,
  ⟨3562876,3842493⟩,
  ⟨3562814,3842436⟩,
  ⟨3562753,3842379⟩,
  ⟨3562692,3842322⟩,
  ⟨3562630,3842266⟩,
  ⟨3562569,3842209⟩,
  ⟨3562507,3842152⟩,
  ⟨3562446,3842095⟩,
  ⟨3562385,3842038⟩,
  ⟨3562323,3841981⟩,
  ⟨3562262,3841925⟩,
  ⟨3562201,3841868⟩
]

theorem screenA213700Block08608_08640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08608 screenA213700Boundary08640 screenA213700Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8608 screenA213700Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08640_08672 : List CellEndpoint := [
  ⟨3562139,3841811⟩,
  ⟨3562078,3841754⟩,
  ⟨3562016,3841697⟩,
  ⟨3561955,3841641⟩,
  ⟨3561894,3841584⟩,
  ⟨3561832,3841527⟩,
  ⟨3561771,3841470⟩,
  ⟨3561710,3841413⟩,
  ⟨3561649,3841357⟩,
  ⟨3561587,3841300⟩,
  ⟨3561526,3841243⟩,
  ⟨3561465,3841186⟩,
  ⟨3561403,3841130⟩,
  ⟨3561342,3841073⟩,
  ⟨3561281,3841016⟩,
  ⟨3561220,3840960⟩,
  ⟨3561158,3840903⟩,
  ⟨3561097,3840846⟩,
  ⟨3561036,3840789⟩,
  ⟨3560974,3840733⟩,
  ⟨3560913,3840676⟩,
  ⟨3560852,3840619⟩,
  ⟨3560791,3840563⟩,
  ⟨3560730,3840506⟩,
  ⟨3560668,3840449⟩,
  ⟨3560607,3840393⟩,
  ⟨3560546,3840336⟩,
  ⟨3560485,3840279⟩,
  ⟨3560424,3840223⟩,
  ⟨3560362,3840166⟩,
  ⟨3560301,3840109⟩,
  ⟨3560240,3840053⟩
]

theorem screenA213700Block08640_08672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08640 screenA213700Boundary08672 screenA213700Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8640 screenA213700Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08672_08704 : List CellEndpoint := [
  ⟨3560179,3839996⟩,
  ⟨3560118,3839940⟩,
  ⟨3560056,3839883⟩,
  ⟨3559995,3839826⟩,
  ⟨3559934,3839770⟩,
  ⟨3559873,3839713⟩,
  ⟨3559812,3839657⟩,
  ⟨3559751,3839600⟩,
  ⟨3559690,3839543⟩,
  ⟨3559629,3839487⟩,
  ⟨3559567,3839430⟩,
  ⟨3559506,3839374⟩,
  ⟨3559445,3839317⟩,
  ⟨3559384,3839261⟩,
  ⟨3559323,3839204⟩,
  ⟨3559262,3839148⟩,
  ⟨3559201,3839091⟩,
  ⟨3559140,3839034⟩,
  ⟨3559079,3838978⟩,
  ⟨3559018,3838921⟩,
  ⟨3558957,3838865⟩,
  ⟨3558896,3838808⟩,
  ⟨3558835,3838752⟩,
  ⟨3558773,3838695⟩,
  ⟨3558712,3838639⟩,
  ⟨3558651,3838583⟩,
  ⟨3558590,3838526⟩,
  ⟨3558529,3838470⟩,
  ⟨3558468,3838413⟩,
  ⟨3558407,3838357⟩,
  ⟨3558346,3838300⟩,
  ⟨3558285,3838244⟩
]

theorem screenA213700Block08672_08704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08672 screenA213700Boundary08704 screenA213700Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 8672 screenA213700Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows08192_08256 : List CellEndpoint := screenA213700Rows08192_08224++screenA213700Rows08224_08256
theorem screenA213700Block08192_08256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary08256 screenA213700Rows08192_08256 :=
  screenA213700Block08192_08224.append screenA213700Block08224_08256

def screenA213700Rows08256_08320 : List CellEndpoint := screenA213700Rows08256_08288++screenA213700Rows08288_08320
theorem screenA213700Block08256_08320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08256 screenA213700Boundary08320 screenA213700Rows08256_08320 :=
  screenA213700Block08256_08288.append screenA213700Block08288_08320

def screenA213700Rows08192_08320 : List CellEndpoint := screenA213700Rows08192_08256++screenA213700Rows08256_08320
theorem screenA213700Block08192_08320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary08320 screenA213700Rows08192_08320 :=
  screenA213700Block08192_08256.append screenA213700Block08256_08320

def screenA213700Rows08320_08384 : List CellEndpoint := screenA213700Rows08320_08352++screenA213700Rows08352_08384
theorem screenA213700Block08320_08384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08320 screenA213700Boundary08384 screenA213700Rows08320_08384 :=
  screenA213700Block08320_08352.append screenA213700Block08352_08384

def screenA213700Rows08384_08448 : List CellEndpoint := screenA213700Rows08384_08416++screenA213700Rows08416_08448
theorem screenA213700Block08384_08448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08384 screenA213700Boundary08448 screenA213700Rows08384_08448 :=
  screenA213700Block08384_08416.append screenA213700Block08416_08448

def screenA213700Rows08320_08448 : List CellEndpoint := screenA213700Rows08320_08384++screenA213700Rows08384_08448
theorem screenA213700Block08320_08448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08320 screenA213700Boundary08448 screenA213700Rows08320_08448 :=
  screenA213700Block08320_08384.append screenA213700Block08384_08448

def screenA213700Rows08192_08448 : List CellEndpoint := screenA213700Rows08192_08320++screenA213700Rows08320_08448
theorem screenA213700Block08192_08448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary08448 screenA213700Rows08192_08448 :=
  screenA213700Block08192_08320.append screenA213700Block08320_08448

def screenA213700Rows08448_08512 : List CellEndpoint := screenA213700Rows08448_08480++screenA213700Rows08480_08512
theorem screenA213700Block08448_08512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08448 screenA213700Boundary08512 screenA213700Rows08448_08512 :=
  screenA213700Block08448_08480.append screenA213700Block08480_08512

def screenA213700Rows08512_08576 : List CellEndpoint := screenA213700Rows08512_08544++screenA213700Rows08544_08576
theorem screenA213700Block08512_08576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08512 screenA213700Boundary08576 screenA213700Rows08512_08576 :=
  screenA213700Block08512_08544.append screenA213700Block08544_08576

def screenA213700Rows08448_08576 : List CellEndpoint := screenA213700Rows08448_08512++screenA213700Rows08512_08576
theorem screenA213700Block08448_08576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08448 screenA213700Boundary08576 screenA213700Rows08448_08576 :=
  screenA213700Block08448_08512.append screenA213700Block08512_08576

def screenA213700Rows08576_08640 : List CellEndpoint := screenA213700Rows08576_08608++screenA213700Rows08608_08640
theorem screenA213700Block08576_08640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08576 screenA213700Boundary08640 screenA213700Rows08576_08640 :=
  screenA213700Block08576_08608.append screenA213700Block08608_08640

def screenA213700Rows08640_08704 : List CellEndpoint := screenA213700Rows08640_08672++screenA213700Rows08672_08704
theorem screenA213700Block08640_08704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08640 screenA213700Boundary08704 screenA213700Rows08640_08704 :=
  screenA213700Block08640_08672.append screenA213700Block08672_08704

def screenA213700Rows08576_08704 : List CellEndpoint := screenA213700Rows08576_08640++screenA213700Rows08640_08704
theorem screenA213700Block08576_08704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08576 screenA213700Boundary08704 screenA213700Rows08576_08704 :=
  screenA213700Block08576_08640.append screenA213700Block08640_08704

def screenA213700Rows08448_08704 : List CellEndpoint := screenA213700Rows08448_08576++screenA213700Rows08576_08704
theorem screenA213700Block08448_08704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08448 screenA213700Boundary08704 screenA213700Rows08448_08704 :=
  screenA213700Block08448_08576.append screenA213700Block08576_08704

def screenA213700Rows08192_08704 : List CellEndpoint := screenA213700Rows08192_08448++screenA213700Rows08448_08704
theorem screenA213700Block08192_08704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary08704 screenA213700Rows08192_08704 :=
  screenA213700Block08192_08448.append screenA213700Block08448_08704

end V8.RealModel.ScreenGrid
