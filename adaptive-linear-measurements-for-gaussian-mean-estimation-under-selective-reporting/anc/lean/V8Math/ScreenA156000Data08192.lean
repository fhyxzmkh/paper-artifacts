import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows08192_08224 : List CellEndpoint := [
  ⟨3503618,3787397⟩,
  ⟨3503553,3787336⟩,
  ⟨3503487,3787275⟩,
  ⟨3503421,3787215⟩,
  ⟨3503355,3787154⟩,
  ⟨3503290,3787093⟩,
  ⟨3503224,3787033⟩,
  ⟨3503158,3786972⟩,
  ⟨3503092,3786912⟩,
  ⟨3503027,3786851⟩,
  ⟨3502961,3786790⟩,
  ⟨3502895,3786730⟩,
  ⟨3502830,3786669⟩,
  ⟨3502764,3786608⟩,
  ⟨3502698,3786548⟩,
  ⟨3502633,3786487⟩,
  ⟨3502567,3786427⟩,
  ⟨3502501,3786366⟩,
  ⟨3502436,3786306⟩,
  ⟨3502370,3786245⟩,
  ⟨3502305,3786184⟩,
  ⟨3502239,3786124⟩,
  ⟨3502173,3786063⟩,
  ⟨3502108,3786003⟩,
  ⟨3502042,3785942⟩,
  ⟨3501977,3785882⟩,
  ⟨3501911,3785821⟩,
  ⟨3501845,3785761⟩,
  ⟨3501780,3785700⟩,
  ⟨3501714,3785640⟩,
  ⟨3501649,3785579⟩,
  ⟨3501583,3785519⟩
]

theorem screenA156000Block08192_08224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary08224 screenA156000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8192 screenA156000Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08224_08256 : List CellEndpoint := [
  ⟨3501518,3785458⟩,
  ⟨3501452,3785398⟩,
  ⟨3501387,3785337⟩,
  ⟨3501321,3785277⟩,
  ⟨3501255,3785216⟩,
  ⟨3501190,3785156⟩,
  ⟨3501124,3785096⟩,
  ⟨3501059,3785035⟩,
  ⟨3500993,3784975⟩,
  ⟨3500928,3784914⟩,
  ⟨3500862,3784854⟩,
  ⟨3500797,3784794⟩,
  ⟨3500732,3784733⟩,
  ⟨3500666,3784673⟩,
  ⟨3500601,3784612⟩,
  ⟨3500535,3784552⟩,
  ⟨3500470,3784492⟩,
  ⟨3500404,3784431⟩,
  ⟨3500339,3784371⟩,
  ⟨3500273,3784311⟩,
  ⟨3500208,3784250⟩,
  ⟨3500143,3784190⟩,
  ⟨3500077,3784130⟩,
  ⟨3500012,3784069⟩,
  ⟨3499946,3784009⟩,
  ⟨3499881,3783949⟩,
  ⟨3499816,3783888⟩,
  ⟨3499750,3783828⟩,
  ⟨3499685,3783768⟩,
  ⟨3499620,3783707⟩,
  ⟨3499554,3783647⟩,
  ⟨3499489,3783587⟩
]

theorem screenA156000Block08224_08256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08224 screenA156000Boundary08256 screenA156000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8224 screenA156000Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08256_08288 : List CellEndpoint := [
  ⟨3499423,3783527⟩,
  ⟨3499358,3783466⟩,
  ⟨3499293,3783406⟩,
  ⟨3499227,3783346⟩,
  ⟨3499162,3783286⟩,
  ⟨3499097,3783225⟩,
  ⟨3499032,3783165⟩,
  ⟨3498966,3783105⟩,
  ⟨3498901,3783045⟩,
  ⟨3498836,3782984⟩,
  ⟨3498770,3782924⟩,
  ⟨3498705,3782864⟩,
  ⟨3498640,3782804⟩,
  ⟨3498575,3782744⟩,
  ⟨3498509,3782683⟩,
  ⟨3498444,3782623⟩,
  ⟨3498379,3782563⟩,
  ⟨3498314,3782503⟩,
  ⟨3498248,3782443⟩,
  ⟨3498183,3782383⟩,
  ⟨3498118,3782323⟩,
  ⟨3498053,3782262⟩,
  ⟨3497988,3782202⟩,
  ⟨3497922,3782142⟩,
  ⟨3497857,3782082⟩,
  ⟨3497792,3782022⟩,
  ⟨3497727,3781962⟩,
  ⟨3497662,3781902⟩,
  ⟨3497597,3781842⟩,
  ⟨3497531,3781782⟩,
  ⟨3497466,3781721⟩,
  ⟨3497401,3781661⟩
]

theorem screenA156000Block08256_08288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08256 screenA156000Boundary08288 screenA156000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8256 screenA156000Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08288_08320 : List CellEndpoint := [
  ⟨3497336,3781601⟩,
  ⟨3497271,3781541⟩,
  ⟨3497206,3781481⟩,
  ⟨3497141,3781421⟩,
  ⟨3497076,3781361⟩,
  ⟨3497010,3781301⟩,
  ⟨3496945,3781241⟩,
  ⟨3496880,3781181⟩,
  ⟨3496815,3781121⟩,
  ⟨3496750,3781061⟩,
  ⟨3496685,3781001⟩,
  ⟨3496620,3780941⟩,
  ⟨3496555,3780881⟩,
  ⟨3496490,3780821⟩,
  ⟨3496425,3780761⟩,
  ⟨3496360,3780701⟩,
  ⟨3496295,3780641⟩,
  ⟨3496230,3780581⟩,
  ⟨3496165,3780521⟩,
  ⟨3496100,3780461⟩,
  ⟨3496035,3780401⟩,
  ⟨3495970,3780341⟩,
  ⟨3495905,3780282⟩,
  ⟨3495840,3780222⟩,
  ⟨3495775,3780162⟩,
  ⟨3495710,3780102⟩,
  ⟨3495645,3780042⟩,
  ⟨3495580,3779982⟩,
  ⟨3495515,3779922⟩,
  ⟨3495450,3779862⟩,
  ⟨3495385,3779802⟩,
  ⟨3495320,3779743⟩
]

theorem screenA156000Block08288_08320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08288 screenA156000Boundary08320 screenA156000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8288 screenA156000Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08320_08352 : List CellEndpoint := [
  ⟨3495255,3779683⟩,
  ⟨3495190,3779623⟩,
  ⟨3495125,3779563⟩,
  ⟨3495060,3779503⟩,
  ⟨3494996,3779443⟩,
  ⟨3494931,3779383⟩,
  ⟨3494866,3779324⟩,
  ⟨3494801,3779264⟩,
  ⟨3494736,3779204⟩,
  ⟨3494671,3779144⟩,
  ⟨3494606,3779084⟩,
  ⟨3494541,3779025⟩,
  ⟨3494477,3778965⟩,
  ⟨3494412,3778905⟩,
  ⟨3494347,3778845⟩,
  ⟨3494282,3778786⟩,
  ⟨3494217,3778726⟩,
  ⟨3494152,3778666⟩,
  ⟨3494088,3778606⟩,
  ⟨3494023,3778547⟩,
  ⟨3493958,3778487⟩,
  ⟨3493893,3778427⟩,
  ⟨3493828,3778367⟩,
  ⟨3493764,3778308⟩,
  ⟨3493699,3778248⟩,
  ⟨3493634,3778188⟩,
  ⟨3493569,3778129⟩,
  ⟨3493504,3778069⟩,
  ⟨3493440,3778009⟩,
  ⟨3493375,3777949⟩,
  ⟨3493310,3777890⟩,
  ⟨3493246,3777830⟩
]

theorem screenA156000Block08320_08352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08320 screenA156000Boundary08352 screenA156000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8320 screenA156000Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08352_08384 : List CellEndpoint := [
  ⟨3493181,3777770⟩,
  ⟨3493116,3777711⟩,
  ⟨3493051,3777651⟩,
  ⟨3492987,3777592⟩,
  ⟨3492922,3777532⟩,
  ⟨3492857,3777472⟩,
  ⟨3492793,3777413⟩,
  ⟨3492728,3777353⟩,
  ⟨3492663,3777293⟩,
  ⟨3492599,3777234⟩,
  ⟨3492534,3777174⟩,
  ⟨3492469,3777115⟩,
  ⟨3492405,3777055⟩,
  ⟨3492340,3776996⟩,
  ⟨3492275,3776936⟩,
  ⟨3492211,3776876⟩,
  ⟨3492146,3776817⟩,
  ⟨3492081,3776757⟩,
  ⟨3492017,3776698⟩,
  ⟨3491952,3776638⟩,
  ⟨3491888,3776579⟩,
  ⟨3491823,3776519⟩,
  ⟨3491758,3776460⟩,
  ⟨3491694,3776400⟩,
  ⟨3491629,3776341⟩,
  ⟨3491565,3776281⟩,
  ⟨3491500,3776222⟩,
  ⟨3491436,3776162⟩,
  ⟨3491371,3776103⟩,
  ⟨3491307,3776043⟩,
  ⟨3491242,3775984⟩,
  ⟨3491177,3775924⟩
]

theorem screenA156000Block08352_08384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08352 screenA156000Boundary08384 screenA156000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8352 screenA156000Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08384_08416 : List CellEndpoint := [
  ⟨3491113,3775865⟩,
  ⟨3491048,3775805⟩,
  ⟨3490984,3775746⟩,
  ⟨3490919,3775686⟩,
  ⟨3490855,3775627⟩,
  ⟨3490790,3775568⟩,
  ⟨3490726,3775508⟩,
  ⟨3490661,3775449⟩,
  ⟨3490597,3775389⟩,
  ⟨3490533,3775330⟩,
  ⟨3490468,3775271⟩,
  ⟨3490404,3775211⟩,
  ⟨3490339,3775152⟩,
  ⟨3490275,3775092⟩,
  ⟨3490210,3775033⟩,
  ⟨3490146,3774974⟩,
  ⟨3490081,3774914⟩,
  ⟨3490017,3774855⟩,
  ⟨3489953,3774796⟩,
  ⟨3489888,3774736⟩,
  ⟨3489824,3774677⟩,
  ⟨3489759,3774618⟩,
  ⟨3489695,3774558⟩,
  ⟨3489631,3774499⟩,
  ⟨3489566,3774440⟩,
  ⟨3489502,3774380⟩,
  ⟨3489438,3774321⟩,
  ⟨3489373,3774262⟩,
  ⟨3489309,3774203⟩,
  ⟨3489245,3774143⟩,
  ⟨3489180,3774084⟩,
  ⟨3489116,3774025⟩
]

theorem screenA156000Block08384_08416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08384 screenA156000Boundary08416 screenA156000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8384 screenA156000Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08416_08448 : List CellEndpoint := [
  ⟨3489052,3773965⟩,
  ⟨3488987,3773906⟩,
  ⟨3488923,3773847⟩,
  ⟨3488859,3773788⟩,
  ⟨3488794,3773729⟩,
  ⟨3488730,3773669⟩,
  ⟨3488666,3773610⟩,
  ⟨3488601,3773551⟩,
  ⟨3488537,3773492⟩,
  ⟨3488473,3773432⟩,
  ⟨3488409,3773373⟩,
  ⟨3488344,3773314⟩,
  ⟨3488280,3773255⟩,
  ⟨3488216,3773196⟩,
  ⟨3488152,3773137⟩,
  ⟨3488087,3773077⟩,
  ⟨3488023,3773018⟩,
  ⟨3487959,3772959⟩,
  ⟨3487895,3772900⟩,
  ⟨3487831,3772841⟩,
  ⟨3487766,3772782⟩,
  ⟨3487702,3772723⟩,
  ⟨3487638,3772663⟩,
  ⟨3487574,3772604⟩,
  ⟨3487510,3772545⟩,
  ⟨3487445,3772486⟩,
  ⟨3487381,3772427⟩,
  ⟨3487317,3772368⟩,
  ⟨3487253,3772309⟩,
  ⟨3487189,3772250⟩,
  ⟨3487125,3772191⟩,
  ⟨3487061,3772132⟩
]

theorem screenA156000Block08416_08448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08416 screenA156000Boundary08448 screenA156000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8416 screenA156000Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08448_08480 : List CellEndpoint := [
  ⟨3486996,3772073⟩,
  ⟨3486932,3772013⟩,
  ⟨3486868,3771954⟩,
  ⟨3486804,3771895⟩,
  ⟨3486740,3771836⟩,
  ⟨3486676,3771777⟩,
  ⟨3486612,3771718⟩,
  ⟨3486548,3771659⟩,
  ⟨3486484,3771600⟩,
  ⟨3486420,3771541⟩,
  ⟨3486356,3771482⟩,
  ⟨3486291,3771423⟩,
  ⟨3486227,3771364⟩,
  ⟨3486163,3771305⟩,
  ⟨3486099,3771246⟩,
  ⟨3486035,3771187⟩,
  ⟨3485971,3771128⟩,
  ⟨3485907,3771069⟩,
  ⟨3485843,3771011⟩,
  ⟨3485779,3770952⟩,
  ⟨3485715,3770893⟩,
  ⟨3485651,3770834⟩,
  ⟨3485587,3770775⟩,
  ⟨3485523,3770716⟩,
  ⟨3485459,3770657⟩,
  ⟨3485395,3770598⟩,
  ⟨3485331,3770539⟩,
  ⟨3485267,3770480⟩,
  ⟨3485203,3770421⟩,
  ⟨3485140,3770363⟩,
  ⟨3485076,3770304⟩,
  ⟨3485012,3770245⟩
]

theorem screenA156000Block08448_08480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08448 screenA156000Boundary08480 screenA156000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8448 screenA156000Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08480_08512 : List CellEndpoint := [
  ⟨3484948,3770186⟩,
  ⟨3484884,3770127⟩,
  ⟨3484820,3770068⟩,
  ⟨3484756,3770009⟩,
  ⟨3484692,3769951⟩,
  ⟨3484628,3769892⟩,
  ⟨3484564,3769833⟩,
  ⟨3484500,3769774⟩,
  ⟨3484437,3769715⟩,
  ⟨3484373,3769656⟩,
  ⟨3484309,3769598⟩,
  ⟨3484245,3769539⟩,
  ⟨3484181,3769480⟩,
  ⟨3484117,3769421⟩,
  ⟨3484053,3769362⟩,
  ⟨3483990,3769304⟩,
  ⟨3483926,3769245⟩,
  ⟨3483862,3769186⟩,
  ⟨3483798,3769127⟩,
  ⟨3483734,3769069⟩,
  ⟨3483671,3769010⟩,
  ⟨3483607,3768951⟩,
  ⟨3483543,3768892⟩,
  ⟨3483479,3768834⟩,
  ⟨3483415,3768775⟩,
  ⟨3483352,3768716⟩,
  ⟨3483288,3768658⟩,
  ⟨3483224,3768599⟩,
  ⟨3483160,3768540⟩,
  ⟨3483097,3768482⟩,
  ⟨3483033,3768423⟩,
  ⟨3482969,3768364⟩
]

theorem screenA156000Block08480_08512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08480 screenA156000Boundary08512 screenA156000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8480 screenA156000Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08512_08544 : List CellEndpoint := [
  ⟨3482905,3768306⟩,
  ⟨3482842,3768247⟩,
  ⟨3482778,3768188⟩,
  ⟨3482714,3768130⟩,
  ⟨3482650,3768071⟩,
  ⟨3482587,3768012⟩,
  ⟨3482523,3767954⟩,
  ⟨3482459,3767895⟩,
  ⟨3482396,3767836⟩,
  ⟨3482332,3767778⟩,
  ⟨3482268,3767719⟩,
  ⟨3482205,3767661⟩,
  ⟨3482141,3767602⟩,
  ⟨3482077,3767543⟩,
  ⟨3482014,3767485⟩,
  ⟨3481950,3767426⟩,
  ⟨3481886,3767368⟩,
  ⟨3481823,3767309⟩,
  ⟨3481759,3767251⟩,
  ⟨3481696,3767192⟩,
  ⟨3481632,3767133⟩,
  ⟨3481568,3767075⟩,
  ⟨3481505,3767016⟩,
  ⟨3481441,3766958⟩,
  ⟨3481378,3766899⟩,
  ⟨3481314,3766841⟩,
  ⟨3481250,3766782⟩,
  ⟨3481187,3766724⟩,
  ⟨3481123,3766665⟩,
  ⟨3481060,3766607⟩,
  ⟨3480996,3766548⟩,
  ⟨3480933,3766490⟩
]

theorem screenA156000Block08512_08544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08512 screenA156000Boundary08544 screenA156000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8512 screenA156000Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08544_08576 : List CellEndpoint := [
  ⟨3480869,3766431⟩,
  ⟨3480806,3766373⟩,
  ⟨3480742,3766314⟩,
  ⟨3480678,3766256⟩,
  ⟨3480615,3766198⟩,
  ⟨3480551,3766139⟩,
  ⟨3480488,3766081⟩,
  ⟨3480424,3766022⟩,
  ⟨3480361,3765964⟩,
  ⟨3480297,3765905⟩,
  ⟨3480234,3765847⟩,
  ⟨3480171,3765789⟩,
  ⟨3480107,3765730⟩,
  ⟨3480044,3765672⟩,
  ⟨3479980,3765613⟩,
  ⟨3479917,3765555⟩,
  ⟨3479853,3765497⟩,
  ⟨3479790,3765438⟩,
  ⟨3479726,3765380⟩,
  ⟨3479663,3765322⟩,
  ⟨3479600,3765263⟩,
  ⟨3479536,3765205⟩,
  ⟨3479473,3765147⟩,
  ⟨3479409,3765088⟩,
  ⟨3479346,3765030⟩,
  ⟨3479283,3764972⟩,
  ⟨3479219,3764913⟩,
  ⟨3479156,3764855⟩,
  ⟨3479092,3764797⟩,
  ⟨3479029,3764738⟩,
  ⟨3478966,3764680⟩,
  ⟨3478902,3764622⟩
]

theorem screenA156000Block08544_08576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08544 screenA156000Boundary08576 screenA156000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8544 screenA156000Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08576_08608 : List CellEndpoint := [
  ⟨3478839,3764563⟩,
  ⟨3478776,3764505⟩,
  ⟨3478712,3764447⟩,
  ⟨3478649,3764389⟩,
  ⟨3478586,3764330⟩,
  ⟨3478522,3764272⟩,
  ⟨3478459,3764214⟩,
  ⟨3478396,3764156⟩,
  ⟨3478332,3764097⟩,
  ⟨3478269,3764039⟩,
  ⟨3478206,3763981⟩,
  ⟨3478143,3763923⟩,
  ⟨3478079,3763865⟩,
  ⟨3478016,3763806⟩,
  ⟨3477953,3763748⟩,
  ⟨3477890,3763690⟩,
  ⟨3477826,3763632⟩,
  ⟨3477763,3763574⟩,
  ⟨3477700,3763515⟩,
  ⟨3477637,3763457⟩,
  ⟨3477573,3763399⟩,
  ⟨3477510,3763341⟩,
  ⟨3477447,3763283⟩,
  ⟨3477384,3763225⟩,
  ⟨3477321,3763166⟩,
  ⟨3477257,3763108⟩,
  ⟨3477194,3763050⟩,
  ⟨3477131,3762992⟩,
  ⟨3477068,3762934⟩,
  ⟨3477005,3762876⟩,
  ⟨3476941,3762818⟩,
  ⟨3476878,3762760⟩
]

theorem screenA156000Block08576_08608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08576 screenA156000Boundary08608 screenA156000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8576 screenA156000Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08608_08640 : List CellEndpoint := [
  ⟨3476815,3762702⟩,
  ⟨3476752,3762644⟩,
  ⟨3476689,3762585⟩,
  ⟨3476626,3762527⟩,
  ⟨3476563,3762469⟩,
  ⟨3476499,3762411⟩,
  ⟨3476436,3762353⟩,
  ⟨3476373,3762295⟩,
  ⟨3476310,3762237⟩,
  ⟨3476247,3762179⟩,
  ⟨3476184,3762121⟩,
  ⟨3476121,3762063⟩,
  ⟨3476058,3762005⟩,
  ⟨3475995,3761947⟩,
  ⟨3475932,3761889⟩,
  ⟨3475869,3761831⟩,
  ⟨3475806,3761773⟩,
  ⟨3475743,3761715⟩,
  ⟨3475679,3761657⟩,
  ⟨3475616,3761599⟩,
  ⟨3475553,3761541⟩,
  ⟨3475490,3761483⟩,
  ⟨3475427,3761425⟩,
  ⟨3475364,3761367⟩,
  ⟨3475301,3761309⟩,
  ⟨3475238,3761251⟩,
  ⟨3475175,3761193⟩,
  ⟨3475112,3761135⟩,
  ⟨3475049,3761077⟩,
  ⟨3474986,3761020⟩,
  ⟨3474923,3760962⟩,
  ⟨3474860,3760904⟩
]

theorem screenA156000Block08608_08640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08608 screenA156000Boundary08640 screenA156000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8608 screenA156000Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08640_08672 : List CellEndpoint := [
  ⟨3474797,3760846⟩,
  ⟨3474735,3760788⟩,
  ⟨3474672,3760730⟩,
  ⟨3474609,3760672⟩,
  ⟨3474546,3760614⟩,
  ⟨3474483,3760556⟩,
  ⟨3474420,3760499⟩,
  ⟨3474357,3760441⟩,
  ⟨3474294,3760383⟩,
  ⟨3474231,3760325⟩,
  ⟨3474168,3760267⟩,
  ⟨3474105,3760209⟩,
  ⟨3474042,3760152⟩,
  ⟨3473980,3760094⟩,
  ⟨3473917,3760036⟩,
  ⟨3473854,3759978⟩,
  ⟨3473791,3759920⟩,
  ⟨3473728,3759862⟩,
  ⟨3473665,3759805⟩,
  ⟨3473602,3759747⟩,
  ⟨3473539,3759689⟩,
  ⟨3473477,3759631⟩,
  ⟨3473414,3759574⟩,
  ⟨3473351,3759516⟩,
  ⟨3473288,3759458⟩,
  ⟨3473225,3759400⟩,
  ⟨3473162,3759343⟩,
  ⟨3473100,3759285⟩,
  ⟨3473037,3759227⟩,
  ⟨3472974,3759169⟩,
  ⟨3472911,3759112⟩,
  ⟨3472848,3759054⟩
]

theorem screenA156000Block08640_08672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08640 screenA156000Boundary08672 screenA156000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8640 screenA156000Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08672_08704 : List CellEndpoint := [
  ⟨3472786,3758996⟩,
  ⟨3472723,3758938⟩,
  ⟨3472660,3758881⟩,
  ⟨3472597,3758823⟩,
  ⟨3472535,3758765⟩,
  ⟨3472472,3758708⟩,
  ⟨3472409,3758650⟩,
  ⟨3472346,3758592⟩,
  ⟨3472284,3758535⟩,
  ⟨3472221,3758477⟩,
  ⟨3472158,3758419⟩,
  ⟨3472096,3758362⟩,
  ⟨3472033,3758304⟩,
  ⟨3471970,3758246⟩,
  ⟨3471907,3758189⟩,
  ⟨3471845,3758131⟩,
  ⟨3471782,3758074⟩,
  ⟨3471719,3758016⟩,
  ⟨3471657,3757958⟩,
  ⟨3471594,3757901⟩,
  ⟨3471531,3757843⟩,
  ⟨3471469,3757786⟩,
  ⟨3471406,3757728⟩,
  ⟨3471343,3757670⟩,
  ⟨3471281,3757613⟩,
  ⟨3471218,3757555⟩,
  ⟨3471155,3757498⟩,
  ⟨3471093,3757440⟩,
  ⟨3471030,3757383⟩,
  ⟨3470968,3757325⟩,
  ⟨3470905,3757268⟩,
  ⟨3470842,3757210⟩
]

theorem screenA156000Block08672_08704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08672 screenA156000Boundary08704 screenA156000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8672 screenA156000Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08192_08256 : List CellEndpoint := screenA156000Rows08192_08224++screenA156000Rows08224_08256
theorem screenA156000Block08192_08256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary08256 screenA156000Rows08192_08256 :=
  screenA156000Block08192_08224.append screenA156000Block08224_08256

def screenA156000Rows08256_08320 : List CellEndpoint := screenA156000Rows08256_08288++screenA156000Rows08288_08320
theorem screenA156000Block08256_08320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08256 screenA156000Boundary08320 screenA156000Rows08256_08320 :=
  screenA156000Block08256_08288.append screenA156000Block08288_08320

def screenA156000Rows08192_08320 : List CellEndpoint := screenA156000Rows08192_08256++screenA156000Rows08256_08320
theorem screenA156000Block08192_08320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary08320 screenA156000Rows08192_08320 :=
  screenA156000Block08192_08256.append screenA156000Block08256_08320

def screenA156000Rows08320_08384 : List CellEndpoint := screenA156000Rows08320_08352++screenA156000Rows08352_08384
theorem screenA156000Block08320_08384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08320 screenA156000Boundary08384 screenA156000Rows08320_08384 :=
  screenA156000Block08320_08352.append screenA156000Block08352_08384

def screenA156000Rows08384_08448 : List CellEndpoint := screenA156000Rows08384_08416++screenA156000Rows08416_08448
theorem screenA156000Block08384_08448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08384 screenA156000Boundary08448 screenA156000Rows08384_08448 :=
  screenA156000Block08384_08416.append screenA156000Block08416_08448

def screenA156000Rows08320_08448 : List CellEndpoint := screenA156000Rows08320_08384++screenA156000Rows08384_08448
theorem screenA156000Block08320_08448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08320 screenA156000Boundary08448 screenA156000Rows08320_08448 :=
  screenA156000Block08320_08384.append screenA156000Block08384_08448

def screenA156000Rows08192_08448 : List CellEndpoint := screenA156000Rows08192_08320++screenA156000Rows08320_08448
theorem screenA156000Block08192_08448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary08448 screenA156000Rows08192_08448 :=
  screenA156000Block08192_08320.append screenA156000Block08320_08448

def screenA156000Rows08448_08512 : List CellEndpoint := screenA156000Rows08448_08480++screenA156000Rows08480_08512
theorem screenA156000Block08448_08512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08448 screenA156000Boundary08512 screenA156000Rows08448_08512 :=
  screenA156000Block08448_08480.append screenA156000Block08480_08512

def screenA156000Rows08512_08576 : List CellEndpoint := screenA156000Rows08512_08544++screenA156000Rows08544_08576
theorem screenA156000Block08512_08576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08512 screenA156000Boundary08576 screenA156000Rows08512_08576 :=
  screenA156000Block08512_08544.append screenA156000Block08544_08576

def screenA156000Rows08448_08576 : List CellEndpoint := screenA156000Rows08448_08512++screenA156000Rows08512_08576
theorem screenA156000Block08448_08576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08448 screenA156000Boundary08576 screenA156000Rows08448_08576 :=
  screenA156000Block08448_08512.append screenA156000Block08512_08576

def screenA156000Rows08576_08640 : List CellEndpoint := screenA156000Rows08576_08608++screenA156000Rows08608_08640
theorem screenA156000Block08576_08640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08576 screenA156000Boundary08640 screenA156000Rows08576_08640 :=
  screenA156000Block08576_08608.append screenA156000Block08608_08640

def screenA156000Rows08640_08704 : List CellEndpoint := screenA156000Rows08640_08672++screenA156000Rows08672_08704
theorem screenA156000Block08640_08704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08640 screenA156000Boundary08704 screenA156000Rows08640_08704 :=
  screenA156000Block08640_08672.append screenA156000Block08672_08704

def screenA156000Rows08576_08704 : List CellEndpoint := screenA156000Rows08576_08640++screenA156000Rows08640_08704
theorem screenA156000Block08576_08704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08576 screenA156000Boundary08704 screenA156000Rows08576_08704 :=
  screenA156000Block08576_08640.append screenA156000Block08640_08704

def screenA156000Rows08448_08704 : List CellEndpoint := screenA156000Rows08448_08576++screenA156000Rows08576_08704
theorem screenA156000Block08448_08704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08448 screenA156000Boundary08704 screenA156000Rows08448_08704 :=
  screenA156000Block08448_08576.append screenA156000Block08576_08704

def screenA156000Rows08192_08704 : List CellEndpoint := screenA156000Rows08192_08448++screenA156000Rows08448_08704
theorem screenA156000Block08192_08704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary08704 screenA156000Rows08192_08704 :=
  screenA156000Block08192_08448.append screenA156000Block08448_08704

end V8.RealModel.ScreenGrid
