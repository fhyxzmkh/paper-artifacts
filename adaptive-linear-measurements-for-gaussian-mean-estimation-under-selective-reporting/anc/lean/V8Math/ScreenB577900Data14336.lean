import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows14336_14368 : List CellEndpoint := [
  ⟨3567269,3851715⟩,
  ⟨3567231,3851681⟩,
  ⟨3567193,3851647⟩,
  ⟨3567155,3851613⟩,
  ⟨3567117,3851579⟩,
  ⟨3567078,3851545⟩,
  ⟨3567040,3851510⟩,
  ⟨3567002,3851476⟩,
  ⟨3566964,3851442⟩,
  ⟨3566926,3851408⟩,
  ⟨3566888,3851374⟩,
  ⟨3566850,3851340⟩,
  ⟨3566812,3851306⟩,
  ⟨3566774,3851272⟩,
  ⟨3566736,3851237⟩,
  ⟨3566698,3851203⟩,
  ⟨3566660,3851169⟩,
  ⟨3566622,3851135⟩,
  ⟨3566584,3851101⟩,
  ⟨3566546,3851067⟩,
  ⟨3566508,3851033⟩,
  ⟨3566469,3850999⟩,
  ⟨3566431,3850964⟩,
  ⟨3566393,3850930⟩,
  ⟨3566355,3850896⟩,
  ⟨3566317,3850862⟩,
  ⟨3566279,3850828⟩,
  ⟨3566241,3850794⟩,
  ⟨3566203,3850760⟩,
  ⟨3566165,3850726⟩,
  ⟨3566127,3850692⟩,
  ⟨3566089,3850658⟩
]

theorem screenB577900Block14336_14368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary14368 screenB577900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14336 screenB577900Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14368_14400 : List CellEndpoint := [
  ⟨3566051,3850623⟩,
  ⟨3566013,3850589⟩,
  ⟨3565975,3850555⟩,
  ⟨3565937,3850521⟩,
  ⟨3565899,3850487⟩,
  ⟨3565861,3850453⟩,
  ⟨3565823,3850419⟩,
  ⟨3565785,3850385⟩,
  ⟨3565747,3850351⟩,
  ⟨3565709,3850317⟩,
  ⟨3565671,3850283⟩,
  ⟨3565633,3850249⟩,
  ⟨3565595,3850215⟩,
  ⟨3565557,3850180⟩,
  ⟨3565519,3850146⟩,
  ⟨3565481,3850112⟩,
  ⟨3565443,3850078⟩,
  ⟨3565405,3850044⟩,
  ⟨3565367,3850010⟩,
  ⟨3565329,3849976⟩,
  ⟨3565291,3849942⟩,
  ⟨3565253,3849908⟩,
  ⟨3565215,3849874⟩,
  ⟨3565177,3849840⟩,
  ⟨3565139,3849806⟩,
  ⟨3565101,3849772⟩,
  ⟨3565063,3849738⟩,
  ⟨3565025,3849704⟩,
  ⟨3564987,3849670⟩,
  ⟨3564949,3849636⟩,
  ⟨3564911,3849602⟩,
  ⟨3564873,3849568⟩
]

theorem screenB577900Block14368_14400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14368 screenB577900Boundary14400 screenB577900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14368 screenB577900Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14400_14432 : List CellEndpoint := [
  ⟨3564835,3849534⟩,
  ⟨3564797,3849500⟩,
  ⟨3564759,3849466⟩,
  ⟨3564721,3849432⟩,
  ⟨3564683,3849398⟩,
  ⟨3564646,3849364⟩,
  ⟨3564608,3849330⟩,
  ⟨3564570,3849296⟩,
  ⟨3564532,3849262⟩,
  ⟨3564494,3849228⟩,
  ⟨3564456,3849194⟩,
  ⟨3564418,3849160⟩,
  ⟨3564380,3849126⟩,
  ⟨3564342,3849092⟩,
  ⟨3564304,3849058⟩,
  ⟨3564266,3849024⟩,
  ⟨3564228,3848990⟩,
  ⟨3564190,3848956⟩,
  ⟨3564152,3848922⟩,
  ⟨3564114,3848888⟩,
  ⟨3564077,3848854⟩,
  ⟨3564039,3848820⟩,
  ⟨3564001,3848786⟩,
  ⟨3563963,3848752⟩,
  ⟨3563925,3848718⟩,
  ⟨3563887,3848684⟩,
  ⟨3563849,3848650⟩,
  ⟨3563811,3848616⟩,
  ⟨3563773,3848582⟩,
  ⟨3563735,3848548⟩,
  ⟨3563697,3848514⟩,
  ⟨3563660,3848480⟩
]

theorem screenB577900Block14400_14432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14400 screenB577900Boundary14432 screenB577900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14400 screenB577900Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14432_14464 : List CellEndpoint := [
  ⟨3563622,3848446⟩,
  ⟨3563584,3848412⟩,
  ⟨3563546,3848378⟩,
  ⟨3563508,3848344⟩,
  ⟨3563470,3848310⟩,
  ⟨3563432,3848276⟩,
  ⟨3563394,3848242⟩,
  ⟨3563356,3848208⟩,
  ⟨3563319,3848175⟩,
  ⟨3563281,3848141⟩,
  ⟨3563243,3848107⟩,
  ⟨3563205,3848073⟩,
  ⟨3563167,3848039⟩,
  ⟨3563129,3848005⟩,
  ⟨3563091,3847971⟩,
  ⟨3563054,3847937⟩,
  ⟨3563016,3847903⟩,
  ⟨3562978,3847869⟩,
  ⟨3562940,3847835⟩,
  ⟨3562902,3847801⟩,
  ⟨3562864,3847767⟩,
  ⟨3562826,3847733⟩,
  ⟨3562789,3847700⟩,
  ⟨3562751,3847666⟩,
  ⟨3562713,3847632⟩,
  ⟨3562675,3847598⟩,
  ⟨3562637,3847564⟩,
  ⟨3562599,3847530⟩,
  ⟨3562562,3847496⟩,
  ⟨3562524,3847462⟩,
  ⟨3562486,3847428⟩,
  ⟨3562448,3847394⟩
]

theorem screenB577900Block14432_14464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14432 screenB577900Boundary14464 screenB577900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14432 screenB577900Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14464_14496 : List CellEndpoint := [
  ⟨3562410,3847361⟩,
  ⟨3562372,3847327⟩,
  ⟨3562335,3847293⟩,
  ⟨3562297,3847259⟩,
  ⟨3562259,3847225⟩,
  ⟨3562221,3847191⟩,
  ⟨3562183,3847157⟩,
  ⟨3562146,3847123⟩,
  ⟨3562108,3847090⟩,
  ⟨3562070,3847056⟩,
  ⟨3562032,3847022⟩,
  ⟨3561994,3846988⟩,
  ⟨3561957,3846954⟩,
  ⟨3561919,3846920⟩,
  ⟨3561881,3846886⟩,
  ⟨3561843,3846852⟩,
  ⟨3561805,3846819⟩,
  ⟨3561768,3846785⟩,
  ⟨3561730,3846751⟩,
  ⟨3561692,3846717⟩,
  ⟨3561654,3846683⟩,
  ⟨3561616,3846649⟩,
  ⟨3561579,3846616⟩,
  ⟨3561541,3846582⟩,
  ⟨3561503,3846548⟩,
  ⟨3561465,3846514⟩,
  ⟨3561428,3846480⟩,
  ⟨3561390,3846446⟩,
  ⟨3561352,3846413⟩,
  ⟨3561314,3846379⟩,
  ⟨3561276,3846345⟩,
  ⟨3561239,3846311⟩
]

theorem screenB577900Block14464_14496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14464 screenB577900Boundary14496 screenB577900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14464 screenB577900Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14496_14528 : List CellEndpoint := [
  ⟨3561201,3846277⟩,
  ⟨3561163,3846243⟩,
  ⟨3561125,3846210⟩,
  ⟨3561088,3846176⟩,
  ⟨3561050,3846142⟩,
  ⟨3561012,3846108⟩,
  ⟨3560974,3846074⟩,
  ⟨3560937,3846041⟩,
  ⟨3560899,3846007⟩,
  ⟨3560861,3845973⟩,
  ⟨3560823,3845939⟩,
  ⟨3560786,3845905⟩,
  ⟨3560748,3845872⟩,
  ⟨3560710,3845838⟩,
  ⟨3560672,3845804⟩,
  ⟨3560635,3845770⟩,
  ⟨3560597,3845736⟩,
  ⟨3560559,3845703⟩,
  ⟨3560522,3845669⟩,
  ⟨3560484,3845635⟩,
  ⟨3560446,3845601⟩,
  ⟨3560408,3845567⟩,
  ⟨3560371,3845534⟩,
  ⟨3560333,3845500⟩,
  ⟨3560295,3845466⟩,
  ⟨3560258,3845432⟩,
  ⟨3560220,3845399⟩,
  ⟨3560182,3845365⟩,
  ⟨3560144,3845331⟩,
  ⟨3560107,3845297⟩,
  ⟨3560069,3845263⟩,
  ⟨3560031,3845230⟩
]

theorem screenB577900Block14496_14528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14496 screenB577900Boundary14528 screenB577900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14496 screenB577900Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14528_14560 : List CellEndpoint := [
  ⟨3559994,3845196⟩,
  ⟨3559956,3845162⟩,
  ⟨3559918,3845128⟩,
  ⟨3559881,3845095⟩,
  ⟨3559843,3845061⟩,
  ⟨3559805,3845027⟩,
  ⟨3559768,3844993⟩,
  ⟨3559730,3844960⟩,
  ⟨3559692,3844926⟩,
  ⟨3559654,3844892⟩,
  ⟨3559617,3844859⟩,
  ⟨3559579,3844825⟩,
  ⟨3559541,3844791⟩,
  ⟨3559504,3844757⟩,
  ⟨3559466,3844724⟩,
  ⟨3559428,3844690⟩,
  ⟨3559391,3844656⟩,
  ⟨3559353,3844622⟩,
  ⟨3559315,3844589⟩,
  ⟨3559278,3844555⟩,
  ⟨3559240,3844521⟩,
  ⟨3559202,3844488⟩,
  ⟨3559165,3844454⟩,
  ⟨3559127,3844420⟩,
  ⟨3559090,3844386⟩,
  ⟨3559052,3844353⟩,
  ⟨3559014,3844319⟩,
  ⟨3558977,3844285⟩,
  ⟨3558939,3844252⟩,
  ⟨3558901,3844218⟩,
  ⟨3558864,3844184⟩,
  ⟨3558826,3844151⟩
]

theorem screenB577900Block14528_14560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14528 screenB577900Boundary14560 screenB577900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14528 screenB577900Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14560_14592 : List CellEndpoint := [
  ⟨3558788,3844117⟩,
  ⟨3558751,3844083⟩,
  ⟨3558713,3844049⟩,
  ⟨3558675,3844016⟩,
  ⟨3558638,3843982⟩,
  ⟨3558600,3843948⟩,
  ⟨3558563,3843915⟩,
  ⟨3558525,3843881⟩,
  ⟨3558487,3843847⟩,
  ⟨3558450,3843814⟩,
  ⟨3558412,3843780⟩,
  ⟨3558375,3843746⟩,
  ⟨3558337,3843713⟩,
  ⟨3558299,3843679⟩,
  ⟨3558262,3843645⟩,
  ⟨3558224,3843612⟩,
  ⟨3558186,3843578⟩,
  ⟨3558149,3843544⟩,
  ⟨3558111,3843511⟩,
  ⟨3558074,3843477⟩,
  ⟨3558036,3843443⟩,
  ⟨3557999,3843410⟩,
  ⟨3557961,3843376⟩,
  ⟨3557923,3843343⟩,
  ⟨3557886,3843309⟩,
  ⟨3557848,3843275⟩,
  ⟨3557811,3843242⟩,
  ⟨3557773,3843208⟩,
  ⟨3557735,3843174⟩,
  ⟨3557698,3843141⟩,
  ⟨3557660,3843107⟩,
  ⟨3557623,3843073⟩
]

theorem screenB577900Block14560_14592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14560 screenB577900Boundary14592 screenB577900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14560 screenB577900Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14592_14624 : List CellEndpoint := [
  ⟨3557585,3843040⟩,
  ⟨3557548,3843006⟩,
  ⟨3557510,3842973⟩,
  ⟨3557472,3842939⟩,
  ⟨3557435,3842905⟩,
  ⟨3557397,3842872⟩,
  ⟨3557360,3842838⟩,
  ⟨3557322,3842804⟩,
  ⟨3557285,3842771⟩,
  ⟨3557247,3842737⟩,
  ⟨3557210,3842704⟩,
  ⟨3557172,3842670⟩,
  ⟨3557135,3842636⟩,
  ⟨3557097,3842603⟩,
  ⟨3557059,3842569⟩,
  ⟨3557022,3842536⟩,
  ⟨3556984,3842502⟩,
  ⟨3556947,3842468⟩,
  ⟨3556909,3842435⟩,
  ⟨3556872,3842401⟩,
  ⟨3556834,3842368⟩,
  ⟨3556797,3842334⟩,
  ⟨3556759,3842301⟩,
  ⟨3556722,3842267⟩,
  ⟨3556684,3842233⟩,
  ⟨3556647,3842200⟩,
  ⟨3556609,3842166⟩,
  ⟨3556572,3842133⟩,
  ⟨3556534,3842099⟩,
  ⟨3556497,3842066⟩,
  ⟨3556459,3842032⟩,
  ⟨3556422,3841998⟩
]

theorem screenB577900Block14592_14624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14592 screenB577900Boundary14624 screenB577900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14592 screenB577900Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14624_14656 : List CellEndpoint := [
  ⟨3556384,3841965⟩,
  ⟨3556347,3841931⟩,
  ⟨3556309,3841898⟩,
  ⟨3556272,3841864⟩,
  ⟨3556234,3841831⟩,
  ⟨3556197,3841797⟩,
  ⟨3556159,3841764⟩,
  ⟨3556122,3841730⟩,
  ⟨3556084,3841696⟩,
  ⟨3556047,3841663⟩,
  ⟨3556009,3841629⟩,
  ⟨3555972,3841596⟩,
  ⟨3555934,3841562⟩,
  ⟨3555897,3841529⟩,
  ⟨3555859,3841495⟩,
  ⟨3555822,3841462⟩,
  ⟨3555784,3841428⟩,
  ⟨3555747,3841395⟩,
  ⟨3555709,3841361⟩,
  ⟨3555672,3841328⟩,
  ⟨3555634,3841294⟩,
  ⟨3555597,3841261⟩,
  ⟨3555559,3841227⟩,
  ⟨3555522,3841194⟩,
  ⟨3555484,3841160⟩,
  ⟨3555447,3841126⟩,
  ⟨3555410,3841093⟩,
  ⟨3555372,3841059⟩,
  ⟨3555335,3841026⟩,
  ⟨3555297,3840992⟩,
  ⟨3555260,3840959⟩,
  ⟨3555222,3840925⟩
]

theorem screenB577900Block14624_14656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14624 screenB577900Boundary14656 screenB577900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14624 screenB577900Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14656_14688 : List CellEndpoint := [
  ⟨3555185,3840892⟩,
  ⟨3555147,3840858⟩,
  ⟨3555110,3840825⟩,
  ⟨3555073,3840792⟩,
  ⟨3555035,3840758⟩,
  ⟨3554998,3840725⟩,
  ⟨3554960,3840691⟩,
  ⟨3554923,3840658⟩,
  ⟨3554885,3840624⟩,
  ⟨3554848,3840591⟩,
  ⟨3554811,3840557⟩,
  ⟨3554773,3840524⟩,
  ⟨3554736,3840490⟩,
  ⟨3554698,3840457⟩,
  ⟨3554661,3840423⟩,
  ⟨3554624,3840390⟩,
  ⟨3554586,3840356⟩,
  ⟨3554549,3840323⟩,
  ⟨3554511,3840289⟩,
  ⟨3554474,3840256⟩,
  ⟨3554437,3840222⟩,
  ⟨3554399,3840189⟩,
  ⟨3554362,3840156⟩,
  ⟨3554324,3840122⟩,
  ⟨3554287,3840089⟩,
  ⟨3554250,3840055⟩,
  ⟨3554212,3840022⟩,
  ⟨3554175,3839988⟩,
  ⟨3554137,3839955⟩,
  ⟨3554100,3839921⟩,
  ⟨3554063,3839888⟩,
  ⟨3554025,3839855⟩
]

theorem screenB577900Block14656_14688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14656 screenB577900Boundary14688 screenB577900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14656 screenB577900Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14688_14720 : List CellEndpoint := [
  ⟨3553988,3839821⟩,
  ⟨3553951,3839788⟩,
  ⟨3553913,3839754⟩,
  ⟨3553876,3839721⟩,
  ⟨3553838,3839687⟩,
  ⟨3553801,3839654⟩,
  ⟨3553764,3839621⟩,
  ⟨3553726,3839587⟩,
  ⟨3553689,3839554⟩,
  ⟨3553652,3839520⟩,
  ⟨3553614,3839487⟩,
  ⟨3553577,3839454⟩,
  ⟨3553540,3839420⟩,
  ⟨3553502,3839387⟩,
  ⟨3553465,3839353⟩,
  ⟨3553428,3839320⟩,
  ⟨3553390,3839287⟩,
  ⟨3553353,3839253⟩,
  ⟨3553316,3839220⟩,
  ⟨3553278,3839186⟩,
  ⟨3553241,3839153⟩,
  ⟨3553204,3839120⟩,
  ⟨3553166,3839086⟩,
  ⟨3553129,3839053⟩,
  ⟨3553092,3839019⟩,
  ⟨3553054,3838986⟩,
  ⟨3553017,3838953⟩,
  ⟨3552980,3838919⟩,
  ⟨3552942,3838886⟩,
  ⟨3552905,3838853⟩,
  ⟨3552868,3838819⟩,
  ⟨3552830,3838786⟩
]

theorem screenB577900Block14688_14720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14688 screenB577900Boundary14720 screenB577900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14688 screenB577900Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14720_14752 : List CellEndpoint := [
  ⟨3552793,3838752⟩,
  ⟨3552756,3838719⟩,
  ⟨3552718,3838686⟩,
  ⟨3552681,3838652⟩,
  ⟨3552644,3838619⟩,
  ⟨3552606,3838586⟩,
  ⟨3552569,3838552⟩,
  ⟨3552532,3838519⟩,
  ⟨3552495,3838486⟩,
  ⟨3552457,3838452⟩,
  ⟨3552420,3838419⟩,
  ⟨3552383,3838386⟩,
  ⟨3552345,3838352⟩,
  ⟨3552308,3838319⟩,
  ⟨3552271,3838286⟩,
  ⟨3552234,3838252⟩,
  ⟨3552196,3838219⟩,
  ⟨3552159,3838186⟩,
  ⟨3552122,3838152⟩,
  ⟨3552084,3838119⟩,
  ⟨3552047,3838086⟩,
  ⟨3552010,3838052⟩,
  ⟨3551973,3838019⟩,
  ⟨3551935,3837986⟩,
  ⟨3551898,3837952⟩,
  ⟨3551861,3837919⟩,
  ⟨3551824,3837886⟩,
  ⟨3551786,3837852⟩,
  ⟨3551749,3837819⟩,
  ⟨3551712,3837786⟩,
  ⟨3551675,3837752⟩,
  ⟨3551637,3837719⟩
]

theorem screenB577900Block14720_14752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14720 screenB577900Boundary14752 screenB577900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14720 screenB577900Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14752_14784 : List CellEndpoint := [
  ⟨3551600,3837686⟩,
  ⟨3551563,3837652⟩,
  ⟨3551526,3837619⟩,
  ⟨3551488,3837586⟩,
  ⟨3551451,3837553⟩,
  ⟨3551414,3837519⟩,
  ⟨3551377,3837486⟩,
  ⟨3551339,3837453⟩,
  ⟨3551302,3837419⟩,
  ⟨3551265,3837386⟩,
  ⟨3551228,3837353⟩,
  ⟨3551190,3837320⟩,
  ⟨3551153,3837286⟩,
  ⟨3551116,3837253⟩,
  ⟨3551079,3837220⟩,
  ⟨3551041,3837186⟩,
  ⟨3551004,3837153⟩,
  ⟨3550967,3837120⟩,
  ⟨3550930,3837087⟩,
  ⟨3550893,3837053⟩,
  ⟨3550855,3837020⟩,
  ⟨3550818,3836987⟩,
  ⟨3550781,3836954⟩,
  ⟨3550744,3836920⟩,
  ⟨3550707,3836887⟩,
  ⟨3550669,3836854⟩,
  ⟨3550632,3836821⟩,
  ⟨3550595,3836787⟩,
  ⟨3550558,3836754⟩,
  ⟨3550521,3836721⟩,
  ⟨3550483,3836688⟩,
  ⟨3550446,3836654⟩
]

theorem screenB577900Block14752_14784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14752 screenB577900Boundary14784 screenB577900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14752 screenB577900Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14784_14816 : List CellEndpoint := [
  ⟨3550409,3836621⟩,
  ⟨3550372,3836588⟩,
  ⟨3550335,3836555⟩,
  ⟨3550297,3836521⟩,
  ⟨3550260,3836488⟩,
  ⟨3550223,3836455⟩,
  ⟨3550186,3836422⟩,
  ⟨3550149,3836389⟩,
  ⟨3550112,3836355⟩,
  ⟨3550074,3836322⟩,
  ⟨3550037,3836289⟩,
  ⟨3550000,3836256⟩,
  ⟨3549963,3836222⟩,
  ⟨3549926,3836189⟩,
  ⟨3549889,3836156⟩,
  ⟨3549851,3836123⟩,
  ⟨3549814,3836090⟩,
  ⟨3549777,3836056⟩,
  ⟨3549740,3836023⟩,
  ⟨3549703,3835990⟩,
  ⟨3549666,3835957⟩,
  ⟨3549628,3835924⟩,
  ⟨3549591,3835890⟩,
  ⟨3549554,3835857⟩,
  ⟨3549517,3835824⟩,
  ⟨3549480,3835791⟩,
  ⟨3549443,3835758⟩,
  ⟨3549406,3835724⟩,
  ⟨3549368,3835691⟩,
  ⟨3549331,3835658⟩,
  ⟨3549294,3835625⟩,
  ⟨3549257,3835592⟩
]

theorem screenB577900Block14784_14816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14784 screenB577900Boundary14816 screenB577900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14784 screenB577900Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14816_14848 : List CellEndpoint := [
  ⟨3549220,3835559⟩,
  ⟨3549183,3835525⟩,
  ⟨3549146,3835492⟩,
  ⟨3549109,3835459⟩,
  ⟨3549071,3835426⟩,
  ⟨3549034,3835393⟩,
  ⟨3548997,3835360⟩,
  ⟨3548960,3835326⟩,
  ⟨3548923,3835293⟩,
  ⟨3548886,3835260⟩,
  ⟨3548849,3835227⟩,
  ⟨3548812,3835194⟩,
  ⟨3548775,3835161⟩,
  ⟨3548738,3835127⟩,
  ⟨3548700,3835094⟩,
  ⟨3548663,3835061⟩,
  ⟨3548626,3835028⟩,
  ⟨3548589,3834995⟩,
  ⟨3548552,3834962⟩,
  ⟨3548515,3834929⟩,
  ⟨3548478,3834895⟩,
  ⟨3548441,3834862⟩,
  ⟨3548404,3834829⟩,
  ⟨3548367,3834796⟩,
  ⟨3548330,3834763⟩,
  ⟨3548293,3834730⟩,
  ⟨3548255,3834697⟩,
  ⟨3548218,3834664⟩,
  ⟨3548181,3834630⟩,
  ⟨3548144,3834597⟩,
  ⟨3548107,3834564⟩,
  ⟨3548070,3834531⟩
]

theorem screenB577900Block14816_14848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14816 screenB577900Boundary14848 screenB577900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14816 screenB577900Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14848_14880 : List CellEndpoint := [
  ⟨3548033,3834498⟩,
  ⟨3547996,3834465⟩,
  ⟨3547959,3834432⟩,
  ⟨3547922,3834399⟩,
  ⟨3547885,3834366⟩,
  ⟨3547848,3834332⟩,
  ⟨3547811,3834299⟩,
  ⟨3547774,3834266⟩,
  ⟨3547737,3834233⟩,
  ⟨3547700,3834200⟩,
  ⟨3547663,3834167⟩,
  ⟨3547626,3834134⟩,
  ⟨3547589,3834101⟩,
  ⟨3547551,3834068⟩,
  ⟨3547514,3834035⟩,
  ⟨3547477,3834002⟩,
  ⟨3547440,3833968⟩,
  ⟨3547403,3833935⟩,
  ⟨3547366,3833902⟩,
  ⟨3547329,3833869⟩,
  ⟨3547292,3833836⟩,
  ⟨3547255,3833803⟩,
  ⟨3547218,3833770⟩,
  ⟨3547181,3833737⟩,
  ⟨3547144,3833704⟩,
  ⟨3547107,3833671⟩,
  ⟨3547070,3833638⟩,
  ⟨3547033,3833605⟩,
  ⟨3546996,3833572⟩,
  ⟨3546959,3833539⟩,
  ⟨3546922,3833506⟩,
  ⟨3546885,3833472⟩
]

theorem screenB577900Block14848_14880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14848 screenB577900Boundary14880 screenB577900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14848 screenB577900Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14880_14912 : List CellEndpoint := [
  ⟨3546848,3833439⟩,
  ⟨3546811,3833406⟩,
  ⟨3546774,3833373⟩,
  ⟨3546737,3833340⟩,
  ⟨3546700,3833307⟩,
  ⟨3546663,3833274⟩,
  ⟨3546626,3833241⟩,
  ⟨3546589,3833208⟩,
  ⟨3546552,3833175⟩,
  ⟨3546515,3833142⟩,
  ⟨3546478,3833109⟩,
  ⟨3546441,3833076⟩,
  ⟨3546404,3833043⟩,
  ⟨3546367,3833010⟩,
  ⟨3546330,3832977⟩,
  ⟨3546293,3832944⟩,
  ⟨3546256,3832911⟩,
  ⟨3546219,3832878⟩,
  ⟨3546182,3832845⟩,
  ⟨3546145,3832812⟩,
  ⟨3546109,3832779⟩,
  ⟨3546072,3832746⟩,
  ⟨3546035,3832713⟩,
  ⟨3545998,3832680⟩,
  ⟨3545961,3832647⟩,
  ⟨3545924,3832614⟩,
  ⟨3545887,3832581⟩,
  ⟨3545850,3832548⟩,
  ⟨3545813,3832515⟩,
  ⟨3545776,3832482⟩,
  ⟨3545739,3832449⟩,
  ⟨3545702,3832416⟩
]

theorem screenB577900Block14880_14912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14880 screenB577900Boundary14912 screenB577900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14880 screenB577900Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14912_14944 : List CellEndpoint := [
  ⟨3545665,3832383⟩,
  ⟨3545628,3832350⟩,
  ⟨3545591,3832317⟩,
  ⟨3545554,3832284⟩,
  ⟨3545517,3832251⟩,
  ⟨3545480,3832218⟩,
  ⟨3545443,3832185⟩,
  ⟨3545407,3832152⟩,
  ⟨3545370,3832119⟩,
  ⟨3545333,3832086⟩,
  ⟨3545296,3832053⟩,
  ⟨3545259,3832020⟩,
  ⟨3545222,3831987⟩,
  ⟨3545185,3831954⟩,
  ⟨3545148,3831921⟩,
  ⟨3545111,3831888⟩,
  ⟨3545074,3831855⟩,
  ⟨3545037,3831822⟩,
  ⟨3545000,3831789⟩,
  ⟨3544964,3831757⟩,
  ⟨3544927,3831724⟩,
  ⟨3544890,3831691⟩,
  ⟨3544853,3831658⟩,
  ⟨3544816,3831625⟩,
  ⟨3544779,3831592⟩,
  ⟨3544742,3831559⟩,
  ⟨3544705,3831526⟩,
  ⟨3544668,3831493⟩,
  ⟨3544632,3831460⟩,
  ⟨3544595,3831427⟩,
  ⟨3544558,3831394⟩,
  ⟨3544521,3831361⟩
]

theorem screenB577900Block14912_14944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14912 screenB577900Boundary14944 screenB577900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14912 screenB577900Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14944_14976 : List CellEndpoint := [
  ⟨3544484,3831328⟩,
  ⟨3544447,3831295⟩,
  ⟨3544410,3831263⟩,
  ⟨3544373,3831230⟩,
  ⟨3544337,3831197⟩,
  ⟨3544300,3831164⟩,
  ⟨3544263,3831131⟩,
  ⟨3544226,3831098⟩,
  ⟨3544189,3831065⟩,
  ⟨3544152,3831032⟩,
  ⟨3544115,3830999⟩,
  ⟨3544078,3830966⟩,
  ⟨3544042,3830933⟩,
  ⟨3544005,3830901⟩,
  ⟨3543968,3830868⟩,
  ⟨3543931,3830835⟩,
  ⟨3543894,3830802⟩,
  ⟨3543857,3830769⟩,
  ⟨3543821,3830736⟩,
  ⟨3543784,3830703⟩,
  ⟨3543747,3830670⟩,
  ⟨3543710,3830637⟩,
  ⟨3543673,3830605⟩,
  ⟨3543636,3830572⟩,
  ⟨3543600,3830539⟩,
  ⟨3543563,3830506⟩,
  ⟨3543526,3830473⟩,
  ⟨3543489,3830440⟩,
  ⟨3543452,3830407⟩,
  ⟨3543415,3830374⟩,
  ⟨3543379,3830342⟩,
  ⟨3543342,3830309⟩
]

theorem screenB577900Block14944_14976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14944 screenB577900Boundary14976 screenB577900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14944 screenB577900Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14976_15008 : List CellEndpoint := [
  ⟨3543305,3830276⟩,
  ⟨3543268,3830243⟩,
  ⟨3543231,3830210⟩,
  ⟨3543195,3830177⟩,
  ⟨3543158,3830144⟩,
  ⟨3543121,3830112⟩,
  ⟨3543084,3830079⟩,
  ⟨3543047,3830046⟩,
  ⟨3543011,3830013⟩,
  ⟨3542974,3829980⟩,
  ⟨3542937,3829947⟩,
  ⟨3542900,3829914⟩,
  ⟨3542863,3829882⟩,
  ⟨3542827,3829849⟩,
  ⟨3542790,3829816⟩,
  ⟨3542753,3829783⟩,
  ⟨3542716,3829750⟩,
  ⟨3542679,3829718⟩,
  ⟨3542643,3829685⟩,
  ⟨3542606,3829652⟩,
  ⟨3542569,3829619⟩,
  ⟨3542532,3829586⟩,
  ⟨3542496,3829553⟩,
  ⟨3542459,3829521⟩,
  ⟨3542422,3829488⟩,
  ⟨3542385,3829455⟩,
  ⟨3542349,3829422⟩,
  ⟨3542312,3829389⟩,
  ⟨3542275,3829357⟩,
  ⟨3542238,3829324⟩,
  ⟨3542201,3829291⟩,
  ⟨3542165,3829258⟩
]

theorem screenB577900Block14976_15008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14976 screenB577900Boundary15008 screenB577900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14976 screenB577900Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15008_15040 : List CellEndpoint := [
  ⟨3542128,3829225⟩,
  ⟨3542091,3829193⟩,
  ⟨3542054,3829160⟩,
  ⟨3542018,3829127⟩,
  ⟨3541981,3829094⟩,
  ⟨3541944,3829061⟩,
  ⟨3541908,3829029⟩,
  ⟨3541871,3828996⟩,
  ⟨3541834,3828963⟩,
  ⟨3541797,3828930⟩,
  ⟨3541761,3828897⟩,
  ⟨3541724,3828865⟩,
  ⟨3541687,3828832⟩,
  ⟨3541650,3828799⟩,
  ⟨3541614,3828766⟩,
  ⟨3541577,3828734⟩,
  ⟨3541540,3828701⟩,
  ⟨3541503,3828668⟩,
  ⟨3541467,3828635⟩,
  ⟨3541430,3828602⟩,
  ⟨3541393,3828570⟩,
  ⟨3541357,3828537⟩,
  ⟨3541320,3828504⟩,
  ⟨3541283,3828471⟩,
  ⟨3541247,3828439⟩,
  ⟨3541210,3828406⟩,
  ⟨3541173,3828373⟩,
  ⟨3541136,3828340⟩,
  ⟨3541100,3828308⟩,
  ⟨3541063,3828275⟩,
  ⟨3541026,3828242⟩,
  ⟨3540990,3828209⟩
]

theorem screenB577900Block15008_15040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15008 screenB577900Boundary15040 screenB577900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15008 screenB577900Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15040_15072 : List CellEndpoint := [
  ⟨3540953,3828177⟩,
  ⟨3540916,3828144⟩,
  ⟨3540879,3828111⟩,
  ⟨3540843,3828079⟩,
  ⟨3540806,3828046⟩,
  ⟨3540769,3828013⟩,
  ⟨3540733,3827980⟩,
  ⟨3540696,3827948⟩,
  ⟨3540659,3827915⟩,
  ⟨3540623,3827882⟩,
  ⟨3540586,3827849⟩,
  ⟨3540549,3827817⟩,
  ⟨3540513,3827784⟩,
  ⟨3540476,3827751⟩,
  ⟨3540439,3827719⟩,
  ⟨3540403,3827686⟩,
  ⟨3540366,3827653⟩,
  ⟨3540329,3827621⟩,
  ⟨3540293,3827588⟩,
  ⟨3540256,3827555⟩,
  ⟨3540219,3827522⟩,
  ⟨3540183,3827490⟩,
  ⟨3540146,3827457⟩,
  ⟨3540109,3827424⟩,
  ⟨3540073,3827392⟩,
  ⟨3540036,3827359⟩,
  ⟨3539999,3827326⟩,
  ⟨3539963,3827294⟩,
  ⟨3539926,3827261⟩,
  ⟨3539889,3827228⟩,
  ⟨3539853,3827196⟩,
  ⟨3539816,3827163⟩
]

theorem screenB577900Block15040_15072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15040 screenB577900Boundary15072 screenB577900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15040 screenB577900Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15072_15104 : List CellEndpoint := [
  ⟨3539780,3827130⟩,
  ⟨3539743,3827097⟩,
  ⟨3539706,3827065⟩,
  ⟨3539670,3827032⟩,
  ⟨3539633,3826999⟩,
  ⟨3539596,3826967⟩,
  ⟨3539560,3826934⟩,
  ⟨3539523,3826901⟩,
  ⟨3539486,3826869⟩,
  ⟨3539450,3826836⟩,
  ⟨3539413,3826804⟩,
  ⟨3539377,3826771⟩,
  ⟨3539340,3826738⟩,
  ⟨3539303,3826706⟩,
  ⟨3539267,3826673⟩,
  ⟨3539230,3826640⟩,
  ⟨3539194,3826608⟩,
  ⟨3539157,3826575⟩,
  ⟨3539120,3826542⟩,
  ⟨3539084,3826510⟩,
  ⟨3539047,3826477⟩,
  ⟨3539011,3826444⟩,
  ⟨3538974,3826412⟩,
  ⟨3538937,3826379⟩,
  ⟨3538901,3826347⟩,
  ⟨3538864,3826314⟩,
  ⟨3538828,3826281⟩,
  ⟨3538791,3826249⟩,
  ⟨3538755,3826216⟩,
  ⟨3538718,3826183⟩,
  ⟨3538681,3826151⟩,
  ⟨3538645,3826118⟩
]

theorem screenB577900Block15072_15104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15072 screenB577900Boundary15104 screenB577900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15072 screenB577900Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15104_15136 : List CellEndpoint := [
  ⟨3538608,3826086⟩,
  ⟨3538572,3826053⟩,
  ⟨3538535,3826020⟩,
  ⟨3538498,3825988⟩,
  ⟨3538462,3825955⟩,
  ⟨3538425,3825922⟩,
  ⟨3538389,3825890⟩,
  ⟨3538352,3825857⟩,
  ⟨3538316,3825825⟩,
  ⟨3538279,3825792⟩,
  ⟨3538243,3825759⟩,
  ⟨3538206,3825727⟩,
  ⟨3538169,3825694⟩,
  ⟨3538133,3825662⟩,
  ⟨3538096,3825629⟩,
  ⟨3538060,3825597⟩,
  ⟨3538023,3825564⟩,
  ⟨3537987,3825531⟩,
  ⟨3537950,3825499⟩,
  ⟨3537914,3825466⟩,
  ⟨3537877,3825434⟩,
  ⟨3537841,3825401⟩,
  ⟨3537804,3825368⟩,
  ⟨3537768,3825336⟩,
  ⟨3537731,3825303⟩,
  ⟨3537694,3825271⟩,
  ⟨3537658,3825238⟩,
  ⟨3537621,3825206⟩,
  ⟨3537585,3825173⟩,
  ⟨3537548,3825141⟩,
  ⟨3537512,3825108⟩,
  ⟨3537475,3825075⟩
]

theorem screenB577900Block15104_15136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15104 screenB577900Boundary15136 screenB577900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15104 screenB577900Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15136_15168 : List CellEndpoint := [
  ⟨3537439,3825043⟩,
  ⟨3537402,3825010⟩,
  ⟨3537366,3824978⟩,
  ⟨3537329,3824945⟩,
  ⟨3537293,3824913⟩,
  ⟨3537256,3824880⟩,
  ⟨3537220,3824848⟩,
  ⟨3537183,3824815⟩,
  ⟨3537147,3824783⟩,
  ⟨3537110,3824750⟩,
  ⟨3537074,3824717⟩,
  ⟨3537037,3824685⟩,
  ⟨3537001,3824652⟩,
  ⟨3536964,3824620⟩,
  ⟨3536928,3824587⟩,
  ⟨3536891,3824555⟩,
  ⟨3536855,3824522⟩,
  ⟨3536818,3824490⟩,
  ⟨3536782,3824457⟩,
  ⟨3536746,3824425⟩,
  ⟨3536709,3824392⟩,
  ⟨3536673,3824360⟩,
  ⟨3536636,3824327⟩,
  ⟨3536600,3824295⟩,
  ⟨3536563,3824262⟩,
  ⟨3536527,3824230⟩,
  ⟨3536490,3824197⟩,
  ⟨3536454,3824165⟩,
  ⟨3536417,3824132⟩,
  ⟨3536381,3824100⟩,
  ⟨3536344,3824067⟩,
  ⟨3536308,3824035⟩
]

theorem screenB577900Block15136_15168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15136 screenB577900Boundary15168 screenB577900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15136 screenB577900Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15168_15200 : List CellEndpoint := [
  ⟨3536272,3824002⟩,
  ⟨3536235,3823970⟩,
  ⟨3536199,3823937⟩,
  ⟨3536162,3823905⟩,
  ⟨3536126,3823872⟩,
  ⟨3536089,3823840⟩,
  ⟨3536053,3823807⟩,
  ⟨3536016,3823775⟩,
  ⟨3535980,3823742⟩,
  ⟨3535944,3823710⟩,
  ⟨3535907,3823677⟩,
  ⟨3535871,3823645⟩,
  ⟨3535834,3823612⟩,
  ⟨3535798,3823580⟩,
  ⟨3535761,3823547⟩,
  ⟨3535725,3823515⟩,
  ⟨3535689,3823483⟩,
  ⟨3535652,3823450⟩,
  ⟨3535616,3823418⟩,
  ⟨3535579,3823385⟩,
  ⟨3535543,3823353⟩,
  ⟨3535507,3823320⟩,
  ⟨3535470,3823288⟩,
  ⟨3535434,3823255⟩,
  ⟨3535397,3823223⟩,
  ⟨3535361,3823190⟩,
  ⟨3535324,3823158⟩,
  ⟨3535288,3823126⟩,
  ⟨3535252,3823093⟩,
  ⟨3535215,3823061⟩,
  ⟨3535179,3823028⟩,
  ⟨3535142,3822996⟩
]

theorem screenB577900Block15168_15200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15168 screenB577900Boundary15200 screenB577900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15168 screenB577900Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15200_15232 : List CellEndpoint := [
  ⟨3535106,3822963⟩,
  ⟨3535070,3822931⟩,
  ⟨3535033,3822899⟩,
  ⟨3534997,3822866⟩,
  ⟨3534961,3822834⟩,
  ⟨3534924,3822801⟩,
  ⟨3534888,3822769⟩,
  ⟨3534851,3822736⟩,
  ⟨3534815,3822704⟩,
  ⟨3534779,3822672⟩,
  ⟨3534742,3822639⟩,
  ⟨3534706,3822607⟩,
  ⟨3534669,3822574⟩,
  ⟨3534633,3822542⟩,
  ⟨3534597,3822510⟩,
  ⟨3534560,3822477⟩,
  ⟨3534524,3822445⟩,
  ⟨3534488,3822412⟩,
  ⟨3534451,3822380⟩,
  ⟨3534415,3822348⟩,
  ⟨3534379,3822315⟩,
  ⟨3534342,3822283⟩,
  ⟨3534306,3822250⟩,
  ⟨3534270,3822218⟩,
  ⟨3534233,3822186⟩,
  ⟨3534197,3822153⟩,
  ⟨3534160,3822121⟩,
  ⟨3534124,3822088⟩,
  ⟨3534088,3822056⟩,
  ⟨3534051,3822024⟩,
  ⟨3534015,3821991⟩,
  ⟨3533979,3821959⟩
]

theorem screenB577900Block15200_15232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15200 screenB577900Boundary15232 screenB577900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15200 screenB577900Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15232_15264 : List CellEndpoint := [
  ⟨3533942,3821927⟩,
  ⟨3533906,3821894⟩,
  ⟨3533870,3821862⟩,
  ⟨3533833,3821829⟩,
  ⟨3533797,3821797⟩,
  ⟨3533761,3821765⟩,
  ⟨3533724,3821732⟩,
  ⟨3533688,3821700⟩,
  ⟨3533652,3821668⟩,
  ⟨3533615,3821635⟩,
  ⟨3533579,3821603⟩,
  ⟨3533543,3821571⟩,
  ⟨3533506,3821538⟩,
  ⟨3533470,3821506⟩,
  ⟨3533434,3821474⟩,
  ⟨3533398,3821441⟩,
  ⟨3533361,3821409⟩,
  ⟨3533325,3821376⟩,
  ⟨3533289,3821344⟩,
  ⟨3533252,3821312⟩,
  ⟨3533216,3821279⟩,
  ⟨3533180,3821247⟩,
  ⟨3533143,3821215⟩,
  ⟨3533107,3821182⟩,
  ⟨3533071,3821150⟩,
  ⟨3533035,3821118⟩,
  ⟨3532998,3821086⟩,
  ⟨3532962,3821053⟩,
  ⟨3532926,3821021⟩,
  ⟨3532889,3820989⟩,
  ⟨3532853,3820956⟩,
  ⟨3532817,3820924⟩
]

theorem screenB577900Block15232_15264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15232 screenB577900Boundary15264 screenB577900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15232 screenB577900Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15264_15296 : List CellEndpoint := [
  ⟨3532781,3820892⟩,
  ⟨3532744,3820859⟩,
  ⟨3532708,3820827⟩,
  ⟨3532672,3820795⟩,
  ⟨3532636,3820762⟩,
  ⟨3532599,3820730⟩,
  ⟨3532563,3820698⟩,
  ⟨3532527,3820665⟩,
  ⟨3532490,3820633⟩,
  ⟨3532454,3820601⟩,
  ⟨3532418,3820569⟩,
  ⟨3532382,3820536⟩,
  ⟨3532345,3820504⟩,
  ⟨3532309,3820472⟩,
  ⟨3532273,3820439⟩,
  ⟨3532237,3820407⟩,
  ⟨3532200,3820375⟩,
  ⟨3532164,3820343⟩,
  ⟨3532128,3820310⟩,
  ⟨3532092,3820278⟩,
  ⟨3532055,3820246⟩,
  ⟨3532019,3820213⟩,
  ⟨3531983,3820181⟩,
  ⟨3531947,3820149⟩,
  ⟨3531911,3820117⟩,
  ⟨3531874,3820084⟩,
  ⟨3531838,3820052⟩,
  ⟨3531802,3820020⟩,
  ⟨3531766,3819988⟩,
  ⟨3531729,3819955⟩,
  ⟨3531693,3819923⟩,
  ⟨3531657,3819891⟩
]

theorem screenB577900Block15264_15296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15264 screenB577900Boundary15296 screenB577900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15264 screenB577900Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15296_15328 : List CellEndpoint := [
  ⟨3531621,3819859⟩,
  ⟨3531585,3819826⟩,
  ⟨3531548,3819794⟩,
  ⟨3531512,3819762⟩,
  ⟨3531476,3819730⟩,
  ⟨3531440,3819697⟩,
  ⟨3531404,3819665⟩,
  ⟨3531367,3819633⟩,
  ⟨3531331,3819601⟩,
  ⟨3531295,3819568⟩,
  ⟨3531259,3819536⟩,
  ⟨3531223,3819504⟩,
  ⟨3531186,3819472⟩,
  ⟨3531150,3819439⟩,
  ⟨3531114,3819407⟩,
  ⟨3531078,3819375⟩,
  ⟨3531042,3819343⟩,
  ⟨3531005,3819311⟩,
  ⟨3530969,3819278⟩,
  ⟨3530933,3819246⟩,
  ⟨3530897,3819214⟩,
  ⟨3530861,3819182⟩,
  ⟨3530825,3819150⟩,
  ⟨3530788,3819117⟩,
  ⟨3530752,3819085⟩,
  ⟨3530716,3819053⟩,
  ⟨3530680,3819021⟩,
  ⟨3530644,3818988⟩,
  ⟨3530607,3818956⟩,
  ⟨3530571,3818924⟩,
  ⟨3530535,3818892⟩,
  ⟨3530499,3818860⟩
]

theorem screenB577900Block15296_15328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15296 screenB577900Boundary15328 screenB577900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15296 screenB577900Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows15328_15360 : List CellEndpoint := [
  ⟨3530463,3818828⟩,
  ⟨3530427,3818795⟩,
  ⟨3530391,3818763⟩,
  ⟨3530354,3818731⟩,
  ⟨3530318,3818699⟩,
  ⟨3530282,3818667⟩,
  ⟨3530246,3818634⟩,
  ⟨3530210,3818602⟩,
  ⟨3530174,3818570⟩,
  ⟨3530138,3818538⟩,
  ⟨3530101,3818506⟩,
  ⟨3530065,3818474⟩,
  ⟨3530029,3818441⟩,
  ⟨3529993,3818409⟩,
  ⟨3529957,3818377⟩,
  ⟨3529921,3818345⟩,
  ⟨3529885,3818313⟩,
  ⟨3529848,3818281⟩,
  ⟨3529812,3818248⟩,
  ⟨3529776,3818216⟩,
  ⟨3529740,3818184⟩,
  ⟨3529704,3818152⟩,
  ⟨3529668,3818120⟩,
  ⟨3529632,3818088⟩,
  ⟨3529596,3818055⟩,
  ⟨3529560,3818023⟩,
  ⟨3529523,3817991⟩,
  ⟨3529487,3817959⟩,
  ⟨3529451,3817927⟩,
  ⟨3529415,3817895⟩,
  ⟨3529379,3817863⟩,
  ⟨3529343,3817830⟩
]

theorem screenB577900Block15328_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15328 screenB577900Boundary15360 screenB577900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 15328 screenB577900Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14336_14400 : List CellEndpoint := screenB577900Rows14336_14368++screenB577900Rows14368_14400
theorem screenB577900Block14336_14400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary14400 screenB577900Rows14336_14400 :=
  screenB577900Block14336_14368.append screenB577900Block14368_14400

def screenB577900Rows14400_14464 : List CellEndpoint := screenB577900Rows14400_14432++screenB577900Rows14432_14464
theorem screenB577900Block14400_14464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14400 screenB577900Boundary14464 screenB577900Rows14400_14464 :=
  screenB577900Block14400_14432.append screenB577900Block14432_14464

def screenB577900Rows14336_14464 : List CellEndpoint := screenB577900Rows14336_14400++screenB577900Rows14400_14464
theorem screenB577900Block14336_14464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary14464 screenB577900Rows14336_14464 :=
  screenB577900Block14336_14400.append screenB577900Block14400_14464

def screenB577900Rows14464_14528 : List CellEndpoint := screenB577900Rows14464_14496++screenB577900Rows14496_14528
theorem screenB577900Block14464_14528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14464 screenB577900Boundary14528 screenB577900Rows14464_14528 :=
  screenB577900Block14464_14496.append screenB577900Block14496_14528

def screenB577900Rows14528_14592 : List CellEndpoint := screenB577900Rows14528_14560++screenB577900Rows14560_14592
theorem screenB577900Block14528_14592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14528 screenB577900Boundary14592 screenB577900Rows14528_14592 :=
  screenB577900Block14528_14560.append screenB577900Block14560_14592

def screenB577900Rows14464_14592 : List CellEndpoint := screenB577900Rows14464_14528++screenB577900Rows14528_14592
theorem screenB577900Block14464_14592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14464 screenB577900Boundary14592 screenB577900Rows14464_14592 :=
  screenB577900Block14464_14528.append screenB577900Block14528_14592

def screenB577900Rows14336_14592 : List CellEndpoint := screenB577900Rows14336_14464++screenB577900Rows14464_14592
theorem screenB577900Block14336_14592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary14592 screenB577900Rows14336_14592 :=
  screenB577900Block14336_14464.append screenB577900Block14464_14592

def screenB577900Rows14592_14656 : List CellEndpoint := screenB577900Rows14592_14624++screenB577900Rows14624_14656
theorem screenB577900Block14592_14656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14592 screenB577900Boundary14656 screenB577900Rows14592_14656 :=
  screenB577900Block14592_14624.append screenB577900Block14624_14656

def screenB577900Rows14656_14720 : List CellEndpoint := screenB577900Rows14656_14688++screenB577900Rows14688_14720
theorem screenB577900Block14656_14720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14656 screenB577900Boundary14720 screenB577900Rows14656_14720 :=
  screenB577900Block14656_14688.append screenB577900Block14688_14720

def screenB577900Rows14592_14720 : List CellEndpoint := screenB577900Rows14592_14656++screenB577900Rows14656_14720
theorem screenB577900Block14592_14720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14592 screenB577900Boundary14720 screenB577900Rows14592_14720 :=
  screenB577900Block14592_14656.append screenB577900Block14656_14720

def screenB577900Rows14720_14784 : List CellEndpoint := screenB577900Rows14720_14752++screenB577900Rows14752_14784
theorem screenB577900Block14720_14784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14720 screenB577900Boundary14784 screenB577900Rows14720_14784 :=
  screenB577900Block14720_14752.append screenB577900Block14752_14784

def screenB577900Rows14784_14848 : List CellEndpoint := screenB577900Rows14784_14816++screenB577900Rows14816_14848
theorem screenB577900Block14784_14848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14784 screenB577900Boundary14848 screenB577900Rows14784_14848 :=
  screenB577900Block14784_14816.append screenB577900Block14816_14848

def screenB577900Rows14720_14848 : List CellEndpoint := screenB577900Rows14720_14784++screenB577900Rows14784_14848
theorem screenB577900Block14720_14848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14720 screenB577900Boundary14848 screenB577900Rows14720_14848 :=
  screenB577900Block14720_14784.append screenB577900Block14784_14848

def screenB577900Rows14592_14848 : List CellEndpoint := screenB577900Rows14592_14720++screenB577900Rows14720_14848
theorem screenB577900Block14592_14848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14592 screenB577900Boundary14848 screenB577900Rows14592_14848 :=
  screenB577900Block14592_14720.append screenB577900Block14720_14848

def screenB577900Rows14336_14848 : List CellEndpoint := screenB577900Rows14336_14592++screenB577900Rows14592_14848
theorem screenB577900Block14336_14848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary14848 screenB577900Rows14336_14848 :=
  screenB577900Block14336_14592.append screenB577900Block14592_14848

def screenB577900Rows14848_14912 : List CellEndpoint := screenB577900Rows14848_14880++screenB577900Rows14880_14912
theorem screenB577900Block14848_14912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14848 screenB577900Boundary14912 screenB577900Rows14848_14912 :=
  screenB577900Block14848_14880.append screenB577900Block14880_14912

def screenB577900Rows14912_14976 : List CellEndpoint := screenB577900Rows14912_14944++screenB577900Rows14944_14976
theorem screenB577900Block14912_14976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14912 screenB577900Boundary14976 screenB577900Rows14912_14976 :=
  screenB577900Block14912_14944.append screenB577900Block14944_14976

def screenB577900Rows14848_14976 : List CellEndpoint := screenB577900Rows14848_14912++screenB577900Rows14912_14976
theorem screenB577900Block14848_14976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14848 screenB577900Boundary14976 screenB577900Rows14848_14976 :=
  screenB577900Block14848_14912.append screenB577900Block14912_14976

def screenB577900Rows14976_15040 : List CellEndpoint := screenB577900Rows14976_15008++screenB577900Rows15008_15040
theorem screenB577900Block14976_15040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14976 screenB577900Boundary15040 screenB577900Rows14976_15040 :=
  screenB577900Block14976_15008.append screenB577900Block15008_15040

def screenB577900Rows15040_15104 : List CellEndpoint := screenB577900Rows15040_15072++screenB577900Rows15072_15104
theorem screenB577900Block15040_15104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15040 screenB577900Boundary15104 screenB577900Rows15040_15104 :=
  screenB577900Block15040_15072.append screenB577900Block15072_15104

def screenB577900Rows14976_15104 : List CellEndpoint := screenB577900Rows14976_15040++screenB577900Rows15040_15104
theorem screenB577900Block14976_15104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14976 screenB577900Boundary15104 screenB577900Rows14976_15104 :=
  screenB577900Block14976_15040.append screenB577900Block15040_15104

def screenB577900Rows14848_15104 : List CellEndpoint := screenB577900Rows14848_14976++screenB577900Rows14976_15104
theorem screenB577900Block14848_15104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14848 screenB577900Boundary15104 screenB577900Rows14848_15104 :=
  screenB577900Block14848_14976.append screenB577900Block14976_15104

def screenB577900Rows15104_15168 : List CellEndpoint := screenB577900Rows15104_15136++screenB577900Rows15136_15168
theorem screenB577900Block15104_15168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15104 screenB577900Boundary15168 screenB577900Rows15104_15168 :=
  screenB577900Block15104_15136.append screenB577900Block15136_15168

def screenB577900Rows15168_15232 : List CellEndpoint := screenB577900Rows15168_15200++screenB577900Rows15200_15232
theorem screenB577900Block15168_15232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15168 screenB577900Boundary15232 screenB577900Rows15168_15232 :=
  screenB577900Block15168_15200.append screenB577900Block15200_15232

def screenB577900Rows15104_15232 : List CellEndpoint := screenB577900Rows15104_15168++screenB577900Rows15168_15232
theorem screenB577900Block15104_15232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15104 screenB577900Boundary15232 screenB577900Rows15104_15232 :=
  screenB577900Block15104_15168.append screenB577900Block15168_15232

def screenB577900Rows15232_15296 : List CellEndpoint := screenB577900Rows15232_15264++screenB577900Rows15264_15296
theorem screenB577900Block15232_15296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15232 screenB577900Boundary15296 screenB577900Rows15232_15296 :=
  screenB577900Block15232_15264.append screenB577900Block15264_15296

def screenB577900Rows15296_15360 : List CellEndpoint := screenB577900Rows15296_15328++screenB577900Rows15328_15360
theorem screenB577900Block15296_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15296 screenB577900Boundary15360 screenB577900Rows15296_15360 :=
  screenB577900Block15296_15328.append screenB577900Block15328_15360

def screenB577900Rows15232_15360 : List CellEndpoint := screenB577900Rows15232_15296++screenB577900Rows15296_15360
theorem screenB577900Block15232_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15232 screenB577900Boundary15360 screenB577900Rows15232_15360 :=
  screenB577900Block15232_15296.append screenB577900Block15296_15360

def screenB577900Rows15104_15360 : List CellEndpoint := screenB577900Rows15104_15232++screenB577900Rows15232_15360
theorem screenB577900Block15104_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary15104 screenB577900Boundary15360 screenB577900Rows15104_15360 :=
  screenB577900Block15104_15232.append screenB577900Block15232_15360

def screenB577900Rows14848_15360 : List CellEndpoint := screenB577900Rows14848_15104++screenB577900Rows15104_15360
theorem screenB577900Block14848_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14848 screenB577900Boundary15360 screenB577900Rows14848_15360 :=
  screenB577900Block14848_15104.append screenB577900Block15104_15360

def screenB577900Rows14336_15360 : List CellEndpoint := screenB577900Rows14336_14848++screenB577900Rows14848_15360
theorem screenB577900Block14336_15360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary15360 screenB577900Rows14336_15360 :=
  screenB577900Block14336_14848.append screenB577900Block14848_15360

end V8.RealModel.ScreenGrid
