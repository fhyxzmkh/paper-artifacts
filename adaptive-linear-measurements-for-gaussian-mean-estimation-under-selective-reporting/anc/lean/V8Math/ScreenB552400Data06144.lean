import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows06144_06176 : List CellEndpoint := [
  ⟨3984337,4238074⟩,
  ⟨3984260,4238001⟩,
  ⟨3984182,4237928⟩,
  ⟨3984105,4237854⟩,
  ⟨3984028,4237781⟩,
  ⟨3983950,4237708⟩,
  ⟨3983873,4237635⟩,
  ⟨3983796,4237562⟩,
  ⟨3983718,4237489⟩,
  ⟨3983641,4237416⟩,
  ⟨3983564,4237343⟩,
  ⟨3983487,4237270⟩,
  ⟨3983409,4237197⟩,
  ⟨3983332,4237124⟩,
  ⟨3983255,4237051⟩,
  ⟨3983178,4236978⟩,
  ⟨3983101,4236905⟩,
  ⟨3983023,4236833⟩,
  ⟨3982946,4236760⟩,
  ⟨3982869,4236687⟩,
  ⟨3982792,4236614⟩,
  ⟨3982715,4236541⟩,
  ⟨3982638,4236468⟩,
  ⟨3982561,4236395⟩,
  ⟨3982484,4236322⟩,
  ⟨3982407,4236250⟩,
  ⟨3982329,4236177⟩,
  ⟨3982252,4236104⟩,
  ⟨3982175,4236031⟩,
  ⟨3982098,4235958⟩,
  ⟨3982021,4235885⟩,
  ⟨3981944,4235813⟩
]

theorem screenB552400Block06144_06176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary06176 screenB552400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6144 screenB552400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06176_06208 : List CellEndpoint := [
  ⟨3981867,4235740⟩,
  ⟨3981790,4235667⟩,
  ⟨3981713,4235594⟩,
  ⟨3981636,4235522⟩,
  ⟨3981559,4235449⟩,
  ⟨3981482,4235376⟩,
  ⟨3981405,4235304⟩,
  ⟨3981328,4235231⟩,
  ⟨3981252,4235158⟩,
  ⟨3981175,4235086⟩,
  ⟨3981098,4235013⟩,
  ⟨3981021,4234940⟩,
  ⟨3980944,4234868⟩,
  ⟨3980867,4234795⟩,
  ⟨3980790,4234722⟩,
  ⟨3980713,4234650⟩,
  ⟨3980637,4234577⟩,
  ⟨3980560,4234505⟩,
  ⟨3980483,4234432⟩,
  ⟨3980406,4234359⟩,
  ⟨3980329,4234287⟩,
  ⟨3980253,4234214⟩,
  ⟨3980176,4234142⟩,
  ⟨3980099,4234069⟩,
  ⟨3980022,4233997⟩,
  ⟨3979946,4233924⟩,
  ⟨3979869,4233852⟩,
  ⟨3979792,4233779⟩,
  ⟨3979715,4233707⟩,
  ⟨3979639,4233634⟩,
  ⟨3979562,4233562⟩,
  ⟨3979485,4233490⟩
]

theorem screenB552400Block06176_06208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06176 screenB552400Boundary06208 screenB552400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6176 screenB552400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06208_06240 : List CellEndpoint := [
  ⟨3979409,4233417⟩,
  ⟨3979332,4233345⟩,
  ⟨3979255,4233272⟩,
  ⟨3979179,4233200⟩,
  ⟨3979102,4233128⟩,
  ⟨3979026,4233055⟩,
  ⟨3978949,4232983⟩,
  ⟨3978872,4232910⟩,
  ⟨3978796,4232838⟩,
  ⟨3978719,4232766⟩,
  ⟨3978643,4232693⟩,
  ⟨3978566,4232621⟩,
  ⟨3978490,4232549⟩,
  ⟨3978413,4232477⟩,
  ⟨3978337,4232404⟩,
  ⟨3978260,4232332⟩,
  ⟨3978184,4232260⟩,
  ⟨3978107,4232188⟩,
  ⟨3978031,4232115⟩,
  ⟨3977954,4232043⟩,
  ⟨3977878,4231971⟩,
  ⟨3977801,4231899⟩,
  ⟨3977725,4231826⟩,
  ⟨3977649,4231754⟩,
  ⟨3977572,4231682⟩,
  ⟨3977496,4231610⟩,
  ⟨3977419,4231538⟩,
  ⟨3977343,4231466⟩,
  ⟨3977267,4231393⟩,
  ⟨3977190,4231321⟩,
  ⟨3977114,4231249⟩,
  ⟨3977038,4231177⟩
]

theorem screenB552400Block06208_06240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06208 screenB552400Boundary06240 screenB552400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6208 screenB552400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06240_06272 : List CellEndpoint := [
  ⟨3976961,4231105⟩,
  ⟨3976885,4231033⟩,
  ⟨3976809,4230961⟩,
  ⟨3976733,4230889⟩,
  ⟨3976656,4230817⟩,
  ⟨3976580,4230745⟩,
  ⟨3976504,4230673⟩,
  ⟨3976428,4230601⟩,
  ⟨3976351,4230529⟩,
  ⟨3976275,4230457⟩,
  ⟨3976199,4230385⟩,
  ⟨3976123,4230313⟩,
  ⟨3976047,4230241⟩,
  ⟨3975970,4230169⟩,
  ⟨3975894,4230097⟩,
  ⟨3975818,4230025⟩,
  ⟨3975742,4229953⟩,
  ⟨3975666,4229881⟩,
  ⟨3975590,4229809⟩,
  ⟨3975514,4229737⟩,
  ⟨3975438,4229665⟩,
  ⟨3975361,4229594⟩,
  ⟨3975285,4229522⟩,
  ⟨3975209,4229450⟩,
  ⟨3975133,4229378⟩,
  ⟨3975057,4229306⟩,
  ⟨3974981,4229234⟩,
  ⟨3974905,4229163⟩,
  ⟨3974829,4229091⟩,
  ⟨3974753,4229019⟩,
  ⟨3974677,4228947⟩,
  ⟨3974601,4228875⟩
]

theorem screenB552400Block06240_06272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06240 screenB552400Boundary06272 screenB552400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6240 screenB552400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06272_06304 : List CellEndpoint := [
  ⟨3974525,4228804⟩,
  ⟨3974449,4228732⟩,
  ⟨3974373,4228660⟩,
  ⟨3974297,4228589⟩,
  ⟨3974222,4228517⟩,
  ⟨3974146,4228445⟩,
  ⟨3974070,4228373⟩,
  ⟨3973994,4228302⟩,
  ⟨3973918,4228230⟩,
  ⟨3973842,4228158⟩,
  ⟨3973766,4228087⟩,
  ⟨3973690,4228015⟩,
  ⟨3973615,4227943⟩,
  ⟨3973539,4227872⟩,
  ⟨3973463,4227800⟩,
  ⟨3973387,4227729⟩,
  ⟨3973311,4227657⟩,
  ⟨3973235,4227585⟩,
  ⟨3973160,4227514⟩,
  ⟨3973084,4227442⟩,
  ⟨3973008,4227371⟩,
  ⟨3972932,4227299⟩,
  ⟨3972857,4227228⟩,
  ⟨3972781,4227156⟩,
  ⟨3972705,4227085⟩,
  ⟨3972630,4227013⟩,
  ⟨3972554,4226942⟩,
  ⟨3972478,4226870⟩,
  ⟨3972403,4226799⟩,
  ⟨3972327,4226727⟩,
  ⟨3972251,4226656⟩,
  ⟨3972176,4226584⟩
]

theorem screenB552400Block06272_06304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06272 screenB552400Boundary06304 screenB552400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6272 screenB552400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06304_06336 : List CellEndpoint := [
  ⟨3972100,4226513⟩,
  ⟨3972024,4226442⟩,
  ⟨3971949,4226370⟩,
  ⟨3971873,4226299⟩,
  ⟨3971798,4226227⟩,
  ⟨3971722,4226156⟩,
  ⟨3971646,4226085⟩,
  ⟨3971571,4226013⟩,
  ⟨3971495,4225942⟩,
  ⟨3971420,4225871⟩,
  ⟨3971344,4225799⟩,
  ⟨3971269,4225728⟩,
  ⟨3971193,4225657⟩,
  ⟨3971118,4225585⟩,
  ⟨3971042,4225514⟩,
  ⟨3970967,4225443⟩,
  ⟨3970891,4225371⟩,
  ⟨3970816,4225300⟩,
  ⟨3970741,4225229⟩,
  ⟨3970665,4225158⟩,
  ⟨3970590,4225087⟩,
  ⟨3970514,4225015⟩,
  ⟨3970439,4224944⟩,
  ⟨3970364,4224873⟩,
  ⟨3970288,4224802⟩,
  ⟨3970213,4224731⟩,
  ⟨3970137,4224659⟩,
  ⟨3970062,4224588⟩,
  ⟨3969987,4224517⟩,
  ⟨3969911,4224446⟩,
  ⟨3969836,4224375⟩,
  ⟨3969761,4224304⟩
]

theorem screenB552400Block06304_06336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06304 screenB552400Boundary06336 screenB552400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6304 screenB552400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06336_06368 : List CellEndpoint := [
  ⟨3969686,4224233⟩,
  ⟨3969610,4224162⟩,
  ⟨3969535,4224090⟩,
  ⟨3969460,4224019⟩,
  ⟨3969385,4223948⟩,
  ⟨3969309,4223877⟩,
  ⟨3969234,4223806⟩,
  ⟨3969159,4223735⟩,
  ⟨3969084,4223664⟩,
  ⟨3969009,4223593⟩,
  ⟨3968933,4223522⟩,
  ⟨3968858,4223451⟩,
  ⟨3968783,4223380⟩,
  ⟨3968708,4223309⟩,
  ⟨3968633,4223238⟩,
  ⟨3968558,4223167⟩,
  ⟨3968482,4223096⟩,
  ⟨3968407,4223025⟩,
  ⟨3968332,4222955⟩,
  ⟨3968257,4222884⟩,
  ⟨3968182,4222813⟩,
  ⟨3968107,4222742⟩,
  ⟨3968032,4222671⟩,
  ⟨3967957,4222600⟩,
  ⟨3967882,4222529⟩,
  ⟨3967807,4222458⟩,
  ⟨3967732,4222388⟩,
  ⟨3967657,4222317⟩,
  ⟨3967582,4222246⟩,
  ⟨3967507,4222175⟩,
  ⟨3967432,4222104⟩,
  ⟨3967357,4222033⟩
]

theorem screenB552400Block06336_06368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06336 screenB552400Boundary06368 screenB552400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6336 screenB552400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06368_06400 : List CellEndpoint := [
  ⟨3967282,4221963⟩,
  ⟨3967207,4221892⟩,
  ⟨3967132,4221821⟩,
  ⟨3967057,4221750⟩,
  ⟨3966982,4221680⟩,
  ⟨3966907,4221609⟩,
  ⟨3966833,4221538⟩,
  ⟨3966758,4221468⟩,
  ⟨3966683,4221397⟩,
  ⟨3966608,4221326⟩,
  ⟨3966533,4221255⟩,
  ⟨3966458,4221185⟩,
  ⟨3966383,4221114⟩,
  ⟨3966309,4221043⟩,
  ⟨3966234,4220973⟩,
  ⟨3966159,4220902⟩,
  ⟨3966084,4220832⟩,
  ⟨3966009,4220761⟩,
  ⟨3965935,4220690⟩,
  ⟨3965860,4220620⟩,
  ⟨3965785,4220549⟩,
  ⟨3965710,4220479⟩,
  ⟨3965636,4220408⟩,
  ⟨3965561,4220338⟩,
  ⟨3965486,4220267⟩,
  ⟨3965412,4220196⟩,
  ⟨3965337,4220126⟩,
  ⟨3965262,4220055⟩,
  ⟨3965188,4219985⟩,
  ⟨3965113,4219914⟩,
  ⟨3965038,4219844⟩,
  ⟨3964964,4219773⟩
]

theorem screenB552400Block06368_06400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06368 screenB552400Boundary06400 screenB552400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6368 screenB552400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06400_06432 : List CellEndpoint := [
  ⟨3964889,4219703⟩,
  ⟨3964814,4219633⟩,
  ⟨3964740,4219562⟩,
  ⟨3964665,4219492⟩,
  ⟨3964591,4219421⟩,
  ⟨3964516,4219351⟩,
  ⟨3964441,4219280⟩,
  ⟨3964367,4219210⟩,
  ⟨3964292,4219140⟩,
  ⟨3964218,4219069⟩,
  ⟨3964143,4218999⟩,
  ⟨3964069,4218929⟩,
  ⟨3963994,4218858⟩,
  ⟨3963920,4218788⟩,
  ⟨3963845,4218718⟩,
  ⟨3963771,4218647⟩,
  ⟨3963696,4218577⟩,
  ⟨3963622,4218507⟩,
  ⟨3963548,4218436⟩,
  ⟨3963473,4218366⟩,
  ⟨3963399,4218296⟩,
  ⟨3963324,4218226⟩,
  ⟨3963250,4218155⟩,
  ⟨3963176,4218085⟩,
  ⟨3963101,4218015⟩,
  ⟨3963027,4217945⟩,
  ⟨3962952,4217875⟩,
  ⟨3962878,4217804⟩,
  ⟨3962804,4217734⟩,
  ⟨3962729,4217664⟩,
  ⟨3962655,4217594⟩,
  ⟨3962581,4217524⟩
]

theorem screenB552400Block06400_06432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06400 screenB552400Boundary06432 screenB552400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6400 screenB552400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06432_06464 : List CellEndpoint := [
  ⟨3962507,4217454⟩,
  ⟨3962432,4217383⟩,
  ⟨3962358,4217313⟩,
  ⟨3962284,4217243⟩,
  ⟨3962209,4217173⟩,
  ⟨3962135,4217103⟩,
  ⟨3962061,4217033⟩,
  ⟨3961987,4216963⟩,
  ⟨3961913,4216893⟩,
  ⟨3961838,4216823⟩,
  ⟨3961764,4216753⟩,
  ⟨3961690,4216683⟩,
  ⟨3961616,4216613⟩,
  ⟨3961542,4216543⟩,
  ⟨3961468,4216473⟩,
  ⟨3961393,4216403⟩,
  ⟨3961319,4216333⟩,
  ⟨3961245,4216263⟩,
  ⟨3961171,4216193⟩,
  ⟨3961097,4216123⟩,
  ⟨3961023,4216053⟩,
  ⟨3960949,4215983⟩,
  ⟨3960875,4215913⟩,
  ⟨3960801,4215843⟩,
  ⟨3960727,4215773⟩,
  ⟨3960653,4215703⟩,
  ⟨3960578,4215633⟩,
  ⟨3960504,4215563⟩,
  ⟨3960430,4215494⟩,
  ⟨3960356,4215424⟩,
  ⟨3960282,4215354⟩,
  ⟨3960209,4215284⟩
]

theorem screenB552400Block06432_06464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06432 screenB552400Boundary06464 screenB552400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6432 screenB552400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06464_06496 : List CellEndpoint := [
  ⟨3960135,4215214⟩,
  ⟨3960061,4215144⟩,
  ⟨3959987,4215075⟩,
  ⟨3959913,4215005⟩,
  ⟨3959839,4214935⟩,
  ⟨3959765,4214865⟩,
  ⟨3959691,4214795⟩,
  ⟨3959617,4214726⟩,
  ⟨3959543,4214656⟩,
  ⟨3959469,4214586⟩,
  ⟨3959395,4214516⟩,
  ⟨3959322,4214447⟩,
  ⟨3959248,4214377⟩,
  ⟨3959174,4214307⟩,
  ⟨3959100,4214238⟩,
  ⟨3959026,4214168⟩,
  ⟨3958952,4214098⟩,
  ⟨3958879,4214029⟩,
  ⟨3958805,4213959⟩,
  ⟨3958731,4213889⟩,
  ⟨3958657,4213820⟩,
  ⟨3958584,4213750⟩,
  ⟨3958510,4213680⟩,
  ⟨3958436,4213611⟩,
  ⟨3958362,4213541⟩,
  ⟨3958289,4213472⟩,
  ⟨3958215,4213402⟩,
  ⟨3958141,4213332⟩,
  ⟨3958068,4213263⟩,
  ⟨3957994,4213193⟩,
  ⟨3957920,4213124⟩,
  ⟨3957846,4213054⟩
]

theorem screenB552400Block06464_06496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06464 screenB552400Boundary06496 screenB552400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6464 screenB552400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06496_06528 : List CellEndpoint := [
  ⟨3957773,4212985⟩,
  ⟨3957699,4212915⟩,
  ⟨3957626,4212846⟩,
  ⟨3957552,4212776⟩,
  ⟨3957478,4212707⟩,
  ⟨3957405,4212637⟩,
  ⟨3957331,4212568⟩,
  ⟨3957258,4212498⟩,
  ⟨3957184,4212429⟩,
  ⟨3957110,4212359⟩,
  ⟨3957037,4212290⟩,
  ⟨3956963,4212221⟩,
  ⟨3956890,4212151⟩,
  ⟨3956816,4212082⟩,
  ⟨3956743,4212012⟩,
  ⟨3956669,4211943⟩,
  ⟨3956596,4211874⟩,
  ⟨3956522,4211804⟩,
  ⟨3956449,4211735⟩,
  ⟨3956375,4211666⟩,
  ⟨3956302,4211596⟩,
  ⟨3956228,4211527⟩,
  ⟨3956155,4211458⟩,
  ⟨3956082,4211388⟩,
  ⟨3956008,4211319⟩,
  ⟨3955935,4211250⟩,
  ⟨3955861,4211181⟩,
  ⟨3955788,4211111⟩,
  ⟨3955715,4211042⟩,
  ⟨3955641,4210973⟩,
  ⟨3955568,4210904⟩,
  ⟨3955495,4210834⟩
]

theorem screenB552400Block06496_06528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06496 screenB552400Boundary06528 screenB552400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6496 screenB552400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06528_06560 : List CellEndpoint := [
  ⟨3955421,4210765⟩,
  ⟨3955348,4210696⟩,
  ⟨3955275,4210627⟩,
  ⟨3955201,4210558⟩,
  ⟨3955128,4210488⟩,
  ⟨3955055,4210419⟩,
  ⟨3954982,4210350⟩,
  ⟨3954908,4210281⟩,
  ⟨3954835,4210212⟩,
  ⟨3954762,4210143⟩,
  ⟨3954689,4210074⟩,
  ⟨3954615,4210005⟩,
  ⟨3954542,4209935⟩,
  ⟨3954469,4209866⟩,
  ⟨3954396,4209797⟩,
  ⟨3954323,4209728⟩,
  ⟨3954249,4209659⟩,
  ⟨3954176,4209590⟩,
  ⟨3954103,4209521⟩,
  ⟨3954030,4209452⟩,
  ⟨3953957,4209383⟩,
  ⟨3953884,4209314⟩,
  ⟨3953811,4209245⟩,
  ⟨3953737,4209176⟩,
  ⟨3953664,4209107⟩,
  ⟨3953591,4209038⟩,
  ⟨3953518,4208969⟩,
  ⟨3953445,4208900⟩,
  ⟨3953372,4208831⟩,
  ⟨3953299,4208762⟩,
  ⟨3953226,4208693⟩,
  ⟨3953153,4208624⟩
]

theorem screenB552400Block06528_06560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06528 screenB552400Boundary06560 screenB552400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6528 screenB552400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06560_06592 : List CellEndpoint := [
  ⟨3953080,4208555⟩,
  ⟨3953007,4208487⟩,
  ⟨3952934,4208418⟩,
  ⟨3952861,4208349⟩,
  ⟨3952788,4208280⟩,
  ⟨3952715,4208211⟩,
  ⟨3952642,4208142⟩,
  ⟨3952569,4208073⟩,
  ⟨3952496,4208005⟩,
  ⟨3952423,4207936⟩,
  ⟨3952350,4207867⟩,
  ⟨3952278,4207798⟩,
  ⟨3952205,4207729⟩,
  ⟨3952132,4207661⟩,
  ⟨3952059,4207592⟩,
  ⟨3951986,4207523⟩,
  ⟨3951913,4207454⟩,
  ⟨3951840,4207385⟩,
  ⟨3951767,4207317⟩,
  ⟨3951695,4207248⟩,
  ⟨3951622,4207179⟩,
  ⟨3951549,4207111⟩,
  ⟨3951476,4207042⟩,
  ⟨3951403,4206973⟩,
  ⟨3951331,4206905⟩,
  ⟨3951258,4206836⟩,
  ⟨3951185,4206767⟩,
  ⟨3951112,4206699⟩,
  ⟨3951040,4206630⟩,
  ⟨3950967,4206561⟩,
  ⟨3950894,4206493⟩,
  ⟨3950822,4206424⟩
]

theorem screenB552400Block06560_06592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06560 screenB552400Boundary06592 screenB552400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6560 screenB552400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06592_06624 : List CellEndpoint := [
  ⟨3950749,4206355⟩,
  ⟨3950676,4206287⟩,
  ⟨3950603,4206218⟩,
  ⟨3950531,4206150⟩,
  ⟨3950458,4206081⟩,
  ⟨3950385,4206013⟩,
  ⟨3950313,4205944⟩,
  ⟨3950240,4205875⟩,
  ⟨3950168,4205807⟩,
  ⟨3950095,4205738⟩,
  ⟨3950022,4205670⟩,
  ⟨3949950,4205601⟩,
  ⟨3949877,4205533⟩,
  ⟨3949805,4205464⟩,
  ⟨3949732,4205396⟩,
  ⟨3949659,4205327⟩,
  ⟨3949587,4205259⟩,
  ⟨3949514,4205191⟩,
  ⟨3949442,4205122⟩,
  ⟨3949369,4205054⟩,
  ⟨3949297,4204985⟩,
  ⟨3949224,4204917⟩,
  ⟨3949152,4204848⟩,
  ⟨3949079,4204780⟩,
  ⟨3949007,4204712⟩,
  ⟨3948934,4204643⟩,
  ⟨3948862,4204575⟩,
  ⟨3948789,4204507⟩,
  ⟨3948717,4204438⟩,
  ⟨3948645,4204370⟩,
  ⟨3948572,4204302⟩,
  ⟨3948500,4204233⟩
]

theorem screenB552400Block06592_06624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06592 screenB552400Boundary06624 screenB552400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6592 screenB552400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06624_06656 : List CellEndpoint := [
  ⟨3948427,4204165⟩,
  ⟨3948355,4204097⟩,
  ⟨3948283,4204028⟩,
  ⟨3948210,4203960⟩,
  ⟨3948138,4203892⟩,
  ⟨3948065,4203824⟩,
  ⟨3947993,4203755⟩,
  ⟨3947921,4203687⟩,
  ⟨3947849,4203619⟩,
  ⟨3947776,4203551⟩,
  ⟨3947704,4203482⟩,
  ⟨3947632,4203414⟩,
  ⟨3947559,4203346⟩,
  ⟨3947487,4203278⟩,
  ⟨3947415,4203210⟩,
  ⟨3947343,4203142⟩,
  ⟨3947270,4203073⟩,
  ⟨3947198,4203005⟩,
  ⟨3947126,4202937⟩,
  ⟨3947054,4202869⟩,
  ⟨3946981,4202801⟩,
  ⟨3946909,4202733⟩,
  ⟨3946837,4202665⟩,
  ⟨3946765,4202597⟩,
  ⟨3946693,4202528⟩,
  ⟨3946621,4202460⟩,
  ⟨3946548,4202392⟩,
  ⟨3946476,4202324⟩,
  ⟨3946404,4202256⟩,
  ⟨3946332,4202188⟩,
  ⟨3946260,4202120⟩,
  ⟨3946188,4202052⟩
]

theorem screenB552400Block06624_06656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06624 screenB552400Boundary06656 screenB552400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6624 screenB552400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06656_06688 : List CellEndpoint := [
  ⟨3946116,4201984⟩,
  ⟨3946044,4201916⟩,
  ⟨3945972,4201848⟩,
  ⟨3945900,4201780⟩,
  ⟨3945828,4201712⟩,
  ⟨3945756,4201644⟩,
  ⟨3945683,4201576⟩,
  ⟨3945611,4201508⟩,
  ⟨3945539,4201440⟩,
  ⟨3945467,4201372⟩,
  ⟨3945395,4201305⟩,
  ⟨3945323,4201237⟩,
  ⟨3945252,4201169⟩,
  ⟨3945180,4201101⟩,
  ⟨3945108,4201033⟩,
  ⟨3945036,4200965⟩,
  ⟨3944964,4200897⟩,
  ⟨3944892,4200829⟩,
  ⟨3944820,4200762⟩,
  ⟨3944748,4200694⟩,
  ⟨3944676,4200626⟩,
  ⟨3944604,4200558⟩,
  ⟨3944532,4200490⟩,
  ⟨3944460,4200422⟩,
  ⟨3944389,4200355⟩,
  ⟨3944317,4200287⟩,
  ⟨3944245,4200219⟩,
  ⟨3944173,4200151⟩,
  ⟨3944101,4200084⟩,
  ⟨3944029,4200016⟩,
  ⟨3943958,4199948⟩,
  ⟨3943886,4199880⟩
]

theorem screenB552400Block06656_06688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06656 screenB552400Boundary06688 screenB552400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6656 screenB552400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06688_06720 : List CellEndpoint := [
  ⟨3943814,4199813⟩,
  ⟨3943742,4199745⟩,
  ⟨3943671,4199677⟩,
  ⟨3943599,4199610⟩,
  ⟨3943527,4199542⟩,
  ⟨3943455,4199474⟩,
  ⟨3943384,4199407⟩,
  ⟨3943312,4199339⟩,
  ⟨3943240,4199271⟩,
  ⟨3943169,4199204⟩,
  ⟨3943097,4199136⟩,
  ⟨3943025,4199068⟩,
  ⟨3942953,4199001⟩,
  ⟨3942882,4198933⟩,
  ⟨3942810,4198866⟩,
  ⟨3942739,4198798⟩,
  ⟨3942667,4198730⟩,
  ⟨3942595,4198663⟩,
  ⟨3942524,4198595⟩,
  ⟨3942452,4198528⟩,
  ⟨3942380,4198460⟩,
  ⟨3942309,4198393⟩,
  ⟨3942237,4198325⟩,
  ⟨3942166,4198258⟩,
  ⟨3942094,4198190⟩,
  ⟨3942023,4198123⟩,
  ⟨3941951,4198055⟩,
  ⟨3941879,4197988⟩,
  ⟨3941808,4197920⟩,
  ⟨3941736,4197853⟩,
  ⟨3941665,4197785⟩,
  ⟨3941593,4197718⟩
]

theorem screenB552400Block06688_06720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06688 screenB552400Boundary06720 screenB552400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6688 screenB552400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06720_06752 : List CellEndpoint := [
  ⟨3941522,4197651⟩,
  ⟨3941450,4197583⟩,
  ⟨3941379,4197516⟩,
  ⟨3941308,4197448⟩,
  ⟨3941236,4197381⟩,
  ⟨3941165,4197314⟩,
  ⟨3941093,4197246⟩,
  ⟨3941022,4197179⟩,
  ⟨3940950,4197111⟩,
  ⟨3940879,4197044⟩,
  ⟨3940808,4196977⟩,
  ⟨3940736,4196909⟩,
  ⟨3940665,4196842⟩,
  ⟨3940593,4196775⟩,
  ⟨3940522,4196708⟩,
  ⟨3940451,4196640⟩,
  ⟨3940379,4196573⟩,
  ⟨3940308,4196506⟩,
  ⟨3940237,4196438⟩,
  ⟨3940165,4196371⟩,
  ⟨3940094,4196304⟩,
  ⟨3940023,4196237⟩,
  ⟨3939952,4196170⟩,
  ⟨3939880,4196102⟩,
  ⟨3939809,4196035⟩,
  ⟨3939738,4195968⟩,
  ⟨3939667,4195901⟩,
  ⟨3939595,4195834⟩,
  ⟨3939524,4195766⟩,
  ⟨3939453,4195699⟩,
  ⟨3939382,4195632⟩,
  ⟨3939311,4195565⟩
]

theorem screenB552400Block06720_06752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06720 screenB552400Boundary06752 screenB552400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6720 screenB552400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06752_06784 : List CellEndpoint := [
  ⟨3939239,4195498⟩,
  ⟨3939168,4195431⟩,
  ⟨3939097,4195363⟩,
  ⟨3939026,4195296⟩,
  ⟨3938955,4195229⟩,
  ⟨3938884,4195162⟩,
  ⟨3938812,4195095⟩,
  ⟨3938741,4195028⟩,
  ⟨3938670,4194961⟩,
  ⟨3938599,4194894⟩,
  ⟨3938528,4194827⟩,
  ⟨3938457,4194760⟩,
  ⟨3938386,4194693⟩,
  ⟨3938315,4194626⟩,
  ⟨3938244,4194559⟩,
  ⟨3938173,4194492⟩,
  ⟨3938102,4194425⟩,
  ⟨3938031,4194358⟩,
  ⟨3937960,4194291⟩,
  ⟨3937889,4194224⟩,
  ⟨3937818,4194157⟩,
  ⟨3937747,4194090⟩,
  ⟨3937676,4194023⟩,
  ⟨3937605,4193956⟩,
  ⟨3937534,4193889⟩,
  ⟨3937463,4193822⟩,
  ⟨3937392,4193755⟩,
  ⟨3937321,4193688⟩,
  ⟨3937250,4193622⟩,
  ⟨3937179,4193555⟩,
  ⟨3937108,4193488⟩,
  ⟨3937037,4193421⟩
]

theorem screenB552400Block06752_06784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06752 screenB552400Boundary06784 screenB552400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6752 screenB552400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06784_06816 : List CellEndpoint := [
  ⟨3936966,4193354⟩,
  ⟨3936895,4193287⟩,
  ⟨3936825,4193220⟩,
  ⟨3936754,4193154⟩,
  ⟨3936683,4193087⟩,
  ⟨3936612,4193020⟩,
  ⟨3936541,4192953⟩,
  ⟨3936470,4192886⟩,
  ⟨3936400,4192820⟩,
  ⟨3936329,4192753⟩,
  ⟨3936258,4192686⟩,
  ⟨3936187,4192619⟩,
  ⟨3936116,4192553⟩,
  ⟨3936046,4192486⟩,
  ⟨3935975,4192419⟩,
  ⟨3935904,4192352⟩,
  ⟨3935833,4192286⟩,
  ⟨3935763,4192219⟩,
  ⟨3935692,4192152⟩,
  ⟨3935621,4192086⟩,
  ⟨3935550,4192019⟩,
  ⟨3935480,4191952⟩,
  ⟨3935409,4191886⟩,
  ⟨3935338,4191819⟩,
  ⟨3935268,4191752⟩,
  ⟨3935197,4191686⟩,
  ⟨3935126,4191619⟩,
  ⟨3935056,4191552⟩,
  ⟨3934985,4191486⟩,
  ⟨3934915,4191419⟩,
  ⟨3934844,4191353⟩,
  ⟨3934773,4191286⟩
]

theorem screenB552400Block06784_06816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06784 screenB552400Boundary06816 screenB552400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6784 screenB552400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06816_06848 : List CellEndpoint := [
  ⟨3934703,4191220⟩,
  ⟨3934632,4191153⟩,
  ⟨3934562,4191086⟩,
  ⟨3934491,4191020⟩,
  ⟨3934420,4190953⟩,
  ⟨3934350,4190887⟩,
  ⟨3934279,4190820⟩,
  ⟨3934209,4190754⟩,
  ⟨3934138,4190687⟩,
  ⟨3934068,4190621⟩,
  ⟨3933997,4190554⟩,
  ⟨3933927,4190488⟩,
  ⟨3933856,4190421⟩,
  ⟨3933786,4190355⟩,
  ⟨3933715,4190288⟩,
  ⟨3933645,4190222⟩,
  ⟨3933574,4190156⟩,
  ⟨3933504,4190089⟩,
  ⟨3933433,4190023⟩,
  ⟨3933363,4189956⟩,
  ⟨3933293,4189890⟩,
  ⟨3933222,4189824⟩,
  ⟨3933152,4189757⟩,
  ⟨3933081,4189691⟩,
  ⟨3933011,4189625⟩,
  ⟨3932941,4189558⟩,
  ⟨3932870,4189492⟩,
  ⟨3932800,4189425⟩,
  ⟨3932729,4189359⟩,
  ⟨3932659,4189293⟩,
  ⟨3932589,4189227⟩,
  ⟨3932518,4189160⟩
]

theorem screenB552400Block06816_06848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06816 screenB552400Boundary06848 screenB552400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6816 screenB552400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06848_06880 : List CellEndpoint := [
  ⟨3932448,4189094⟩,
  ⟨3932378,4189028⟩,
  ⟨3932308,4188961⟩,
  ⟨3932237,4188895⟩,
  ⟨3932167,4188829⟩,
  ⟨3932097,4188763⟩,
  ⟨3932026,4188696⟩,
  ⟨3931956,4188630⟩,
  ⟨3931886,4188564⟩,
  ⟨3931816,4188498⟩,
  ⟨3931746,4188432⟩,
  ⟨3931675,4188365⟩,
  ⟨3931605,4188299⟩,
  ⟨3931535,4188233⟩,
  ⟨3931465,4188167⟩,
  ⟨3931395,4188101⟩,
  ⟨3931324,4188035⟩,
  ⟨3931254,4187968⟩,
  ⟨3931184,4187902⟩,
  ⟨3931114,4187836⟩,
  ⟨3931044,4187770⟩,
  ⟨3930974,4187704⟩,
  ⟨3930904,4187638⟩,
  ⟨3930833,4187572⟩,
  ⟨3930763,4187506⟩,
  ⟨3930693,4187440⟩,
  ⟨3930623,4187374⟩,
  ⟨3930553,4187307⟩,
  ⟨3930483,4187241⟩,
  ⟨3930413,4187175⟩,
  ⟨3930343,4187109⟩,
  ⟨3930273,4187043⟩
]

theorem screenB552400Block06848_06880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06848 screenB552400Boundary06880 screenB552400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6848 screenB552400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06880_06912 : List CellEndpoint := [
  ⟨3930203,4186977⟩,
  ⟨3930133,4186911⟩,
  ⟨3930063,4186845⟩,
  ⟨3929993,4186779⟩,
  ⟨3929923,4186713⟩,
  ⟨3929853,4186647⟩,
  ⟨3929783,4186581⟩,
  ⟨3929713,4186516⟩,
  ⟨3929643,4186450⟩,
  ⟨3929573,4186384⟩,
  ⟨3929503,4186318⟩,
  ⟨3929433,4186252⟩,
  ⟨3929363,4186186⟩,
  ⟨3929293,4186120⟩,
  ⟨3929224,4186054⟩,
  ⟨3929154,4185988⟩,
  ⟨3929084,4185922⟩,
  ⟨3929014,4185857⟩,
  ⟨3928944,4185791⟩,
  ⟨3928874,4185725⟩,
  ⟨3928804,4185659⟩,
  ⟨3928735,4185593⟩,
  ⟨3928665,4185527⟩,
  ⟨3928595,4185462⟩,
  ⟨3928525,4185396⟩,
  ⟨3928455,4185330⟩,
  ⟨3928386,4185264⟩,
  ⟨3928316,4185198⟩,
  ⟨3928246,4185133⟩,
  ⟨3928176,4185067⟩,
  ⟨3928106,4185001⟩,
  ⟨3928037,4184935⟩
]

theorem screenB552400Block06880_06912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06880 screenB552400Boundary06912 screenB552400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6880 screenB552400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06912_06944 : List CellEndpoint := [
  ⟨3927967,4184870⟩,
  ⟨3927897,4184804⟩,
  ⟨3927828,4184738⟩,
  ⟨3927758,4184672⟩,
  ⟨3927688,4184607⟩,
  ⟨3927618,4184541⟩,
  ⟨3927549,4184475⟩,
  ⟨3927479,4184410⟩,
  ⟨3927409,4184344⟩,
  ⟨3927340,4184278⟩,
  ⟨3927270,4184213⟩,
  ⟨3927200,4184147⟩,
  ⟨3927131,4184081⟩,
  ⟨3927061,4184016⟩,
  ⟨3926992,4183950⟩,
  ⟨3926922,4183885⟩,
  ⟨3926852,4183819⟩,
  ⟨3926783,4183753⟩,
  ⟨3926713,4183688⟩,
  ⟨3926644,4183622⟩,
  ⟨3926574,4183557⟩,
  ⟨3926505,4183491⟩,
  ⟨3926435,4183426⟩,
  ⟨3926365,4183360⟩,
  ⟨3926296,4183295⟩,
  ⟨3926226,4183229⟩,
  ⟨3926157,4183164⟩,
  ⟨3926087,4183098⟩,
  ⟨3926018,4183033⟩,
  ⟨3925948,4182967⟩,
  ⟨3925879,4182902⟩,
  ⟨3925809,4182836⟩
]

theorem screenB552400Block06912_06944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06912 screenB552400Boundary06944 screenB552400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6912 screenB552400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06944_06976 : List CellEndpoint := [
  ⟨3925740,4182771⟩,
  ⟨3925670,4182705⟩,
  ⟨3925601,4182640⟩,
  ⟨3925532,4182574⟩,
  ⟨3925462,4182509⟩,
  ⟨3925393,4182443⟩,
  ⟨3925323,4182378⟩,
  ⟨3925254,4182313⟩,
  ⟨3925185,4182247⟩,
  ⟨3925115,4182182⟩,
  ⟨3925046,4182116⟩,
  ⟨3924976,4182051⟩,
  ⟨3924907,4181986⟩,
  ⟨3924838,4181920⟩,
  ⟨3924768,4181855⟩,
  ⟨3924699,4181790⟩,
  ⟨3924630,4181724⟩,
  ⟨3924560,4181659⟩,
  ⟨3924491,4181594⟩,
  ⟨3924422,4181528⟩,
  ⟨3924353,4181463⟩,
  ⟨3924283,4181398⟩,
  ⟨3924214,4181333⟩,
  ⟨3924145,4181267⟩,
  ⟨3924075,4181202⟩,
  ⟨3924006,4181137⟩,
  ⟨3923937,4181072⟩,
  ⟨3923868,4181006⟩,
  ⟨3923799,4180941⟩,
  ⟨3923729,4180876⟩,
  ⟨3923660,4180811⟩,
  ⟨3923591,4180746⟩
]

theorem screenB552400Block06944_06976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06944 screenB552400Boundary06976 screenB552400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6944 screenB552400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06976_07008 : List CellEndpoint := [
  ⟨3923522,4180680⟩,
  ⟨3923453,4180615⟩,
  ⟨3923383,4180550⟩,
  ⟨3923314,4180485⟩,
  ⟨3923245,4180420⟩,
  ⟨3923176,4180355⟩,
  ⟨3923107,4180289⟩,
  ⟨3923038,4180224⟩,
  ⟨3922969,4180159⟩,
  ⟨3922900,4180094⟩,
  ⟨3922830,4180029⟩,
  ⟨3922761,4179964⟩,
  ⟨3922692,4179899⟩,
  ⟨3922623,4179834⟩,
  ⟨3922554,4179769⟩,
  ⟨3922485,4179704⟩,
  ⟨3922416,4179638⟩,
  ⟨3922347,4179573⟩,
  ⟨3922278,4179508⟩,
  ⟨3922209,4179443⟩,
  ⟨3922140,4179378⟩,
  ⟨3922071,4179313⟩,
  ⟨3922002,4179248⟩,
  ⟨3921933,4179183⟩,
  ⟨3921864,4179118⟩,
  ⟨3921795,4179053⟩,
  ⟨3921726,4178988⟩,
  ⟨3921657,4178923⟩,
  ⟨3921588,4178858⟩,
  ⟨3921519,4178793⟩,
  ⟨3921450,4178729⟩,
  ⟨3921382,4178664⟩
]

theorem screenB552400Block06976_07008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06976 screenB552400Boundary07008 screenB552400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 6976 screenB552400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07008_07040 : List CellEndpoint := [
  ⟨3921313,4178599⟩,
  ⟨3921244,4178534⟩,
  ⟨3921175,4178469⟩,
  ⟨3921106,4178404⟩,
  ⟨3921037,4178339⟩,
  ⟨3920968,4178274⟩,
  ⟨3920899,4178209⟩,
  ⟨3920831,4178144⟩,
  ⟨3920762,4178080⟩,
  ⟨3920693,4178015⟩,
  ⟨3920624,4177950⟩,
  ⟨3920555,4177885⟩,
  ⟨3920487,4177820⟩,
  ⟨3920418,4177755⟩,
  ⟨3920349,4177691⟩,
  ⟨3920280,4177626⟩,
  ⟨3920211,4177561⟩,
  ⟨3920143,4177496⟩,
  ⟨3920074,4177432⟩,
  ⟨3920005,4177367⟩,
  ⟨3919936,4177302⟩,
  ⟨3919868,4177237⟩,
  ⟨3919799,4177173⟩,
  ⟨3919730,4177108⟩,
  ⟨3919662,4177043⟩,
  ⟨3919593,4176978⟩,
  ⟨3919524,4176914⟩,
  ⟨3919456,4176849⟩,
  ⟨3919387,4176784⟩,
  ⟨3919318,4176720⟩,
  ⟨3919250,4176655⟩,
  ⟨3919181,4176590⟩
]

theorem screenB552400Block07008_07040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07008 screenB552400Boundary07040 screenB552400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7008 screenB552400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07040_07072 : List CellEndpoint := [
  ⟨3919112,4176526⟩,
  ⟨3919044,4176461⟩,
  ⟨3918975,4176396⟩,
  ⟨3918906,4176332⟩,
  ⟨3918838,4176267⟩,
  ⟨3918769,4176202⟩,
  ⟨3918701,4176138⟩,
  ⟨3918632,4176073⟩,
  ⟨3918564,4176009⟩,
  ⟨3918495,4175944⟩,
  ⟨3918426,4175879⟩,
  ⟨3918358,4175815⟩,
  ⟨3918289,4175750⟩,
  ⟨3918221,4175686⟩,
  ⟨3918152,4175621⟩,
  ⟨3918084,4175557⟩,
  ⟨3918015,4175492⟩,
  ⟨3917947,4175428⟩,
  ⟨3917878,4175363⟩,
  ⟨3917810,4175299⟩,
  ⟨3917741,4175234⟩,
  ⟨3917673,4175170⟩,
  ⟨3917605,4175105⟩,
  ⟨3917536,4175041⟩,
  ⟨3917468,4174976⟩,
  ⟨3917399,4174912⟩,
  ⟨3917331,4174847⟩,
  ⟨3917262,4174783⟩,
  ⟨3917194,4174719⟩,
  ⟨3917126,4174654⟩,
  ⟨3917057,4174590⟩,
  ⟨3916989,4174525⟩
]

theorem screenB552400Block07040_07072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07040 screenB552400Boundary07072 screenB552400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7040 screenB552400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07072_07104 : List CellEndpoint := [
  ⟨3916921,4174461⟩,
  ⟨3916852,4174397⟩,
  ⟨3916784,4174332⟩,
  ⟨3916716,4174268⟩,
  ⟨3916647,4174203⟩,
  ⟨3916579,4174139⟩,
  ⟨3916511,4174075⟩,
  ⟨3916442,4174010⟩,
  ⟨3916374,4173946⟩,
  ⟨3916306,4173882⟩,
  ⟨3916237,4173817⟩,
  ⟨3916169,4173753⟩,
  ⟨3916101,4173689⟩,
  ⟨3916033,4173625⟩,
  ⟨3915964,4173560⟩,
  ⟨3915896,4173496⟩,
  ⟨3915828,4173432⟩,
  ⟨3915760,4173368⟩,
  ⟨3915692,4173303⟩,
  ⟨3915623,4173239⟩,
  ⟨3915555,4173175⟩,
  ⟨3915487,4173111⟩,
  ⟨3915419,4173046⟩,
  ⟨3915351,4172982⟩,
  ⟨3915282,4172918⟩,
  ⟨3915214,4172854⟩,
  ⟨3915146,4172790⟩,
  ⟨3915078,4172725⟩,
  ⟨3915010,4172661⟩,
  ⟨3914942,4172597⟩,
  ⟨3914874,4172533⟩,
  ⟨3914806,4172469⟩
]

theorem screenB552400Block07072_07104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07072 screenB552400Boundary07104 screenB552400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7072 screenB552400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07104_07136 : List CellEndpoint := [
  ⟨3914737,4172405⟩,
  ⟨3914669,4172341⟩,
  ⟨3914601,4172276⟩,
  ⟨3914533,4172212⟩,
  ⟨3914465,4172148⟩,
  ⟨3914397,4172084⟩,
  ⟨3914329,4172020⟩,
  ⟨3914261,4171956⟩,
  ⟨3914193,4171892⟩,
  ⟨3914125,4171828⟩,
  ⟨3914057,4171764⟩,
  ⟨3913989,4171700⟩,
  ⟨3913921,4171636⟩,
  ⟨3913853,4171572⟩,
  ⟨3913785,4171508⟩,
  ⟨3913717,4171444⟩,
  ⟨3913649,4171380⟩,
  ⟨3913581,4171316⟩,
  ⟨3913513,4171252⟩,
  ⟨3913445,4171188⟩,
  ⟨3913377,4171124⟩,
  ⟨3913310,4171060⟩,
  ⟨3913242,4170996⟩,
  ⟨3913174,4170932⟩,
  ⟨3913106,4170868⟩,
  ⟨3913038,4170804⟩,
  ⟨3912970,4170740⟩,
  ⟨3912902,4170676⟩,
  ⟨3912834,4170612⟩,
  ⟨3912767,4170548⟩,
  ⟨3912699,4170485⟩,
  ⟨3912631,4170421⟩
]

theorem screenB552400Block07104_07136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07104 screenB552400Boundary07136 screenB552400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7104 screenB552400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07136_07168 : List CellEndpoint := [
  ⟨3912563,4170357⟩,
  ⟨3912495,4170293⟩,
  ⟨3912427,4170229⟩,
  ⟨3912360,4170165⟩,
  ⟨3912292,4170101⟩,
  ⟨3912224,4170038⟩,
  ⟨3912156,4169974⟩,
  ⟨3912089,4169910⟩,
  ⟨3912021,4169846⟩,
  ⟨3911953,4169782⟩,
  ⟨3911885,4169719⟩,
  ⟨3911818,4169655⟩,
  ⟨3911750,4169591⟩,
  ⟨3911682,4169527⟩,
  ⟨3911614,4169463⟩,
  ⟨3911547,4169400⟩,
  ⟨3911479,4169336⟩,
  ⟨3911411,4169272⟩,
  ⟨3911344,4169208⟩,
  ⟨3911276,4169145⟩,
  ⟨3911208,4169081⟩,
  ⟨3911141,4169017⟩,
  ⟨3911073,4168954⟩,
  ⟨3911005,4168890⟩,
  ⟨3910938,4168826⟩,
  ⟨3910870,4168763⟩,
  ⟨3910803,4168699⟩,
  ⟨3910735,4168635⟩,
  ⟨3910667,4168572⟩,
  ⟨3910600,4168508⟩,
  ⟨3910532,4168444⟩,
  ⟨3910465,4168381⟩
]

theorem screenB552400Block07136_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07136 screenB552400Boundary07168 screenB552400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7136 screenB552400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows06144_06208 : List CellEndpoint := screenB552400Rows06144_06176++screenB552400Rows06176_06208
theorem screenB552400Block06144_06208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary06208 screenB552400Rows06144_06208 :=
  screenB552400Block06144_06176.append screenB552400Block06176_06208

def screenB552400Rows06208_06272 : List CellEndpoint := screenB552400Rows06208_06240++screenB552400Rows06240_06272
theorem screenB552400Block06208_06272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06208 screenB552400Boundary06272 screenB552400Rows06208_06272 :=
  screenB552400Block06208_06240.append screenB552400Block06240_06272

def screenB552400Rows06144_06272 : List CellEndpoint := screenB552400Rows06144_06208++screenB552400Rows06208_06272
theorem screenB552400Block06144_06272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary06272 screenB552400Rows06144_06272 :=
  screenB552400Block06144_06208.append screenB552400Block06208_06272

def screenB552400Rows06272_06336 : List CellEndpoint := screenB552400Rows06272_06304++screenB552400Rows06304_06336
theorem screenB552400Block06272_06336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06272 screenB552400Boundary06336 screenB552400Rows06272_06336 :=
  screenB552400Block06272_06304.append screenB552400Block06304_06336

def screenB552400Rows06336_06400 : List CellEndpoint := screenB552400Rows06336_06368++screenB552400Rows06368_06400
theorem screenB552400Block06336_06400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06336 screenB552400Boundary06400 screenB552400Rows06336_06400 :=
  screenB552400Block06336_06368.append screenB552400Block06368_06400

def screenB552400Rows06272_06400 : List CellEndpoint := screenB552400Rows06272_06336++screenB552400Rows06336_06400
theorem screenB552400Block06272_06400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06272 screenB552400Boundary06400 screenB552400Rows06272_06400 :=
  screenB552400Block06272_06336.append screenB552400Block06336_06400

def screenB552400Rows06144_06400 : List CellEndpoint := screenB552400Rows06144_06272++screenB552400Rows06272_06400
theorem screenB552400Block06144_06400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary06400 screenB552400Rows06144_06400 :=
  screenB552400Block06144_06272.append screenB552400Block06272_06400

def screenB552400Rows06400_06464 : List CellEndpoint := screenB552400Rows06400_06432++screenB552400Rows06432_06464
theorem screenB552400Block06400_06464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06400 screenB552400Boundary06464 screenB552400Rows06400_06464 :=
  screenB552400Block06400_06432.append screenB552400Block06432_06464

def screenB552400Rows06464_06528 : List CellEndpoint := screenB552400Rows06464_06496++screenB552400Rows06496_06528
theorem screenB552400Block06464_06528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06464 screenB552400Boundary06528 screenB552400Rows06464_06528 :=
  screenB552400Block06464_06496.append screenB552400Block06496_06528

def screenB552400Rows06400_06528 : List CellEndpoint := screenB552400Rows06400_06464++screenB552400Rows06464_06528
theorem screenB552400Block06400_06528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06400 screenB552400Boundary06528 screenB552400Rows06400_06528 :=
  screenB552400Block06400_06464.append screenB552400Block06464_06528

def screenB552400Rows06528_06592 : List CellEndpoint := screenB552400Rows06528_06560++screenB552400Rows06560_06592
theorem screenB552400Block06528_06592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06528 screenB552400Boundary06592 screenB552400Rows06528_06592 :=
  screenB552400Block06528_06560.append screenB552400Block06560_06592

def screenB552400Rows06592_06656 : List CellEndpoint := screenB552400Rows06592_06624++screenB552400Rows06624_06656
theorem screenB552400Block06592_06656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06592 screenB552400Boundary06656 screenB552400Rows06592_06656 :=
  screenB552400Block06592_06624.append screenB552400Block06624_06656

def screenB552400Rows06528_06656 : List CellEndpoint := screenB552400Rows06528_06592++screenB552400Rows06592_06656
theorem screenB552400Block06528_06656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06528 screenB552400Boundary06656 screenB552400Rows06528_06656 :=
  screenB552400Block06528_06592.append screenB552400Block06592_06656

def screenB552400Rows06400_06656 : List CellEndpoint := screenB552400Rows06400_06528++screenB552400Rows06528_06656
theorem screenB552400Block06400_06656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06400 screenB552400Boundary06656 screenB552400Rows06400_06656 :=
  screenB552400Block06400_06528.append screenB552400Block06528_06656

def screenB552400Rows06144_06656 : List CellEndpoint := screenB552400Rows06144_06400++screenB552400Rows06400_06656
theorem screenB552400Block06144_06656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary06656 screenB552400Rows06144_06656 :=
  screenB552400Block06144_06400.append screenB552400Block06400_06656

def screenB552400Rows06656_06720 : List CellEndpoint := screenB552400Rows06656_06688++screenB552400Rows06688_06720
theorem screenB552400Block06656_06720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06656 screenB552400Boundary06720 screenB552400Rows06656_06720 :=
  screenB552400Block06656_06688.append screenB552400Block06688_06720

def screenB552400Rows06720_06784 : List CellEndpoint := screenB552400Rows06720_06752++screenB552400Rows06752_06784
theorem screenB552400Block06720_06784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06720 screenB552400Boundary06784 screenB552400Rows06720_06784 :=
  screenB552400Block06720_06752.append screenB552400Block06752_06784

def screenB552400Rows06656_06784 : List CellEndpoint := screenB552400Rows06656_06720++screenB552400Rows06720_06784
theorem screenB552400Block06656_06784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06656 screenB552400Boundary06784 screenB552400Rows06656_06784 :=
  screenB552400Block06656_06720.append screenB552400Block06720_06784

def screenB552400Rows06784_06848 : List CellEndpoint := screenB552400Rows06784_06816++screenB552400Rows06816_06848
theorem screenB552400Block06784_06848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06784 screenB552400Boundary06848 screenB552400Rows06784_06848 :=
  screenB552400Block06784_06816.append screenB552400Block06816_06848

def screenB552400Rows06848_06912 : List CellEndpoint := screenB552400Rows06848_06880++screenB552400Rows06880_06912
theorem screenB552400Block06848_06912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06848 screenB552400Boundary06912 screenB552400Rows06848_06912 :=
  screenB552400Block06848_06880.append screenB552400Block06880_06912

def screenB552400Rows06784_06912 : List CellEndpoint := screenB552400Rows06784_06848++screenB552400Rows06848_06912
theorem screenB552400Block06784_06912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06784 screenB552400Boundary06912 screenB552400Rows06784_06912 :=
  screenB552400Block06784_06848.append screenB552400Block06848_06912

def screenB552400Rows06656_06912 : List CellEndpoint := screenB552400Rows06656_06784++screenB552400Rows06784_06912
theorem screenB552400Block06656_06912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06656 screenB552400Boundary06912 screenB552400Rows06656_06912 :=
  screenB552400Block06656_06784.append screenB552400Block06784_06912

def screenB552400Rows06912_06976 : List CellEndpoint := screenB552400Rows06912_06944++screenB552400Rows06944_06976
theorem screenB552400Block06912_06976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06912 screenB552400Boundary06976 screenB552400Rows06912_06976 :=
  screenB552400Block06912_06944.append screenB552400Block06944_06976

def screenB552400Rows06976_07040 : List CellEndpoint := screenB552400Rows06976_07008++screenB552400Rows07008_07040
theorem screenB552400Block06976_07040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06976 screenB552400Boundary07040 screenB552400Rows06976_07040 :=
  screenB552400Block06976_07008.append screenB552400Block07008_07040

def screenB552400Rows06912_07040 : List CellEndpoint := screenB552400Rows06912_06976++screenB552400Rows06976_07040
theorem screenB552400Block06912_07040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06912 screenB552400Boundary07040 screenB552400Rows06912_07040 :=
  screenB552400Block06912_06976.append screenB552400Block06976_07040

def screenB552400Rows07040_07104 : List CellEndpoint := screenB552400Rows07040_07072++screenB552400Rows07072_07104
theorem screenB552400Block07040_07104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07040 screenB552400Boundary07104 screenB552400Rows07040_07104 :=
  screenB552400Block07040_07072.append screenB552400Block07072_07104

def screenB552400Rows07104_07168 : List CellEndpoint := screenB552400Rows07104_07136++screenB552400Rows07136_07168
theorem screenB552400Block07104_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07104 screenB552400Boundary07168 screenB552400Rows07104_07168 :=
  screenB552400Block07104_07136.append screenB552400Block07136_07168

def screenB552400Rows07040_07168 : List CellEndpoint := screenB552400Rows07040_07104++screenB552400Rows07104_07168
theorem screenB552400Block07040_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07040 screenB552400Boundary07168 screenB552400Rows07040_07168 :=
  screenB552400Block07040_07104.append screenB552400Block07104_07168

def screenB552400Rows06912_07168 : List CellEndpoint := screenB552400Rows06912_07040++screenB552400Rows07040_07168
theorem screenB552400Block06912_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06912 screenB552400Boundary07168 screenB552400Rows06912_07168 :=
  screenB552400Block06912_07040.append screenB552400Block07040_07168

def screenB552400Rows06656_07168 : List CellEndpoint := screenB552400Rows06656_06912++screenB552400Rows06912_07168
theorem screenB552400Block06656_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06656 screenB552400Boundary07168 screenB552400Rows06656_07168 :=
  screenB552400Block06656_06912.append screenB552400Block06912_07168

def screenB552400Rows06144_07168 : List CellEndpoint := screenB552400Rows06144_06656++screenB552400Rows06656_07168
theorem screenB552400Block06144_07168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary07168 screenB552400Rows06144_07168 :=
  screenB552400Block06144_06656.append screenB552400Block06656_07168

end V8.RealModel.ScreenGrid
