import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows11264_11296 : List CellEndpoint := [
  ⟨3508377,3792873⟩,
  ⟨3508329,3792829⟩,
  ⟨3508281,3792785⟩,
  ⟨3508232,3792741⟩,
  ⟨3508184,3792697⟩,
  ⟨3508136,3792653⟩,
  ⟨3508088,3792609⟩,
  ⟨3508040,3792565⟩,
  ⟨3507991,3792521⟩,
  ⟨3507943,3792477⟩,
  ⟨3507895,3792433⟩,
  ⟨3507847,3792389⟩,
  ⟨3507799,3792345⟩,
  ⟨3507751,3792301⟩,
  ⟨3507702,3792257⟩,
  ⟨3507654,3792213⟩,
  ⟨3507606,3792169⟩,
  ⟨3507558,3792125⟩,
  ⟨3507510,3792081⟩,
  ⟨3507462,3792037⟩,
  ⟨3507414,3791993⟩,
  ⟨3507365,3791949⟩,
  ⟨3507317,3791905⟩,
  ⟨3507269,3791861⟩,
  ⟨3507221,3791817⟩,
  ⟨3507173,3791773⟩,
  ⟨3507125,3791729⟩,
  ⟨3507077,3791685⟩,
  ⟨3507029,3791641⟩,
  ⟨3506980,3791597⟩,
  ⟨3506932,3791553⟩,
  ⟨3506884,3791509⟩
]

theorem screenA294200Block11264_11296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary11296 screenA294200Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11264 screenA294200Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11296_11328 : List CellEndpoint := [
  ⟨3506836,3791465⟩,
  ⟨3506788,3791421⟩,
  ⟨3506740,3791377⟩,
  ⟨3506692,3791333⟩,
  ⟨3506644,3791289⟩,
  ⟨3506596,3791245⟩,
  ⟨3506548,3791201⟩,
  ⟨3506500,3791157⟩,
  ⟨3506452,3791113⟩,
  ⟨3506404,3791069⟩,
  ⟨3506355,3791025⟩,
  ⟨3506307,3790981⟩,
  ⟨3506259,3790937⟩,
  ⟨3506211,3790893⟩,
  ⟨3506163,3790850⟩,
  ⟨3506115,3790806⟩,
  ⟨3506067,3790762⟩,
  ⟨3506019,3790718⟩,
  ⟨3505971,3790674⟩,
  ⟨3505923,3790630⟩,
  ⟨3505875,3790586⟩,
  ⟨3505827,3790542⟩,
  ⟨3505779,3790498⟩,
  ⟨3505731,3790454⟩,
  ⟨3505683,3790411⟩,
  ⟨3505635,3790367⟩,
  ⟨3505587,3790323⟩,
  ⟨3505539,3790279⟩,
  ⟨3505491,3790235⟩,
  ⟨3505443,3790191⟩,
  ⟨3505395,3790147⟩,
  ⟨3505347,3790103⟩
]

theorem screenA294200Block11296_11328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11296 screenA294200Boundary11328 screenA294200Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11296 screenA294200Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11328_11360 : List CellEndpoint := [
  ⟨3505299,3790060⟩,
  ⟨3505251,3790016⟩,
  ⟨3505203,3789972⟩,
  ⟨3505155,3789928⟩,
  ⟨3505107,3789884⟩,
  ⟨3505059,3789840⟩,
  ⟨3505011,3789797⟩,
  ⟨3504963,3789753⟩,
  ⟨3504915,3789709⟩,
  ⟨3504867,3789665⟩,
  ⟨3504819,3789621⟩,
  ⟨3504771,3789577⟩,
  ⟨3504723,3789534⟩,
  ⟨3504675,3789490⟩,
  ⟨3504627,3789446⟩,
  ⟨3504579,3789402⟩,
  ⟨3504531,3789358⟩,
  ⟨3504484,3789315⟩,
  ⟨3504436,3789271⟩,
  ⟨3504388,3789227⟩,
  ⟨3504340,3789183⟩,
  ⟨3504292,3789139⟩,
  ⟨3504244,3789096⟩,
  ⟨3504196,3789052⟩,
  ⟨3504148,3789008⟩,
  ⟨3504100,3788964⟩,
  ⟨3504052,3788921⟩,
  ⟨3504004,3788877⟩,
  ⟨3503956,3788833⟩,
  ⟨3503908,3788789⟩,
  ⟨3503861,3788746⟩,
  ⟨3503813,3788702⟩
]

theorem screenA294200Block11328_11360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11328 screenA294200Boundary11360 screenA294200Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11328 screenA294200Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11360_11392 : List CellEndpoint := [
  ⟨3503765,3788658⟩,
  ⟨3503717,3788614⟩,
  ⟨3503669,3788571⟩,
  ⟨3503621,3788527⟩,
  ⟨3503573,3788483⟩,
  ⟨3503525,3788439⟩,
  ⟨3503478,3788396⟩,
  ⟨3503430,3788352⟩,
  ⟨3503382,3788308⟩,
  ⟨3503334,3788264⟩,
  ⟨3503286,3788221⟩,
  ⟨3503238,3788177⟩,
  ⟨3503190,3788133⟩,
  ⟨3503143,3788090⟩,
  ⟨3503095,3788046⟩,
  ⟨3503047,3788002⟩,
  ⟨3502999,3787959⟩,
  ⟨3502951,3787915⟩,
  ⟨3502903,3787871⟩,
  ⟨3502856,3787827⟩,
  ⟨3502808,3787784⟩,
  ⟨3502760,3787740⟩,
  ⟨3502712,3787696⟩,
  ⟨3502664,3787653⟩,
  ⟨3502616,3787609⟩,
  ⟨3502569,3787565⟩,
  ⟨3502521,3787522⟩,
  ⟨3502473,3787478⟩,
  ⟨3502425,3787434⟩,
  ⟨3502377,3787391⟩,
  ⟨3502330,3787347⟩,
  ⟨3502282,3787304⟩
]

theorem screenA294200Block11360_11392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11360 screenA294200Boundary11392 screenA294200Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11360 screenA294200Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11392_11424 : List CellEndpoint := [
  ⟨3502234,3787260⟩,
  ⟨3502186,3787216⟩,
  ⟨3502139,3787173⟩,
  ⟨3502091,3787129⟩,
  ⟨3502043,3787085⟩,
  ⟨3501995,3787042⟩,
  ⟨3501947,3786998⟩,
  ⟨3501900,3786955⟩,
  ⟨3501852,3786911⟩,
  ⟨3501804,3786867⟩,
  ⟨3501756,3786824⟩,
  ⟨3501709,3786780⟩,
  ⟨3501661,3786736⟩,
  ⟨3501613,3786693⟩,
  ⟨3501566,3786649⟩,
  ⟨3501518,3786606⟩,
  ⟨3501470,3786562⟩,
  ⟨3501422,3786519⟩,
  ⟨3501375,3786475⟩,
  ⟨3501327,3786431⟩,
  ⟨3501279,3786388⟩,
  ⟨3501232,3786344⟩,
  ⟨3501184,3786301⟩,
  ⟨3501136,3786257⟩,
  ⟨3501088,3786214⟩,
  ⟨3501041,3786170⟩,
  ⟨3500993,3786126⟩,
  ⟨3500945,3786083⟩,
  ⟨3500898,3786039⟩,
  ⟨3500850,3785996⟩,
  ⟨3500802,3785952⟩,
  ⟨3500755,3785909⟩
]

theorem screenA294200Block11392_11424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11392 screenA294200Boundary11424 screenA294200Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11392 screenA294200Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11424_11456 : List CellEndpoint := [
  ⟨3500707,3785865⟩,
  ⟨3500659,3785822⟩,
  ⟨3500612,3785778⟩,
  ⟨3500564,3785735⟩,
  ⟨3500516,3785691⟩,
  ⟨3500469,3785648⟩,
  ⟨3500421,3785604⟩,
  ⟨3500373,3785561⟩,
  ⟨3500326,3785517⟩,
  ⟨3500278,3785474⟩,
  ⟨3500230,3785430⟩,
  ⟨3500183,3785387⟩,
  ⟨3500135,3785343⟩,
  ⟨3500088,3785300⟩,
  ⟨3500040,3785256⟩,
  ⟨3499992,3785213⟩,
  ⟨3499945,3785169⟩,
  ⟨3499897,3785126⟩,
  ⟨3499849,3785082⟩,
  ⟨3499802,3785039⟩,
  ⟨3499754,3784995⟩,
  ⟨3499707,3784952⟩,
  ⟨3499659,3784908⟩,
  ⟨3499611,3784865⟩,
  ⟨3499564,3784821⟩,
  ⟨3499516,3784778⟩,
  ⟨3499469,3784735⟩,
  ⟨3499421,3784691⟩,
  ⟨3499374,3784648⟩,
  ⟨3499326,3784604⟩,
  ⟨3499278,3784561⟩,
  ⟨3499231,3784517⟩
]

theorem screenA294200Block11424_11456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11424 screenA294200Boundary11456 screenA294200Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11424 screenA294200Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11456_11488 : List CellEndpoint := [
  ⟨3499183,3784474⟩,
  ⟨3499136,3784431⟩,
  ⟨3499088,3784387⟩,
  ⟨3499041,3784344⟩,
  ⟨3498993,3784300⟩,
  ⟨3498946,3784257⟩,
  ⟨3498898,3784214⟩,
  ⟨3498850,3784170⟩,
  ⟨3498803,3784127⟩,
  ⟨3498755,3784083⟩,
  ⟨3498708,3784040⟩,
  ⟨3498660,3783997⟩,
  ⟨3498613,3783953⟩,
  ⟨3498565,3783910⟩,
  ⟨3498518,3783866⟩,
  ⟨3498470,3783823⟩,
  ⟨3498423,3783780⟩,
  ⟨3498375,3783736⟩,
  ⟨3498328,3783693⟩,
  ⟨3498280,3783650⟩,
  ⟨3498233,3783606⟩,
  ⟨3498185,3783563⟩,
  ⟨3498138,3783520⟩,
  ⟨3498090,3783476⟩,
  ⟨3498043,3783433⟩,
  ⟨3497995,3783390⟩,
  ⟨3497948,3783346⟩,
  ⟨3497900,3783303⟩,
  ⟨3497853,3783260⟩,
  ⟨3497805,3783216⟩,
  ⟨3497758,3783173⟩,
  ⟨3497710,3783130⟩
]

theorem screenA294200Block11456_11488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11456 screenA294200Boundary11488 screenA294200Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11456 screenA294200Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11488_11520 : List CellEndpoint := [
  ⟨3497663,3783086⟩,
  ⟨3497615,3783043⟩,
  ⟨3497568,3783000⟩,
  ⟨3497520,3782956⟩,
  ⟨3497473,3782913⟩,
  ⟨3497426,3782870⟩,
  ⟨3497378,3782826⟩,
  ⟨3497331,3782783⟩,
  ⟨3497283,3782740⟩,
  ⟨3497236,3782697⟩,
  ⟨3497188,3782653⟩,
  ⟨3497141,3782610⟩,
  ⟨3497093,3782567⟩,
  ⟨3497046,3782523⟩,
  ⟨3496999,3782480⟩,
  ⟨3496951,3782437⟩,
  ⟨3496904,3782394⟩,
  ⟨3496856,3782350⟩,
  ⟨3496809,3782307⟩,
  ⟨3496762,3782264⟩,
  ⟨3496714,3782221⟩,
  ⟨3496667,3782177⟩,
  ⟨3496619,3782134⟩,
  ⟨3496572,3782091⟩,
  ⟨3496525,3782048⟩,
  ⟨3496477,3782004⟩,
  ⟨3496430,3781961⟩,
  ⟨3496382,3781918⟩,
  ⟨3496335,3781875⟩,
  ⟨3496288,3781831⟩,
  ⟨3496240,3781788⟩,
  ⟨3496193,3781745⟩
]

theorem screenA294200Block11488_11520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11488 screenA294200Boundary11520 screenA294200Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11488 screenA294200Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11520_11552 : List CellEndpoint := [
  ⟨3496146,3781702⟩,
  ⟨3496098,3781659⟩,
  ⟨3496051,3781615⟩,
  ⟨3496004,3781572⟩,
  ⟨3495956,3781529⟩,
  ⟨3495909,3781486⟩,
  ⟨3495862,3781443⟩,
  ⟨3495814,3781399⟩,
  ⟨3495767,3781356⟩,
  ⟨3495720,3781313⟩,
  ⟨3495672,3781270⟩,
  ⟨3495625,3781227⟩,
  ⟨3495578,3781184⟩,
  ⟨3495530,3781140⟩,
  ⟨3495483,3781097⟩,
  ⟨3495436,3781054⟩,
  ⟨3495388,3781011⟩,
  ⟨3495341,3780968⟩,
  ⟨3495294,3780925⟩,
  ⟨3495246,3780881⟩,
  ⟨3495199,3780838⟩,
  ⟨3495152,3780795⟩,
  ⟨3495105,3780752⟩,
  ⟨3495057,3780709⟩,
  ⟨3495010,3780666⟩,
  ⟨3494963,3780623⟩,
  ⟨3494915,3780580⟩,
  ⟨3494868,3780536⟩,
  ⟨3494821,3780493⟩,
  ⟨3494774,3780450⟩,
  ⟨3494726,3780407⟩,
  ⟨3494679,3780364⟩
]

theorem screenA294200Block11520_11552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11520 screenA294200Boundary11552 screenA294200Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11520 screenA294200Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11552_11584 : List CellEndpoint := [
  ⟨3494632,3780321⟩,
  ⟨3494585,3780278⟩,
  ⟨3494537,3780235⟩,
  ⟨3494490,3780192⟩,
  ⟨3494443,3780148⟩,
  ⟨3494396,3780105⟩,
  ⟨3494348,3780062⟩,
  ⟨3494301,3780019⟩,
  ⟨3494254,3779976⟩,
  ⟨3494207,3779933⟩,
  ⟨3494159,3779890⟩,
  ⟨3494112,3779847⟩,
  ⟨3494065,3779804⟩,
  ⟨3494018,3779761⟩,
  ⟨3493971,3779718⟩,
  ⟨3493923,3779675⟩,
  ⟨3493876,3779632⟩,
  ⟨3493829,3779589⟩,
  ⟨3493782,3779546⟩,
  ⟨3493735,3779502⟩,
  ⟨3493688,3779459⟩,
  ⟨3493640,3779416⟩,
  ⟨3493593,3779373⟩,
  ⟨3493546,3779330⟩,
  ⟨3493499,3779287⟩,
  ⟨3493452,3779244⟩,
  ⟨3493404,3779201⟩,
  ⟨3493357,3779158⟩,
  ⟨3493310,3779115⟩,
  ⟨3493263,3779072⟩,
  ⟨3493216,3779029⟩,
  ⟨3493169,3778986⟩
]

theorem screenA294200Block11552_11584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11552 screenA294200Boundary11584 screenA294200Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11552 screenA294200Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11584_11616 : List CellEndpoint := [
  ⟨3493122,3778943⟩,
  ⟨3493074,3778900⟩,
  ⟨3493027,3778857⟩,
  ⟨3492980,3778814⟩,
  ⟨3492933,3778771⟩,
  ⟨3492886,3778728⟩,
  ⟨3492839,3778685⟩,
  ⟨3492792,3778642⟩,
  ⟨3492744,3778599⟩,
  ⟨3492697,3778556⟩,
  ⟨3492650,3778513⟩,
  ⟨3492603,3778470⟩,
  ⟨3492556,3778427⟩,
  ⟨3492509,3778385⟩,
  ⟨3492462,3778342⟩,
  ⟨3492415,3778299⟩,
  ⟨3492368,3778256⟩,
  ⟨3492320,3778213⟩,
  ⟨3492273,3778170⟩,
  ⟨3492226,3778127⟩,
  ⟨3492179,3778084⟩,
  ⟨3492132,3778041⟩,
  ⟨3492085,3777998⟩,
  ⟨3492038,3777955⟩,
  ⟨3491991,3777912⟩,
  ⟨3491944,3777869⟩,
  ⟨3491897,3777826⟩,
  ⟨3491850,3777783⟩,
  ⟨3491803,3777741⟩,
  ⟨3491756,3777698⟩,
  ⟨3491708,3777655⟩,
  ⟨3491661,3777612⟩
]

theorem screenA294200Block11584_11616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11584 screenA294200Boundary11616 screenA294200Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11584 screenA294200Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11616_11648 : List CellEndpoint := [
  ⟨3491614,3777569⟩,
  ⟨3491567,3777526⟩,
  ⟨3491520,3777483⟩,
  ⟨3491473,3777440⟩,
  ⟨3491426,3777397⟩,
  ⟨3491379,3777355⟩,
  ⟨3491332,3777312⟩,
  ⟨3491285,3777269⟩,
  ⟨3491238,3777226⟩,
  ⟨3491191,3777183⟩,
  ⟨3491144,3777140⟩,
  ⟨3491097,3777097⟩,
  ⟨3491050,3777054⟩,
  ⟨3491003,3777012⟩,
  ⟨3490956,3776969⟩,
  ⟨3490909,3776926⟩,
  ⟨3490862,3776883⟩,
  ⟨3490815,3776840⟩,
  ⟨3490768,3776797⟩,
  ⟨3490721,3776755⟩,
  ⟨3490674,3776712⟩,
  ⟨3490627,3776669⟩,
  ⟨3490580,3776626⟩,
  ⟨3490533,3776583⟩,
  ⟨3490486,3776540⟩,
  ⟨3490439,3776498⟩,
  ⟨3490392,3776455⟩,
  ⟨3490345,3776412⟩,
  ⟨3490298,3776369⟩,
  ⟨3490251,3776326⟩,
  ⟨3490204,3776284⟩,
  ⟨3490157,3776241⟩
]

theorem screenA294200Block11616_11648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11616 screenA294200Boundary11648 screenA294200Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11616 screenA294200Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11648_11680 : List CellEndpoint := [
  ⟨3490110,3776198⟩,
  ⟨3490063,3776155⟩,
  ⟨3490017,3776112⟩,
  ⟨3489970,3776070⟩,
  ⟨3489923,3776027⟩,
  ⟨3489876,3775984⟩,
  ⟨3489829,3775941⟩,
  ⟨3489782,3775899⟩,
  ⟨3489735,3775856⟩,
  ⟨3489688,3775813⟩,
  ⟨3489641,3775770⟩,
  ⟨3489594,3775728⟩,
  ⟨3489547,3775685⟩,
  ⟨3489500,3775642⟩,
  ⟨3489453,3775599⟩,
  ⟨3489407,3775557⟩,
  ⟨3489360,3775514⟩,
  ⟨3489313,3775471⟩,
  ⟨3489266,3775428⟩,
  ⟨3489219,3775386⟩,
  ⟨3489172,3775343⟩,
  ⟨3489125,3775300⟩,
  ⟨3489078,3775257⟩,
  ⟨3489031,3775215⟩,
  ⟨3488985,3775172⟩,
  ⟨3488938,3775129⟩,
  ⟨3488891,3775087⟩,
  ⟨3488844,3775044⟩,
  ⟨3488797,3775001⟩,
  ⟨3488750,3774958⟩,
  ⟨3488703,3774916⟩,
  ⟨3488657,3774873⟩
]

theorem screenA294200Block11648_11680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11648 screenA294200Boundary11680 screenA294200Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11648 screenA294200Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11680_11712 : List CellEndpoint := [
  ⟨3488610,3774830⟩,
  ⟨3488563,3774788⟩,
  ⟨3488516,3774745⟩,
  ⟨3488469,3774702⟩,
  ⟨3488422,3774660⟩,
  ⟨3488376,3774617⟩,
  ⟨3488329,3774574⟩,
  ⟨3488282,3774532⟩,
  ⟨3488235,3774489⟩,
  ⟨3488188,3774446⟩,
  ⟨3488141,3774404⟩,
  ⟨3488095,3774361⟩,
  ⟨3488048,3774318⟩,
  ⟨3488001,3774276⟩,
  ⟨3487954,3774233⟩,
  ⟨3487907,3774190⟩,
  ⟨3487861,3774148⟩,
  ⟨3487814,3774105⟩,
  ⟨3487767,3774063⟩,
  ⟨3487720,3774020⟩,
  ⟨3487674,3773977⟩,
  ⟨3487627,3773935⟩,
  ⟨3487580,3773892⟩,
  ⟨3487533,3773849⟩,
  ⟨3487486,3773807⟩,
  ⟨3487440,3773764⟩,
  ⟨3487393,3773722⟩,
  ⟨3487346,3773679⟩,
  ⟨3487299,3773636⟩,
  ⟨3487253,3773594⟩,
  ⟨3487206,3773551⟩,
  ⟨3487159,3773509⟩
]

theorem screenA294200Block11680_11712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11680 screenA294200Boundary11712 screenA294200Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11680 screenA294200Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11712_11744 : List CellEndpoint := [
  ⟨3487112,3773466⟩,
  ⟨3487066,3773423⟩,
  ⟨3487019,3773381⟩,
  ⟨3486972,3773338⟩,
  ⟨3486925,3773296⟩,
  ⟨3486879,3773253⟩,
  ⟨3486832,3773211⟩,
  ⟨3486785,3773168⟩,
  ⟨3486738,3773126⟩,
  ⟨3486692,3773083⟩,
  ⟨3486645,3773040⟩,
  ⟨3486598,3772998⟩,
  ⟨3486552,3772955⟩,
  ⟨3486505,3772913⟩,
  ⟨3486458,3772870⟩,
  ⟨3486412,3772828⟩,
  ⟨3486365,3772785⟩,
  ⟨3486318,3772743⟩,
  ⟨3486271,3772700⟩,
  ⟨3486225,3772658⟩,
  ⟨3486178,3772615⟩,
  ⟨3486131,3772573⟩,
  ⟨3486085,3772530⟩,
  ⟨3486038,3772488⟩,
  ⟨3485991,3772445⟩,
  ⟨3485945,3772402⟩,
  ⟨3485898,3772360⟩,
  ⟨3485851,3772317⟩,
  ⟨3485805,3772275⟩,
  ⟨3485758,3772232⟩,
  ⟨3485711,3772190⟩,
  ⟨3485665,3772148⟩
]

theorem screenA294200Block11712_11744 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11712 screenA294200Boundary11744 screenA294200Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11712 screenA294200Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11744_11776 : List CellEndpoint := [
  ⟨3485618,3772105⟩,
  ⟨3485572,3772063⟩,
  ⟨3485525,3772020⟩,
  ⟨3485478,3771978⟩,
  ⟨3485432,3771935⟩,
  ⟨3485385,3771893⟩,
  ⟨3485338,3771850⟩,
  ⟨3485292,3771808⟩,
  ⟨3485245,3771765⟩,
  ⟨3485199,3771723⟩,
  ⟨3485152,3771680⟩,
  ⟨3485105,3771638⟩,
  ⟨3485059,3771595⟩,
  ⟨3485012,3771553⟩,
  ⟨3484965,3771511⟩,
  ⟨3484919,3771468⟩,
  ⟨3484872,3771426⟩,
  ⟨3484826,3771383⟩,
  ⟨3484779,3771341⟩,
  ⟨3484733,3771298⟩,
  ⟨3484686,3771256⟩,
  ⟨3484639,3771214⟩,
  ⟨3484593,3771171⟩,
  ⟨3484546,3771129⟩,
  ⟨3484500,3771086⟩,
  ⟨3484453,3771044⟩,
  ⟨3484406,3771002⟩,
  ⟨3484360,3770959⟩,
  ⟨3484313,3770917⟩,
  ⟨3484267,3770874⟩,
  ⟨3484220,3770832⟩,
  ⟨3484174,3770790⟩
]

theorem screenA294200Block11744_11776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11744 screenA294200Boundary11776 screenA294200Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11744 screenA294200Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11264_11328 : List CellEndpoint := screenA294200Rows11264_11296++screenA294200Rows11296_11328
theorem screenA294200Block11264_11328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary11328 screenA294200Rows11264_11328 :=
  screenA294200Block11264_11296.append screenA294200Block11296_11328

def screenA294200Rows11328_11392 : List CellEndpoint := screenA294200Rows11328_11360++screenA294200Rows11360_11392
theorem screenA294200Block11328_11392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11328 screenA294200Boundary11392 screenA294200Rows11328_11392 :=
  screenA294200Block11328_11360.append screenA294200Block11360_11392

def screenA294200Rows11264_11392 : List CellEndpoint := screenA294200Rows11264_11328++screenA294200Rows11328_11392
theorem screenA294200Block11264_11392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary11392 screenA294200Rows11264_11392 :=
  screenA294200Block11264_11328.append screenA294200Block11328_11392

def screenA294200Rows11392_11456 : List CellEndpoint := screenA294200Rows11392_11424++screenA294200Rows11424_11456
theorem screenA294200Block11392_11456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11392 screenA294200Boundary11456 screenA294200Rows11392_11456 :=
  screenA294200Block11392_11424.append screenA294200Block11424_11456

def screenA294200Rows11456_11520 : List CellEndpoint := screenA294200Rows11456_11488++screenA294200Rows11488_11520
theorem screenA294200Block11456_11520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11456 screenA294200Boundary11520 screenA294200Rows11456_11520 :=
  screenA294200Block11456_11488.append screenA294200Block11488_11520

def screenA294200Rows11392_11520 : List CellEndpoint := screenA294200Rows11392_11456++screenA294200Rows11456_11520
theorem screenA294200Block11392_11520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11392 screenA294200Boundary11520 screenA294200Rows11392_11520 :=
  screenA294200Block11392_11456.append screenA294200Block11456_11520

def screenA294200Rows11264_11520 : List CellEndpoint := screenA294200Rows11264_11392++screenA294200Rows11392_11520
theorem screenA294200Block11264_11520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary11520 screenA294200Rows11264_11520 :=
  screenA294200Block11264_11392.append screenA294200Block11392_11520

def screenA294200Rows11520_11584 : List CellEndpoint := screenA294200Rows11520_11552++screenA294200Rows11552_11584
theorem screenA294200Block11520_11584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11520 screenA294200Boundary11584 screenA294200Rows11520_11584 :=
  screenA294200Block11520_11552.append screenA294200Block11552_11584

def screenA294200Rows11584_11648 : List CellEndpoint := screenA294200Rows11584_11616++screenA294200Rows11616_11648
theorem screenA294200Block11584_11648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11584 screenA294200Boundary11648 screenA294200Rows11584_11648 :=
  screenA294200Block11584_11616.append screenA294200Block11616_11648

def screenA294200Rows11520_11648 : List CellEndpoint := screenA294200Rows11520_11584++screenA294200Rows11584_11648
theorem screenA294200Block11520_11648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11520 screenA294200Boundary11648 screenA294200Rows11520_11648 :=
  screenA294200Block11520_11584.append screenA294200Block11584_11648

def screenA294200Rows11648_11712 : List CellEndpoint := screenA294200Rows11648_11680++screenA294200Rows11680_11712
theorem screenA294200Block11648_11712 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11648 screenA294200Boundary11712 screenA294200Rows11648_11712 :=
  screenA294200Block11648_11680.append screenA294200Block11680_11712

def screenA294200Rows11712_11776 : List CellEndpoint := screenA294200Rows11712_11744++screenA294200Rows11744_11776
theorem screenA294200Block11712_11776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11712 screenA294200Boundary11776 screenA294200Rows11712_11776 :=
  screenA294200Block11712_11744.append screenA294200Block11744_11776

def screenA294200Rows11648_11776 : List CellEndpoint := screenA294200Rows11648_11712++screenA294200Rows11712_11776
theorem screenA294200Block11648_11776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11648 screenA294200Boundary11776 screenA294200Rows11648_11776 :=
  screenA294200Block11648_11712.append screenA294200Block11712_11776

def screenA294200Rows11520_11776 : List CellEndpoint := screenA294200Rows11520_11648++screenA294200Rows11648_11776
theorem screenA294200Block11520_11776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11520 screenA294200Boundary11776 screenA294200Rows11520_11776 :=
  screenA294200Block11520_11648.append screenA294200Block11648_11776

def screenA294200Rows11264_11776 : List CellEndpoint := screenA294200Rows11264_11520++screenA294200Rows11520_11776
theorem screenA294200Block11264_11776 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary11776 screenA294200Rows11264_11776 :=
  screenA294200Block11264_11520.append screenA294200Block11520_11776

end V8.RealModel.ScreenGrid
