import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows10240_10272 : List CellEndpoint := [
  ⟨3491328,3776539⟩,
  ⟨3491275,3776491⟩,
  ⟨3491222,3776442⟩,
  ⟨3491169,3776393⟩,
  ⟨3491116,3776345⟩,
  ⟨3491063,3776296⟩,
  ⟨3491010,3776247⟩,
  ⟨3490957,3776199⟩,
  ⟨3490904,3776150⟩,
  ⟨3490851,3776102⟩,
  ⟨3490798,3776053⟩,
  ⟨3490745,3776004⟩,
  ⟨3490692,3775956⟩,
  ⟨3490639,3775907⟩,
  ⟨3490586,3775858⟩,
  ⟨3490533,3775810⟩,
  ⟨3490480,3775761⟩,
  ⟨3490427,3775713⟩,
  ⟨3490374,3775664⟩,
  ⟨3490321,3775615⟩,
  ⟨3490268,3775567⟩,
  ⟨3490215,3775518⟩,
  ⟨3490162,3775470⟩,
  ⟨3490109,3775421⟩,
  ⟨3490056,3775373⟩,
  ⟨3490003,3775324⟩,
  ⟨3489950,3775275⟩,
  ⟨3489897,3775227⟩,
  ⟨3489844,3775178⟩,
  ⟨3489791,3775130⟩,
  ⟨3489738,3775081⟩,
  ⟨3489685,3775033⟩
]

theorem screenA230300Block10240_10272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary10272 screenA230300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10240 screenA230300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10272_10304 : List CellEndpoint := [
  ⟨3489632,3774984⟩,
  ⟨3489579,3774936⟩,
  ⟨3489526,3774887⟩,
  ⟨3489474,3774839⟩,
  ⟨3489421,3774790⟩,
  ⟨3489368,3774741⟩,
  ⟨3489315,3774693⟩,
  ⟨3489262,3774644⟩,
  ⟨3489209,3774596⟩,
  ⟨3489156,3774547⟩,
  ⟨3489103,3774499⟩,
  ⟨3489050,3774450⟩,
  ⟨3488998,3774402⟩,
  ⟨3488945,3774354⟩,
  ⟨3488892,3774305⟩,
  ⟨3488839,3774257⟩,
  ⟨3488786,3774208⟩,
  ⟨3488733,3774160⟩,
  ⟨3488680,3774111⟩,
  ⟨3488628,3774063⟩,
  ⟨3488575,3774014⟩,
  ⟨3488522,3773966⟩,
  ⟨3488469,3773917⟩,
  ⟨3488416,3773869⟩,
  ⟨3488363,3773820⟩,
  ⟨3488311,3773772⟩,
  ⟨3488258,3773724⟩,
  ⟨3488205,3773675⟩,
  ⟨3488152,3773627⟩,
  ⟨3488099,3773578⟩,
  ⟨3488046,3773530⟩,
  ⟨3487994,3773482⟩
]

theorem screenA230300Block10272_10304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10272 screenA230300Boundary10304 screenA230300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10272 screenA230300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10304_10336 : List CellEndpoint := [
  ⟨3487941,3773433⟩,
  ⟨3487888,3773385⟩,
  ⟨3487835,3773336⟩,
  ⟨3487782,3773288⟩,
  ⟨3487730,3773240⟩,
  ⟨3487677,3773191⟩,
  ⟨3487624,3773143⟩,
  ⟨3487571,3773094⟩,
  ⟨3487519,3773046⟩,
  ⟨3487466,3772998⟩,
  ⟨3487413,3772949⟩,
  ⟨3487360,3772901⟩,
  ⟨3487308,3772853⟩,
  ⟨3487255,3772804⟩,
  ⟨3487202,3772756⟩,
  ⟨3487149,3772708⟩,
  ⟨3487097,3772659⟩,
  ⟨3487044,3772611⟩,
  ⟨3486991,3772563⟩,
  ⟨3486938,3772514⟩,
  ⟨3486886,3772466⟩,
  ⟨3486833,3772418⟩,
  ⟨3486780,3772369⟩,
  ⟨3486728,3772321⟩,
  ⟨3486675,3772273⟩,
  ⟨3486622,3772224⟩,
  ⟨3486569,3772176⟩,
  ⟨3486517,3772128⟩,
  ⟨3486464,3772079⟩,
  ⟨3486411,3772031⟩,
  ⟨3486359,3771983⟩,
  ⟨3486306,3771935⟩
]

theorem screenA230300Block10304_10336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10304 screenA230300Boundary10336 screenA230300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10304 screenA230300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10336_10368 : List CellEndpoint := [
  ⟨3486253,3771886⟩,
  ⟨3486201,3771838⟩,
  ⟨3486148,3771790⟩,
  ⟨3486095,3771742⟩,
  ⟨3486043,3771693⟩,
  ⟨3485990,3771645⟩,
  ⟨3485938,3771597⟩,
  ⟨3485885,3771549⟩,
  ⟨3485832,3771500⟩,
  ⟨3485780,3771452⟩,
  ⟨3485727,3771404⟩,
  ⟨3485674,3771356⟩,
  ⟨3485622,3771307⟩,
  ⟨3485569,3771259⟩,
  ⟨3485517,3771211⟩,
  ⟨3485464,3771163⟩,
  ⟨3485411,3771115⟩,
  ⟨3485359,3771066⟩,
  ⟨3485306,3771018⟩,
  ⟨3485254,3770970⟩,
  ⟨3485201,3770922⟩,
  ⟨3485148,3770874⟩,
  ⟨3485096,3770825⟩,
  ⟨3485043,3770777⟩,
  ⟨3484991,3770729⟩,
  ⟨3484938,3770681⟩,
  ⟨3484885,3770633⟩,
  ⟨3484833,3770585⟩,
  ⟨3484780,3770536⟩,
  ⟨3484728,3770488⟩,
  ⟨3484675,3770440⟩,
  ⟨3484623,3770392⟩
]

theorem screenA230300Block10336_10368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10336 screenA230300Boundary10368 screenA230300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10336 screenA230300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10368_10400 : List CellEndpoint := [
  ⟨3484570,3770344⟩,
  ⟨3484518,3770296⟩,
  ⟨3484465,3770248⟩,
  ⟨3484413,3770199⟩,
  ⟨3484360,3770151⟩,
  ⟨3484308,3770103⟩,
  ⟨3484255,3770055⟩,
  ⟨3484203,3770007⟩,
  ⟨3484150,3769959⟩,
  ⟨3484098,3769911⟩,
  ⟨3484045,3769863⟩,
  ⟨3483993,3769815⟩,
  ⟨3483940,3769766⟩,
  ⟨3483888,3769718⟩,
  ⟨3483835,3769670⟩,
  ⟨3483783,3769622⟩,
  ⟨3483730,3769574⟩,
  ⟨3483678,3769526⟩,
  ⟨3483625,3769478⟩,
  ⟨3483573,3769430⟩,
  ⟨3483520,3769382⟩,
  ⟨3483468,3769334⟩,
  ⟨3483416,3769286⟩,
  ⟨3483363,3769238⟩,
  ⟨3483311,3769190⟩,
  ⟨3483258,3769142⟩,
  ⟨3483206,3769094⟩,
  ⟨3483153,3769046⟩,
  ⟨3483101,3768997⟩,
  ⟨3483049,3768949⟩,
  ⟨3482996,3768901⟩,
  ⟨3482944,3768853⟩
]

theorem screenA230300Block10368_10400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10368 screenA230300Boundary10400 screenA230300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10368 screenA230300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10400_10432 : List CellEndpoint := [
  ⟨3482891,3768805⟩,
  ⟨3482839,3768757⟩,
  ⟨3482787,3768709⟩,
  ⟨3482734,3768661⟩,
  ⟨3482682,3768613⟩,
  ⟨3482629,3768565⟩,
  ⟨3482577,3768517⟩,
  ⟨3482525,3768469⟩,
  ⟨3482472,3768421⟩,
  ⟨3482420,3768374⟩,
  ⟨3482368,3768326⟩,
  ⟨3482315,3768278⟩,
  ⟨3482263,3768230⟩,
  ⟨3482210,3768182⟩,
  ⟨3482158,3768134⟩,
  ⟨3482106,3768086⟩,
  ⟨3482053,3768038⟩,
  ⟨3482001,3767990⟩,
  ⟨3481949,3767942⟩,
  ⟨3481896,3767894⟩,
  ⟨3481844,3767846⟩,
  ⟨3481792,3767798⟩,
  ⟨3481740,3767750⟩,
  ⟨3481687,3767702⟩,
  ⟨3481635,3767654⟩,
  ⟨3481583,3767606⟩,
  ⟨3481530,3767559⟩,
  ⟨3481478,3767511⟩,
  ⟨3481426,3767463⟩,
  ⟨3481373,3767415⟩,
  ⟨3481321,3767367⟩,
  ⟨3481269,3767319⟩
]

theorem screenA230300Block10400_10432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10400 screenA230300Boundary10432 screenA230300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10400 screenA230300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10432_10464 : List CellEndpoint := [
  ⟨3481217,3767271⟩,
  ⟨3481164,3767223⟩,
  ⟨3481112,3767175⟩,
  ⟨3481060,3767128⟩,
  ⟨3481007,3767080⟩,
  ⟨3480955,3767032⟩,
  ⟨3480903,3766984⟩,
  ⟨3480851,3766936⟩,
  ⟨3480798,3766888⟩,
  ⟨3480746,3766840⟩,
  ⟨3480694,3766793⟩,
  ⟨3480642,3766745⟩,
  ⟨3480589,3766697⟩,
  ⟨3480537,3766649⟩,
  ⟨3480485,3766601⟩,
  ⟨3480433,3766554⟩,
  ⟨3480381,3766506⟩,
  ⟨3480328,3766458⟩,
  ⟨3480276,3766410⟩,
  ⟨3480224,3766362⟩,
  ⟨3480172,3766314⟩,
  ⟨3480120,3766267⟩,
  ⟨3480067,3766219⟩,
  ⟨3480015,3766171⟩,
  ⟨3479963,3766123⟩,
  ⟨3479911,3766076⟩,
  ⟨3479859,3766028⟩,
  ⟨3479806,3765980⟩,
  ⟨3479754,3765932⟩,
  ⟨3479702,3765884⟩,
  ⟨3479650,3765837⟩,
  ⟨3479598,3765789⟩
]

theorem screenA230300Block10432_10464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10432 screenA230300Boundary10464 screenA230300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10432 screenA230300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10464_10496 : List CellEndpoint := [
  ⟨3479546,3765741⟩,
  ⟨3479494,3765693⟩,
  ⟨3479441,3765646⟩,
  ⟨3479389,3765598⟩,
  ⟨3479337,3765550⟩,
  ⟨3479285,3765502⟩,
  ⟨3479233,3765455⟩,
  ⟨3479181,3765407⟩,
  ⟨3479129,3765359⟩,
  ⟨3479076,3765312⟩,
  ⟨3479024,3765264⟩,
  ⟨3478972,3765216⟩,
  ⟨3478920,3765168⟩,
  ⟨3478868,3765121⟩,
  ⟨3478816,3765073⟩,
  ⟨3478764,3765025⟩,
  ⟨3478712,3764978⟩,
  ⟨3478660,3764930⟩,
  ⟨3478608,3764882⟩,
  ⟨3478556,3764835⟩,
  ⟨3478503,3764787⟩,
  ⟨3478451,3764739⟩,
  ⟨3478399,3764692⟩,
  ⟨3478347,3764644⟩,
  ⟨3478295,3764596⟩,
  ⟨3478243,3764549⟩,
  ⟨3478191,3764501⟩,
  ⟨3478139,3764453⟩,
  ⟨3478087,3764406⟩,
  ⟨3478035,3764358⟩,
  ⟨3477983,3764311⟩,
  ⟨3477931,3764263⟩
]

theorem screenA230300Block10464_10496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10464 screenA230300Boundary10496 screenA230300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10464 screenA230300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10496_10528 : List CellEndpoint := [
  ⟨3477879,3764215⟩,
  ⟨3477827,3764168⟩,
  ⟨3477775,3764120⟩,
  ⟨3477723,3764072⟩,
  ⟨3477671,3764025⟩,
  ⟨3477619,3763977⟩,
  ⟨3477567,3763930⟩,
  ⟨3477515,3763882⟩,
  ⟨3477463,3763834⟩,
  ⟨3477411,3763787⟩,
  ⟨3477359,3763739⟩,
  ⟨3477307,3763692⟩,
  ⟨3477255,3763644⟩,
  ⟨3477203,3763597⟩,
  ⟨3477151,3763549⟩,
  ⟨3477099,3763501⟩,
  ⟨3477047,3763454⟩,
  ⟨3476995,3763406⟩,
  ⟨3476943,3763359⟩,
  ⟨3476891,3763311⟩,
  ⟨3476839,3763264⟩,
  ⟨3476787,3763216⟩,
  ⟨3476735,3763169⟩,
  ⟨3476684,3763121⟩,
  ⟨3476632,3763073⟩,
  ⟨3476580,3763026⟩,
  ⟨3476528,3762978⟩,
  ⟨3476476,3762931⟩,
  ⟨3476424,3762883⟩,
  ⟨3476372,3762836⟩,
  ⟨3476320,3762788⟩,
  ⟨3476268,3762741⟩
]

theorem screenA230300Block10496_10528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10496 screenA230300Boundary10528 screenA230300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10496 screenA230300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10528_10560 : List CellEndpoint := [
  ⟨3476216,3762693⟩,
  ⟨3476164,3762646⟩,
  ⟨3476113,3762598⟩,
  ⟨3476061,3762551⟩,
  ⟨3476009,3762503⟩,
  ⟨3475957,3762456⟩,
  ⟨3475905,3762409⟩,
  ⟨3475853,3762361⟩,
  ⟨3475801,3762314⟩,
  ⟨3475749,3762266⟩,
  ⟨3475698,3762219⟩,
  ⟨3475646,3762171⟩,
  ⟨3475594,3762124⟩,
  ⟨3475542,3762076⟩,
  ⟨3475490,3762029⟩,
  ⟨3475438,3761981⟩,
  ⟨3475387,3761934⟩,
  ⟨3475335,3761887⟩,
  ⟨3475283,3761839⟩,
  ⟨3475231,3761792⟩,
  ⟨3475179,3761744⟩,
  ⟨3475127,3761697⟩,
  ⟨3475076,3761650⟩,
  ⟨3475024,3761602⟩,
  ⟨3474972,3761555⟩,
  ⟨3474920,3761507⟩,
  ⟨3474868,3761460⟩,
  ⟨3474817,3761413⟩,
  ⟨3474765,3761365⟩,
  ⟨3474713,3761318⟩,
  ⟨3474661,3761270⟩,
  ⟨3474610,3761223⟩
]

theorem screenA230300Block10528_10560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10528 screenA230300Boundary10560 screenA230300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10528 screenA230300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10560_10592 : List CellEndpoint := [
  ⟨3474558,3761176⟩,
  ⟨3474506,3761128⟩,
  ⟨3474454,3761081⟩,
  ⟨3474402,3761034⟩,
  ⟨3474351,3760986⟩,
  ⟨3474299,3760939⟩,
  ⟨3474247,3760892⟩,
  ⟨3474195,3760844⟩,
  ⟨3474144,3760797⟩,
  ⟨3474092,3760750⟩,
  ⟨3474040,3760702⟩,
  ⟨3473989,3760655⟩,
  ⟨3473937,3760608⟩,
  ⟨3473885,3760560⟩,
  ⟨3473833,3760513⟩,
  ⟨3473782,3760466⟩,
  ⟨3473730,3760418⟩,
  ⟨3473678,3760371⟩,
  ⟨3473627,3760324⟩,
  ⟨3473575,3760276⟩,
  ⟨3473523,3760229⟩,
  ⟨3473471,3760182⟩,
  ⟨3473420,3760135⟩,
  ⟨3473368,3760087⟩,
  ⟨3473316,3760040⟩,
  ⟨3473265,3759993⟩,
  ⟨3473213,3759945⟩,
  ⟨3473161,3759898⟩,
  ⟨3473110,3759851⟩,
  ⟨3473058,3759804⟩,
  ⟨3473006,3759756⟩,
  ⟨3472955,3759709⟩
]

theorem screenA230300Block10560_10592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10560 screenA230300Boundary10592 screenA230300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10560 screenA230300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10592_10624 : List CellEndpoint := [
  ⟨3472903,3759662⟩,
  ⟨3472851,3759615⟩,
  ⟨3472800,3759567⟩,
  ⟨3472748,3759520⟩,
  ⟨3472697,3759473⟩,
  ⟨3472645,3759426⟩,
  ⟨3472593,3759379⟩,
  ⟨3472542,3759331⟩,
  ⟨3472490,3759284⟩,
  ⟨3472438,3759237⟩,
  ⟨3472387,3759190⟩,
  ⟨3472335,3759143⟩,
  ⟨3472284,3759095⟩,
  ⟨3472232,3759048⟩,
  ⟨3472180,3759001⟩,
  ⟨3472129,3758954⟩,
  ⟨3472077,3758907⟩,
  ⟨3472026,3758859⟩,
  ⟨3471974,3758812⟩,
  ⟨3471923,3758765⟩,
  ⟨3471871,3758718⟩,
  ⟨3471819,3758671⟩,
  ⟨3471768,3758624⟩,
  ⟨3471716,3758576⟩,
  ⟨3471665,3758529⟩,
  ⟨3471613,3758482⟩,
  ⟨3471562,3758435⟩,
  ⟨3471510,3758388⟩,
  ⟨3471459,3758341⟩,
  ⟨3471407,3758294⟩,
  ⟨3471355,3758246⟩,
  ⟨3471304,3758199⟩
]

theorem screenA230300Block10592_10624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10592 screenA230300Boundary10624 screenA230300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10592 screenA230300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10624_10656 : List CellEndpoint := [
  ⟨3471252,3758152⟩,
  ⟨3471201,3758105⟩,
  ⟨3471149,3758058⟩,
  ⟨3471098,3758011⟩,
  ⟨3471046,3757964⟩,
  ⟨3470995,3757917⟩,
  ⟨3470943,3757870⟩,
  ⟨3470892,3757823⟩,
  ⟨3470840,3757775⟩,
  ⟨3470789,3757728⟩,
  ⟨3470737,3757681⟩,
  ⟨3470686,3757634⟩,
  ⟨3470634,3757587⟩,
  ⟨3470583,3757540⟩,
  ⟨3470531,3757493⟩,
  ⟨3470480,3757446⟩,
  ⟨3470429,3757399⟩,
  ⟨3470377,3757352⟩,
  ⟨3470326,3757305⟩,
  ⟨3470274,3757258⟩,
  ⟨3470223,3757211⟩,
  ⟨3470171,3757164⟩,
  ⟨3470120,3757117⟩,
  ⟨3470068,3757070⟩,
  ⟨3470017,3757023⟩,
  ⟨3469966,3756976⟩,
  ⟨3469914,3756929⟩,
  ⟨3469863,3756882⟩,
  ⟨3469811,3756835⟩,
  ⟨3469760,3756788⟩,
  ⟨3469708,3756741⟩,
  ⟨3469657,3756694⟩
]

theorem screenA230300Block10624_10656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10624 screenA230300Boundary10656 screenA230300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10624 screenA230300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10656_10688 : List CellEndpoint := [
  ⟨3469606,3756647⟩,
  ⟨3469554,3756600⟩,
  ⟨3469503,3756553⟩,
  ⟨3469451,3756506⟩,
  ⟨3469400,3756459⟩,
  ⟨3469349,3756412⟩,
  ⟨3469297,3756365⟩,
  ⟨3469246,3756318⟩,
  ⟨3469195,3756271⟩,
  ⟨3469143,3756224⟩,
  ⟨3469092,3756177⟩,
  ⟨3469041,3756130⟩,
  ⟨3468989,3756083⟩,
  ⟨3468938,3756036⟩,
  ⟨3468886,3755989⟩,
  ⟨3468835,3755942⟩,
  ⟨3468784,3755895⟩,
  ⟨3468732,3755848⟩,
  ⟨3468681,3755801⟩,
  ⟨3468630,3755754⟩,
  ⟨3468579,3755708⟩,
  ⟨3468527,3755661⟩,
  ⟨3468476,3755614⟩,
  ⟨3468425,3755567⟩,
  ⟨3468373,3755520⟩,
  ⟨3468322,3755473⟩,
  ⟨3468271,3755426⟩,
  ⟨3468219,3755379⟩,
  ⟨3468168,3755332⟩,
  ⟨3468117,3755285⟩,
  ⟨3468066,3755239⟩,
  ⟨3468014,3755192⟩
]

theorem screenA230300Block10656_10688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10656 screenA230300Boundary10688 screenA230300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10656 screenA230300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10688_10720 : List CellEndpoint := [
  ⟨3467963,3755145⟩,
  ⟨3467912,3755098⟩,
  ⟨3467860,3755051⟩,
  ⟨3467809,3755004⟩,
  ⟨3467758,3754957⟩,
  ⟨3467707,3754911⟩,
  ⟨3467655,3754864⟩,
  ⟨3467604,3754817⟩,
  ⟨3467553,3754770⟩,
  ⟨3467502,3754723⟩,
  ⟨3467450,3754676⟩,
  ⟨3467399,3754630⟩,
  ⟨3467348,3754583⟩,
  ⟨3467297,3754536⟩,
  ⟨3467246,3754489⟩,
  ⟨3467194,3754442⟩,
  ⟨3467143,3754395⟩,
  ⟨3467092,3754349⟩,
  ⟨3467041,3754302⟩,
  ⟨3466989,3754255⟩,
  ⟨3466938,3754208⟩,
  ⟨3466887,3754162⟩,
  ⟨3466836,3754115⟩,
  ⟨3466785,3754068⟩,
  ⟨3466733,3754021⟩,
  ⟨3466682,3753974⟩,
  ⟨3466631,3753928⟩,
  ⟨3466580,3753881⟩,
  ⟨3466529,3753834⟩,
  ⟨3466478,3753787⟩,
  ⟨3466426,3753741⟩,
  ⟨3466375,3753694⟩
]

theorem screenA230300Block10688_10720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10688 screenA230300Boundary10720 screenA230300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10688 screenA230300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10720_10752 : List CellEndpoint := [
  ⟨3466324,3753647⟩,
  ⟨3466273,3753600⟩,
  ⟨3466222,3753554⟩,
  ⟨3466171,3753507⟩,
  ⟨3466119,3753460⟩,
  ⟨3466068,3753413⟩,
  ⟨3466017,3753367⟩,
  ⟨3465966,3753320⟩,
  ⟨3465915,3753273⟩,
  ⟨3465864,3753227⟩,
  ⟨3465813,3753180⟩,
  ⟨3465762,3753133⟩,
  ⟨3465710,3753086⟩,
  ⟨3465659,3753040⟩,
  ⟨3465608,3752993⟩,
  ⟨3465557,3752946⟩,
  ⟨3465506,3752900⟩,
  ⟨3465455,3752853⟩,
  ⟨3465404,3752806⟩,
  ⟨3465353,3752760⟩,
  ⟨3465302,3752713⟩,
  ⟨3465251,3752666⟩,
  ⟨3465200,3752620⟩,
  ⟨3465149,3752573⟩,
  ⟨3465097,3752526⟩,
  ⟨3465046,3752480⟩,
  ⟨3464995,3752433⟩,
  ⟨3464944,3752386⟩,
  ⟨3464893,3752340⟩,
  ⟨3464842,3752293⟩,
  ⟨3464791,3752247⟩,
  ⟨3464740,3752200⟩
]

theorem screenA230300Block10720_10752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10720 screenA230300Boundary10752 screenA230300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 10720 screenA230300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows10240_10304 : List CellEndpoint := screenA230300Rows10240_10272++screenA230300Rows10272_10304
theorem screenA230300Block10240_10304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary10304 screenA230300Rows10240_10304 :=
  screenA230300Block10240_10272.append screenA230300Block10272_10304

def screenA230300Rows10304_10368 : List CellEndpoint := screenA230300Rows10304_10336++screenA230300Rows10336_10368
theorem screenA230300Block10304_10368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10304 screenA230300Boundary10368 screenA230300Rows10304_10368 :=
  screenA230300Block10304_10336.append screenA230300Block10336_10368

def screenA230300Rows10240_10368 : List CellEndpoint := screenA230300Rows10240_10304++screenA230300Rows10304_10368
theorem screenA230300Block10240_10368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary10368 screenA230300Rows10240_10368 :=
  screenA230300Block10240_10304.append screenA230300Block10304_10368

def screenA230300Rows10368_10432 : List CellEndpoint := screenA230300Rows10368_10400++screenA230300Rows10400_10432
theorem screenA230300Block10368_10432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10368 screenA230300Boundary10432 screenA230300Rows10368_10432 :=
  screenA230300Block10368_10400.append screenA230300Block10400_10432

def screenA230300Rows10432_10496 : List CellEndpoint := screenA230300Rows10432_10464++screenA230300Rows10464_10496
theorem screenA230300Block10432_10496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10432 screenA230300Boundary10496 screenA230300Rows10432_10496 :=
  screenA230300Block10432_10464.append screenA230300Block10464_10496

def screenA230300Rows10368_10496 : List CellEndpoint := screenA230300Rows10368_10432++screenA230300Rows10432_10496
theorem screenA230300Block10368_10496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10368 screenA230300Boundary10496 screenA230300Rows10368_10496 :=
  screenA230300Block10368_10432.append screenA230300Block10432_10496

def screenA230300Rows10240_10496 : List CellEndpoint := screenA230300Rows10240_10368++screenA230300Rows10368_10496
theorem screenA230300Block10240_10496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary10496 screenA230300Rows10240_10496 :=
  screenA230300Block10240_10368.append screenA230300Block10368_10496

def screenA230300Rows10496_10560 : List CellEndpoint := screenA230300Rows10496_10528++screenA230300Rows10528_10560
theorem screenA230300Block10496_10560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10496 screenA230300Boundary10560 screenA230300Rows10496_10560 :=
  screenA230300Block10496_10528.append screenA230300Block10528_10560

def screenA230300Rows10560_10624 : List CellEndpoint := screenA230300Rows10560_10592++screenA230300Rows10592_10624
theorem screenA230300Block10560_10624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10560 screenA230300Boundary10624 screenA230300Rows10560_10624 :=
  screenA230300Block10560_10592.append screenA230300Block10592_10624

def screenA230300Rows10496_10624 : List CellEndpoint := screenA230300Rows10496_10560++screenA230300Rows10560_10624
theorem screenA230300Block10496_10624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10496 screenA230300Boundary10624 screenA230300Rows10496_10624 :=
  screenA230300Block10496_10560.append screenA230300Block10560_10624

def screenA230300Rows10624_10688 : List CellEndpoint := screenA230300Rows10624_10656++screenA230300Rows10656_10688
theorem screenA230300Block10624_10688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10624 screenA230300Boundary10688 screenA230300Rows10624_10688 :=
  screenA230300Block10624_10656.append screenA230300Block10656_10688

def screenA230300Rows10688_10752 : List CellEndpoint := screenA230300Rows10688_10720++screenA230300Rows10720_10752
theorem screenA230300Block10688_10752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10688 screenA230300Boundary10752 screenA230300Rows10688_10752 :=
  screenA230300Block10688_10720.append screenA230300Block10720_10752

def screenA230300Rows10624_10752 : List CellEndpoint := screenA230300Rows10624_10688++screenA230300Rows10688_10752
theorem screenA230300Block10624_10752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10624 screenA230300Boundary10752 screenA230300Rows10624_10752 :=
  screenA230300Block10624_10688.append screenA230300Block10688_10752

def screenA230300Rows10496_10752 : List CellEndpoint := screenA230300Rows10496_10624++screenA230300Rows10624_10752
theorem screenA230300Block10496_10752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10496 screenA230300Boundary10752 screenA230300Rows10496_10752 :=
  screenA230300Block10496_10624.append screenA230300Block10624_10752

def screenA230300Rows10240_10752 : List CellEndpoint := screenA230300Rows10240_10496++screenA230300Rows10496_10752
theorem screenA230300Block10240_10752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary10752 screenA230300Rows10240_10752 :=
  screenA230300Block10240_10496.append screenA230300Block10496_10752

end V8.RealModel.ScreenGrid
