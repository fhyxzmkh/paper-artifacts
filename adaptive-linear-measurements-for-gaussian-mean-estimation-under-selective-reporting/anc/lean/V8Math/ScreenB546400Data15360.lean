import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows15360_15392 : List CellEndpoint := [
  ⟨3513582,3803823⟩,
  ⟨3513545,3803791⟩,
  ⟨3513509,3803759⟩,
  ⟨3513473,3803727⟩,
  ⟨3513436,3803694⟩,
  ⟨3513400,3803662⟩,
  ⟨3513364,3803630⟩,
  ⟨3513327,3803598⟩,
  ⟨3513291,3803565⟩,
  ⟨3513255,3803533⟩,
  ⟨3513219,3803501⟩,
  ⟨3513182,3803469⟩,
  ⟨3513146,3803437⟩,
  ⟨3513110,3803404⟩,
  ⟨3513073,3803372⟩,
  ⟨3513037,3803340⟩,
  ⟨3513001,3803308⟩,
  ⟨3512964,3803276⟩,
  ⟨3512928,3803243⟩,
  ⟨3512892,3803211⟩,
  ⟨3512856,3803179⟩,
  ⟨3512819,3803147⟩,
  ⟨3512783,3803115⟩,
  ⟨3512747,3803082⟩,
  ⟨3512710,3803050⟩,
  ⟨3512674,3803018⟩,
  ⟨3512638,3802986⟩,
  ⟨3512602,3802954⟩,
  ⟨3512565,3802921⟩,
  ⟨3512529,3802889⟩,
  ⟨3512493,3802857⟩,
  ⟨3512456,3802825⟩
]

theorem screenB546400Block15360_15392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary15392 screenB546400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15360 screenB546400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15392_15424 : List CellEndpoint := [
  ⟨3512420,3802793⟩,
  ⟨3512384,3802760⟩,
  ⟨3512348,3802728⟩,
  ⟨3512311,3802696⟩,
  ⟨3512275,3802664⟩,
  ⟨3512239,3802632⟩,
  ⟨3512203,3802600⟩,
  ⟨3512166,3802567⟩,
  ⟨3512130,3802535⟩,
  ⟨3512094,3802503⟩,
  ⟨3512058,3802471⟩,
  ⟨3512021,3802439⟩,
  ⟨3511985,3802407⟩,
  ⟨3511949,3802374⟩,
  ⟨3511913,3802342⟩,
  ⟨3511876,3802310⟩,
  ⟨3511840,3802278⟩,
  ⟨3511804,3802246⟩,
  ⟨3511768,3802214⟩,
  ⟨3511731,3802182⟩,
  ⟨3511695,3802149⟩,
  ⟨3511659,3802117⟩,
  ⟨3511623,3802085⟩,
  ⟨3511587,3802053⟩,
  ⟨3511550,3802021⟩,
  ⟨3511514,3801989⟩,
  ⟨3511478,3801957⟩,
  ⟨3511442,3801925⟩,
  ⟨3511405,3801892⟩,
  ⟨3511369,3801860⟩,
  ⟨3511333,3801828⟩,
  ⟨3511297,3801796⟩
]

theorem screenB546400Block15392_15424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15392 screenB546400Boundary15424 screenB546400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15392 screenB546400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15424_15456 : List CellEndpoint := [
  ⟨3511261,3801764⟩,
  ⟨3511224,3801732⟩,
  ⟨3511188,3801700⟩,
  ⟨3511152,3801668⟩,
  ⟨3511116,3801635⟩,
  ⟨3511079,3801603⟩,
  ⟨3511043,3801571⟩,
  ⟨3511007,3801539⟩,
  ⟨3510971,3801507⟩,
  ⟨3510935,3801475⟩,
  ⟨3510898,3801443⟩,
  ⟨3510862,3801411⟩,
  ⟨3510826,3801379⟩,
  ⟨3510790,3801346⟩,
  ⟨3510754,3801314⟩,
  ⟨3510718,3801282⟩,
  ⟨3510681,3801250⟩,
  ⟨3510645,3801218⟩,
  ⟨3510609,3801186⟩,
  ⟨3510573,3801154⟩,
  ⟨3510537,3801122⟩,
  ⟨3510500,3801090⟩,
  ⟨3510464,3801058⟩,
  ⟨3510428,3801026⟩,
  ⟨3510392,3800994⟩,
  ⟨3510356,3800961⟩,
  ⟨3510320,3800929⟩,
  ⟨3510283,3800897⟩,
  ⟨3510247,3800865⟩,
  ⟨3510211,3800833⟩,
  ⟨3510175,3800801⟩,
  ⟨3510139,3800769⟩
]

theorem screenB546400Block15424_15456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15424 screenB546400Boundary15456 screenB546400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15424 screenB546400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15456_15488 : List CellEndpoint := [
  ⟨3510103,3800737⟩,
  ⟨3510066,3800705⟩,
  ⟨3510030,3800673⟩,
  ⟨3509994,3800641⟩,
  ⟨3509958,3800609⟩,
  ⟨3509922,3800577⟩,
  ⟨3509886,3800545⟩,
  ⟨3509849,3800513⟩,
  ⟨3509813,3800481⟩,
  ⟨3509777,3800449⟩,
  ⟨3509741,3800416⟩,
  ⟨3509705,3800384⟩,
  ⟨3509669,3800352⟩,
  ⟨3509633,3800320⟩,
  ⟨3509597,3800288⟩,
  ⟨3509560,3800256⟩,
  ⟨3509524,3800224⟩,
  ⟨3509488,3800192⟩,
  ⟨3509452,3800160⟩,
  ⟨3509416,3800128⟩,
  ⟨3509380,3800096⟩,
  ⟨3509344,3800064⟩,
  ⟨3509308,3800032⟩,
  ⟨3509271,3800000⟩,
  ⟨3509235,3799968⟩,
  ⟨3509199,3799936⟩,
  ⟨3509163,3799904⟩,
  ⟨3509127,3799872⟩,
  ⟨3509091,3799840⟩,
  ⟨3509055,3799808⟩,
  ⟨3509019,3799776⟩,
  ⟨3508983,3799744⟩
]

theorem screenB546400Block15456_15488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15456 screenB546400Boundary15488 screenB546400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15456 screenB546400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15488_15520 : List CellEndpoint := [
  ⟨3508946,3799712⟩,
  ⟨3508910,3799680⟩,
  ⟨3508874,3799648⟩,
  ⟨3508838,3799616⟩,
  ⟨3508802,3799584⟩,
  ⟨3508766,3799552⟩,
  ⟨3508730,3799520⟩,
  ⟨3508694,3799488⟩,
  ⟨3508658,3799456⟩,
  ⟨3508622,3799424⟩,
  ⟨3508586,3799392⟩,
  ⟨3508549,3799360⟩,
  ⟨3508513,3799328⟩,
  ⟨3508477,3799296⟩,
  ⟨3508441,3799264⟩,
  ⟨3508405,3799232⟩,
  ⟨3508369,3799200⟩,
  ⟨3508333,3799168⟩,
  ⟨3508297,3799136⟩,
  ⟨3508261,3799104⟩,
  ⟨3508225,3799072⟩,
  ⟨3508189,3799040⟩,
  ⟨3508153,3799008⟩,
  ⟨3508117,3798976⟩,
  ⟨3508081,3798944⟩,
  ⟨3508045,3798912⟩,
  ⟨3508009,3798881⟩,
  ⟨3507972,3798849⟩,
  ⟨3507936,3798817⟩,
  ⟨3507900,3798785⟩,
  ⟨3507864,3798753⟩,
  ⟨3507828,3798721⟩
]

theorem screenB546400Block15488_15520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15488 screenB546400Boundary15520 screenB546400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15488 screenB546400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15520_15552 : List CellEndpoint := [
  ⟨3507792,3798689⟩,
  ⟨3507756,3798657⟩,
  ⟨3507720,3798625⟩,
  ⟨3507684,3798593⟩,
  ⟨3507648,3798561⟩,
  ⟨3507612,3798529⟩,
  ⟨3507576,3798497⟩,
  ⟨3507540,3798465⟩,
  ⟨3507504,3798433⟩,
  ⟨3507468,3798401⟩,
  ⟨3507432,3798369⟩,
  ⟨3507396,3798338⟩,
  ⟨3507360,3798306⟩,
  ⟨3507324,3798274⟩,
  ⟨3507288,3798242⟩,
  ⟨3507252,3798210⟩,
  ⟨3507216,3798178⟩,
  ⟨3507180,3798146⟩,
  ⟨3507144,3798114⟩,
  ⟨3507108,3798082⟩,
  ⟨3507072,3798050⟩,
  ⟨3507036,3798018⟩,
  ⟨3507000,3797986⟩,
  ⟨3506964,3797955⟩,
  ⟨3506928,3797923⟩,
  ⟨3506892,3797891⟩,
  ⟨3506856,3797859⟩,
  ⟨3506820,3797827⟩,
  ⟨3506784,3797795⟩,
  ⟨3506748,3797763⟩,
  ⟨3506712,3797731⟩,
  ⟨3506676,3797699⟩
]

theorem screenB546400Block15520_15552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15520 screenB546400Boundary15552 screenB546400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15520 screenB546400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15552_15584 : List CellEndpoint := [
  ⟨3506640,3797668⟩,
  ⟨3506604,3797636⟩,
  ⟨3506568,3797604⟩,
  ⟨3506532,3797572⟩,
  ⟨3506496,3797540⟩,
  ⟨3506460,3797508⟩,
  ⟨3506424,3797476⟩,
  ⟨3506388,3797444⟩,
  ⟨3506352,3797412⟩,
  ⟨3506316,3797381⟩,
  ⟨3506280,3797349⟩,
  ⟨3506244,3797317⟩,
  ⟨3506208,3797285⟩,
  ⟨3506172,3797253⟩,
  ⟨3506136,3797221⟩,
  ⟨3506101,3797189⟩,
  ⟨3506065,3797158⟩,
  ⟨3506029,3797126⟩,
  ⟨3505993,3797094⟩,
  ⟨3505957,3797062⟩,
  ⟨3505921,3797030⟩,
  ⟨3505885,3796998⟩,
  ⟨3505849,3796966⟩,
  ⟨3505813,3796935⟩,
  ⟨3505777,3796903⟩,
  ⟨3505741,3796871⟩,
  ⟨3505705,3796839⟩,
  ⟨3505669,3796807⟩,
  ⟨3505633,3796775⟩,
  ⟨3505597,3796744⟩,
  ⟨3505561,3796712⟩,
  ⟨3505525,3796680⟩
]

theorem screenB546400Block15552_15584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15552 screenB546400Boundary15584 screenB546400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15552 screenB546400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15584_15616 : List CellEndpoint := [
  ⟨3505489,3796648⟩,
  ⟨3505454,3796616⟩,
  ⟨3505418,3796584⟩,
  ⟨3505382,3796553⟩,
  ⟨3505346,3796521⟩,
  ⟨3505310,3796489⟩,
  ⟨3505274,3796457⟩,
  ⟨3505238,3796425⟩,
  ⟨3505202,3796394⟩,
  ⟨3505166,3796362⟩,
  ⟨3505130,3796330⟩,
  ⟨3505094,3796298⟩,
  ⟨3505058,3796266⟩,
  ⟨3505023,3796234⟩,
  ⟨3504987,3796203⟩,
  ⟨3504951,3796171⟩,
  ⟨3504915,3796139⟩,
  ⟨3504879,3796107⟩,
  ⟨3504843,3796075⟩,
  ⟨3504807,3796044⟩,
  ⟨3504771,3796012⟩,
  ⟨3504735,3795980⟩,
  ⟨3504699,3795948⟩,
  ⟨3504664,3795916⟩,
  ⟨3504628,3795885⟩,
  ⟨3504592,3795853⟩,
  ⟨3504556,3795821⟩,
  ⟨3504520,3795789⟩,
  ⟨3504484,3795758⟩,
  ⟨3504448,3795726⟩,
  ⟨3504412,3795694⟩,
  ⟨3504377,3795662⟩
]

theorem screenB546400Block15584_15616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15584 screenB546400Boundary15616 screenB546400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15584 screenB546400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15616_15648 : List CellEndpoint := [
  ⟨3504341,3795630⟩,
  ⟨3504305,3795599⟩,
  ⟨3504269,3795567⟩,
  ⟨3504233,3795535⟩,
  ⟨3504197,3795503⟩,
  ⟨3504161,3795472⟩,
  ⟨3504126,3795440⟩,
  ⟨3504090,3795408⟩,
  ⟨3504054,3795376⟩,
  ⟨3504018,3795345⟩,
  ⟨3503982,3795313⟩,
  ⟨3503946,3795281⟩,
  ⟨3503910,3795249⟩,
  ⟨3503875,3795218⟩,
  ⟨3503839,3795186⟩,
  ⟨3503803,3795154⟩,
  ⟨3503767,3795122⟩,
  ⟨3503731,3795091⟩,
  ⟨3503695,3795059⟩,
  ⟨3503660,3795027⟩,
  ⟨3503624,3794995⟩,
  ⟨3503588,3794964⟩,
  ⟨3503552,3794932⟩,
  ⟨3503516,3794900⟩,
  ⟨3503480,3794869⟩,
  ⟨3503445,3794837⟩,
  ⟨3503409,3794805⟩,
  ⟨3503373,3794773⟩,
  ⟨3503337,3794742⟩,
  ⟨3503301,3794710⟩,
  ⟨3503265,3794678⟩,
  ⟨3503230,3794646⟩
]

theorem screenB546400Block15616_15648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15616 screenB546400Boundary15648 screenB546400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15616 screenB546400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15648_15680 : List CellEndpoint := [
  ⟨3503194,3794615⟩,
  ⟨3503158,3794583⟩,
  ⟨3503122,3794551⟩,
  ⟨3503086,3794520⟩,
  ⟨3503051,3794488⟩,
  ⟨3503015,3794456⟩,
  ⟨3502979,3794424⟩,
  ⟨3502943,3794393⟩,
  ⟨3502907,3794361⟩,
  ⟨3502872,3794329⟩,
  ⟨3502836,3794298⟩,
  ⟨3502800,3794266⟩,
  ⟨3502764,3794234⟩,
  ⟨3502728,3794203⟩,
  ⟨3502693,3794171⟩,
  ⟨3502657,3794139⟩,
  ⟨3502621,3794108⟩,
  ⟨3502585,3794076⟩,
  ⟨3502549,3794044⟩,
  ⟨3502514,3794012⟩,
  ⟨3502478,3793981⟩,
  ⟨3502442,3793949⟩,
  ⟨3502406,3793917⟩,
  ⟨3502371,3793886⟩,
  ⟨3502335,3793854⟩,
  ⟨3502299,3793822⟩,
  ⟨3502263,3793791⟩,
  ⟨3502228,3793759⟩,
  ⟨3502192,3793727⟩,
  ⟨3502156,3793696⟩,
  ⟨3502120,3793664⟩,
  ⟨3502085,3793632⟩
]

theorem screenB546400Block15648_15680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15648 screenB546400Boundary15680 screenB546400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15648 screenB546400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15680_15712 : List CellEndpoint := [
  ⟨3502049,3793601⟩,
  ⟨3502013,3793569⟩,
  ⟨3501977,3793538⟩,
  ⟨3501941,3793506⟩,
  ⟨3501906,3793474⟩,
  ⟨3501870,3793443⟩,
  ⟨3501834,3793411⟩,
  ⟨3501799,3793379⟩,
  ⟨3501763,3793348⟩,
  ⟨3501727,3793316⟩,
  ⟨3501691,3793284⟩,
  ⟨3501656,3793253⟩,
  ⟨3501620,3793221⟩,
  ⟨3501584,3793189⟩,
  ⟨3501548,3793158⟩,
  ⟨3501513,3793126⟩,
  ⟨3501477,3793095⟩,
  ⟨3501441,3793063⟩,
  ⟨3501405,3793031⟩,
  ⟨3501370,3793000⟩,
  ⟨3501334,3792968⟩,
  ⟨3501298,3792936⟩,
  ⟨3501263,3792905⟩,
  ⟨3501227,3792873⟩,
  ⟨3501191,3792842⟩,
  ⟨3501155,3792810⟩,
  ⟨3501120,3792778⟩,
  ⟨3501084,3792747⟩,
  ⟨3501048,3792715⟩,
  ⟨3501013,3792684⟩,
  ⟨3500977,3792652⟩,
  ⟨3500941,3792620⟩
]

theorem screenB546400Block15680_15712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15680 screenB546400Boundary15712 screenB546400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15680 screenB546400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15712_15744 : List CellEndpoint := [
  ⟨3500906,3792589⟩,
  ⟨3500870,3792557⟩,
  ⟨3500834,3792526⟩,
  ⟨3500798,3792494⟩,
  ⟨3500763,3792462⟩,
  ⟨3500727,3792431⟩,
  ⟨3500691,3792399⟩,
  ⟨3500656,3792368⟩,
  ⟨3500620,3792336⟩,
  ⟨3500584,3792304⟩,
  ⟨3500549,3792273⟩,
  ⟨3500513,3792241⟩,
  ⟨3500477,3792210⟩,
  ⟨3500442,3792178⟩,
  ⟨3500406,3792147⟩,
  ⟨3500370,3792115⟩,
  ⟨3500335,3792083⟩,
  ⟨3500299,3792052⟩,
  ⟨3500263,3792020⟩,
  ⟨3500228,3791989⟩,
  ⟨3500192,3791957⟩,
  ⟨3500156,3791926⟩,
  ⟨3500121,3791894⟩,
  ⟨3500085,3791862⟩,
  ⟨3500049,3791831⟩,
  ⟨3500014,3791799⟩,
  ⟨3499978,3791768⟩,
  ⟨3499942,3791736⟩,
  ⟨3499907,3791705⟩,
  ⟨3499871,3791673⟩,
  ⟨3499835,3791642⟩,
  ⟨3499800,3791610⟩
]

theorem screenB546400Block15712_15744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15712 screenB546400Boundary15744 screenB546400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15712 screenB546400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15744_15776 : List CellEndpoint := [
  ⟨3499764,3791578⟩,
  ⟨3499728,3791547⟩,
  ⟨3499693,3791515⟩,
  ⟨3499657,3791484⟩,
  ⟨3499621,3791452⟩,
  ⟨3499586,3791421⟩,
  ⟨3499550,3791389⟩,
  ⟨3499514,3791358⟩,
  ⟨3499479,3791326⟩,
  ⟨3499443,3791295⟩,
  ⟨3499408,3791263⟩,
  ⟨3499372,3791232⟩,
  ⟨3499336,3791200⟩,
  ⟨3499301,3791169⟩,
  ⟨3499265,3791137⟩,
  ⟨3499229,3791106⟩,
  ⟨3499194,3791074⟩,
  ⟨3499158,3791042⟩,
  ⟨3499123,3791011⟩,
  ⟨3499087,3790979⟩,
  ⟨3499051,3790948⟩,
  ⟨3499016,3790916⟩,
  ⟨3498980,3790885⟩,
  ⟨3498945,3790853⟩,
  ⟨3498909,3790822⟩,
  ⟨3498873,3790790⟩,
  ⟨3498838,3790759⟩,
  ⟨3498802,3790727⟩,
  ⟨3498767,3790696⟩,
  ⟨3498731,3790664⟩,
  ⟨3498695,3790633⟩,
  ⟨3498660,3790601⟩
]

theorem screenB546400Block15744_15776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15744 screenB546400Boundary15776 screenB546400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15744 screenB546400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15776_15808 : List CellEndpoint := [
  ⟨3498624,3790570⟩,
  ⟨3498589,3790539⟩,
  ⟨3498553,3790507⟩,
  ⟨3498517,3790476⟩,
  ⟨3498482,3790444⟩,
  ⟨3498446,3790413⟩,
  ⟨3498411,3790381⟩,
  ⟨3498375,3790350⟩,
  ⟨3498340,3790318⟩,
  ⟨3498304,3790287⟩,
  ⟨3498268,3790255⟩,
  ⟨3498233,3790224⟩,
  ⟨3498197,3790192⟩,
  ⟨3498162,3790161⟩,
  ⟨3498126,3790129⟩,
  ⟨3498091,3790098⟩,
  ⟨3498055,3790066⟩,
  ⟨3498019,3790035⟩,
  ⟨3497984,3790004⟩,
  ⟨3497948,3789972⟩,
  ⟨3497913,3789941⟩,
  ⟨3497877,3789909⟩,
  ⟨3497842,3789878⟩,
  ⟨3497806,3789846⟩,
  ⟨3497771,3789815⟩,
  ⟨3497735,3789783⟩,
  ⟨3497700,3789752⟩,
  ⟨3497664,3789720⟩,
  ⟨3497628,3789689⟩,
  ⟨3497593,3789658⟩,
  ⟨3497557,3789626⟩,
  ⟨3497522,3789595⟩
]

theorem screenB546400Block15776_15808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15776 screenB546400Boundary15808 screenB546400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15776 screenB546400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15808_15840 : List CellEndpoint := [
  ⟨3497486,3789563⟩,
  ⟨3497451,3789532⟩,
  ⟨3497415,3789500⟩,
  ⟨3497380,3789469⟩,
  ⟨3497344,3789438⟩,
  ⟨3497309,3789406⟩,
  ⟨3497273,3789375⟩,
  ⟨3497238,3789343⟩,
  ⟨3497202,3789312⟩,
  ⟨3497167,3789281⟩,
  ⟨3497131,3789249⟩,
  ⟨3497096,3789218⟩,
  ⟨3497060,3789186⟩,
  ⟨3497025,3789155⟩,
  ⟨3496989,3789123⟩,
  ⟨3496954,3789092⟩,
  ⟨3496918,3789061⟩,
  ⟨3496883,3789029⟩,
  ⟨3496847,3788998⟩,
  ⟨3496812,3788966⟩,
  ⟨3496776,3788935⟩,
  ⟨3496741,3788904⟩,
  ⟨3496705,3788872⟩,
  ⟨3496670,3788841⟩,
  ⟨3496634,3788810⟩,
  ⟨3496599,3788778⟩,
  ⟨3496563,3788747⟩,
  ⟨3496528,3788715⟩,
  ⟨3496492,3788684⟩,
  ⟨3496457,3788653⟩,
  ⟨3496421,3788621⟩,
  ⟨3496386,3788590⟩
]

theorem screenB546400Block15808_15840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15808 screenB546400Boundary15840 screenB546400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15808 screenB546400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15840_15872 : List CellEndpoint := [
  ⟨3496350,3788558⟩,
  ⟨3496315,3788527⟩,
  ⟨3496279,3788496⟩,
  ⟨3496244,3788464⟩,
  ⟨3496208,3788433⟩,
  ⟨3496173,3788402⟩,
  ⟨3496137,3788370⟩,
  ⟨3496102,3788339⟩,
  ⟨3496066,3788308⟩,
  ⟨3496031,3788276⟩,
  ⟨3495996,3788245⟩,
  ⟨3495960,3788213⟩,
  ⟨3495925,3788182⟩,
  ⟨3495889,3788151⟩,
  ⟨3495854,3788119⟩,
  ⟨3495818,3788088⟩,
  ⟨3495783,3788057⟩,
  ⟨3495747,3788025⟩,
  ⟨3495712,3787994⟩,
  ⟨3495677,3787963⟩,
  ⟨3495641,3787931⟩,
  ⟨3495606,3787900⟩,
  ⟨3495570,3787869⟩,
  ⟨3495535,3787837⟩,
  ⟨3495499,3787806⟩,
  ⟨3495464,3787775⟩,
  ⟨3495428,3787743⟩,
  ⟨3495393,3787712⟩,
  ⟨3495358,3787681⟩,
  ⟨3495322,3787649⟩,
  ⟨3495287,3787618⟩,
  ⟨3495251,3787587⟩
]

theorem screenB546400Block15840_15872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15840 screenB546400Boundary15872 screenB546400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15840 screenB546400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15872_15904 : List CellEndpoint := [
  ⟨3495216,3787555⟩,
  ⟨3495180,3787524⟩,
  ⟨3495145,3787493⟩,
  ⟨3495110,3787461⟩,
  ⟨3495074,3787430⟩,
  ⟨3495039,3787399⟩,
  ⟨3495003,3787368⟩,
  ⟨3494968,3787336⟩,
  ⟨3494933,3787305⟩,
  ⟨3494897,3787274⟩,
  ⟨3494862,3787242⟩,
  ⟨3494826,3787211⟩,
  ⟨3494791,3787180⟩,
  ⟨3494756,3787148⟩,
  ⟨3494720,3787117⟩,
  ⟨3494685,3787086⟩,
  ⟨3494649,3787055⟩,
  ⟨3494614,3787023⟩,
  ⟨3494579,3786992⟩,
  ⟨3494543,3786961⟩,
  ⟨3494508,3786929⟩,
  ⟨3494472,3786898⟩,
  ⟨3494437,3786867⟩,
  ⟨3494402,3786836⟩,
  ⟨3494366,3786804⟩,
  ⟨3494331,3786773⟩,
  ⟨3494295,3786742⟩,
  ⟨3494260,3786710⟩,
  ⟨3494225,3786679⟩,
  ⟨3494189,3786648⟩,
  ⟨3494154,3786617⟩,
  ⟨3494119,3786585⟩
]

theorem screenB546400Block15872_15904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15872 screenB546400Boundary15904 screenB546400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15872 screenB546400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15904_15936 : List CellEndpoint := [
  ⟨3494083,3786554⟩,
  ⟨3494048,3786523⟩,
  ⟨3494012,3786492⟩,
  ⟨3493977,3786460⟩,
  ⟨3493942,3786429⟩,
  ⟨3493906,3786398⟩,
  ⟨3493871,3786367⟩,
  ⟨3493836,3786335⟩,
  ⟨3493800,3786304⟩,
  ⟨3493765,3786273⟩,
  ⟨3493730,3786242⟩,
  ⟨3493694,3786210⟩,
  ⟨3493659,3786179⟩,
  ⟨3493624,3786148⟩,
  ⟨3493588,3786117⟩,
  ⟨3493553,3786085⟩,
  ⟨3493517,3786054⟩,
  ⟨3493482,3786023⟩,
  ⟨3493447,3785992⟩,
  ⟨3493411,3785960⟩,
  ⟨3493376,3785929⟩,
  ⟨3493341,3785898⟩,
  ⟨3493305,3785867⟩,
  ⟨3493270,3785836⟩,
  ⟨3493235,3785804⟩,
  ⟨3493199,3785773⟩,
  ⟨3493164,3785742⟩,
  ⟨3493129,3785711⟩,
  ⟨3493094,3785679⟩,
  ⟨3493058,3785648⟩,
  ⟨3493023,3785617⟩,
  ⟨3492988,3785586⟩
]

theorem screenB546400Block15904_15936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15904 screenB546400Boundary15936 screenB546400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15904 screenB546400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15936_15968 : List CellEndpoint := [
  ⟨3492952,3785555⟩,
  ⟨3492917,3785523⟩,
  ⟨3492882,3785492⟩,
  ⟨3492846,3785461⟩,
  ⟨3492811,3785430⟩,
  ⟨3492776,3785399⟩,
  ⟨3492740,3785367⟩,
  ⟨3492705,3785336⟩,
  ⟨3492670,3785305⟩,
  ⟨3492634,3785274⟩,
  ⟨3492599,3785243⟩,
  ⟨3492564,3785211⟩,
  ⟨3492529,3785180⟩,
  ⟨3492493,3785149⟩,
  ⟨3492458,3785118⟩,
  ⟨3492423,3785087⟩,
  ⟨3492387,3785056⟩,
  ⟨3492352,3785024⟩,
  ⟨3492317,3784993⟩,
  ⟨3492282,3784962⟩,
  ⟨3492246,3784931⟩,
  ⟨3492211,3784900⟩,
  ⟨3492176,3784868⟩,
  ⟨3492140,3784837⟩,
  ⟨3492105,3784806⟩,
  ⟨3492070,3784775⟩,
  ⟨3492035,3784744⟩,
  ⟨3491999,3784713⟩,
  ⟨3491964,3784681⟩,
  ⟨3491929,3784650⟩,
  ⟨3491894,3784619⟩,
  ⟨3491858,3784588⟩
]

theorem screenB546400Block15936_15968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15936 screenB546400Boundary15968 screenB546400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15936 screenB546400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15968_16000 : List CellEndpoint := [
  ⟨3491823,3784557⟩,
  ⟨3491788,3784526⟩,
  ⟨3491753,3784495⟩,
  ⟨3491717,3784463⟩,
  ⟨3491682,3784432⟩,
  ⟨3491647,3784401⟩,
  ⟨3491612,3784370⟩,
  ⟨3491576,3784339⟩,
  ⟨3491541,3784308⟩,
  ⟨3491506,3784277⟩,
  ⟨3491471,3784245⟩,
  ⟨3491435,3784214⟩,
  ⟨3491400,3784183⟩,
  ⟨3491365,3784152⟩,
  ⟨3491330,3784121⟩,
  ⟨3491294,3784090⟩,
  ⟨3491259,3784059⟩,
  ⟨3491224,3784028⟩,
  ⟨3491189,3783996⟩,
  ⟨3491154,3783965⟩,
  ⟨3491118,3783934⟩,
  ⟨3491083,3783903⟩,
  ⟨3491048,3783872⟩,
  ⟨3491013,3783841⟩,
  ⟨3490977,3783810⟩,
  ⟨3490942,3783779⟩,
  ⟨3490907,3783747⟩,
  ⟨3490872,3783716⟩,
  ⟨3490837,3783685⟩,
  ⟨3490801,3783654⟩,
  ⟨3490766,3783623⟩,
  ⟨3490731,3783592⟩
]

theorem screenB546400Block15968_16000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15968 screenB546400Boundary16000 screenB546400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15968 screenB546400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16000_16032 : List CellEndpoint := [
  ⟨3490696,3783561⟩,
  ⟨3490661,3783530⟩,
  ⟨3490625,3783499⟩,
  ⟨3490590,3783468⟩,
  ⟨3490555,3783437⟩,
  ⟨3490520,3783405⟩,
  ⟨3490485,3783374⟩,
  ⟨3490449,3783343⟩,
  ⟨3490414,3783312⟩,
  ⟨3490379,3783281⟩,
  ⟨3490344,3783250⟩,
  ⟨3490309,3783219⟩,
  ⟨3490273,3783188⟩,
  ⟨3490238,3783157⟩,
  ⟨3490203,3783126⟩,
  ⟨3490168,3783095⟩,
  ⟨3490133,3783064⟩,
  ⟨3490098,3783032⟩,
  ⟨3490062,3783001⟩,
  ⟨3490027,3782970⟩,
  ⟨3489992,3782939⟩,
  ⟨3489957,3782908⟩,
  ⟨3489922,3782877⟩,
  ⟨3489887,3782846⟩,
  ⟨3489851,3782815⟩,
  ⟨3489816,3782784⟩,
  ⟨3489781,3782753⟩,
  ⟨3489746,3782722⟩,
  ⟨3489711,3782691⟩,
  ⟨3489676,3782660⟩,
  ⟨3489640,3782629⟩,
  ⟨3489605,3782598⟩
]

theorem screenB546400Block16000_16032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16000 screenB546400Boundary16032 screenB546400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16000 screenB546400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16032_16064 : List CellEndpoint := [
  ⟨3489570,3782567⟩,
  ⟨3489535,3782536⟩,
  ⟨3489500,3782505⟩,
  ⟨3489465,3782474⟩,
  ⟨3489430,3782443⟩,
  ⟨3489394,3782411⟩,
  ⟨3489359,3782380⟩,
  ⟨3489324,3782349⟩,
  ⟨3489289,3782318⟩,
  ⟨3489254,3782287⟩,
  ⟨3489219,3782256⟩,
  ⟨3489184,3782225⟩,
  ⟨3489149,3782194⟩,
  ⟨3489113,3782163⟩,
  ⟨3489078,3782132⟩,
  ⟨3489043,3782101⟩,
  ⟨3489008,3782070⟩,
  ⟨3488973,3782039⟩,
  ⟨3488938,3782008⟩,
  ⟨3488903,3781977⟩,
  ⟨3488868,3781946⟩,
  ⟨3488832,3781915⟩,
  ⟨3488797,3781884⟩,
  ⟨3488762,3781853⟩,
  ⟨3488727,3781822⟩,
  ⟨3488692,3781791⟩,
  ⟨3488657,3781760⟩,
  ⟨3488622,3781729⟩,
  ⟨3488587,3781698⟩,
  ⟨3488552,3781667⟩,
  ⟨3488516,3781636⟩,
  ⟨3488481,3781605⟩
]

theorem screenB546400Block16032_16064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16032 screenB546400Boundary16064 screenB546400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16032 screenB546400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16064_16096 : List CellEndpoint := [
  ⟨3488446,3781574⟩,
  ⟨3488411,3781543⟩,
  ⟨3488376,3781512⟩,
  ⟨3488341,3781481⟩,
  ⟨3488306,3781450⟩,
  ⟨3488271,3781419⟩,
  ⟨3488236,3781388⟩,
  ⟨3488201,3781357⟩,
  ⟨3488166,3781326⟩,
  ⟨3488130,3781295⟩,
  ⟨3488095,3781264⟩,
  ⟨3488060,3781233⟩,
  ⟨3488025,3781202⟩,
  ⟨3487990,3781171⟩,
  ⟨3487955,3781141⟩,
  ⟨3487920,3781110⟩,
  ⟨3487885,3781079⟩,
  ⟨3487850,3781048⟩,
  ⟨3487815,3781017⟩,
  ⟨3487780,3780986⟩,
  ⟨3487745,3780955⟩,
  ⟨3487710,3780924⟩,
  ⟨3487675,3780893⟩,
  ⟨3487639,3780862⟩,
  ⟨3487604,3780831⟩,
  ⟨3487569,3780800⟩,
  ⟨3487534,3780769⟩,
  ⟨3487499,3780738⟩,
  ⟨3487464,3780707⟩,
  ⟨3487429,3780676⟩,
  ⟨3487394,3780645⟩,
  ⟨3487359,3780614⟩
]

theorem screenB546400Block16064_16096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16064 screenB546400Boundary16096 screenB546400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16064 screenB546400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16096_16128 : List CellEndpoint := [
  ⟨3487324,3780583⟩,
  ⟨3487289,3780553⟩,
  ⟨3487254,3780522⟩,
  ⟨3487219,3780491⟩,
  ⟨3487184,3780460⟩,
  ⟨3487149,3780429⟩,
  ⟨3487114,3780398⟩,
  ⟨3487079,3780367⟩,
  ⟨3487044,3780336⟩,
  ⟨3487009,3780305⟩,
  ⟨3486974,3780274⟩,
  ⟨3486939,3780243⟩,
  ⟨3486904,3780212⟩,
  ⟨3486869,3780181⟩,
  ⟨3486834,3780151⟩,
  ⟨3486799,3780120⟩,
  ⟨3486764,3780089⟩,
  ⟨3486729,3780058⟩,
  ⟨3486693,3780027⟩,
  ⟨3486658,3779996⟩,
  ⟨3486623,3779965⟩,
  ⟨3486588,3779934⟩,
  ⟨3486553,3779903⟩,
  ⟨3486518,3779872⟩,
  ⟨3486483,3779842⟩,
  ⟨3486448,3779811⟩,
  ⟨3486413,3779780⟩,
  ⟨3486378,3779749⟩,
  ⟨3486343,3779718⟩,
  ⟨3486308,3779687⟩,
  ⟨3486273,3779656⟩,
  ⟨3486238,3779625⟩
]

theorem screenB546400Block16096_16128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16096 screenB546400Boundary16128 screenB546400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16096 screenB546400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16128_16160 : List CellEndpoint := [
  ⟨3486203,3779594⟩,
  ⟨3486168,3779564⟩,
  ⟨3486133,3779533⟩,
  ⟨3486098,3779502⟩,
  ⟨3486064,3779471⟩,
  ⟨3486029,3779440⟩,
  ⟨3485994,3779409⟩,
  ⟨3485959,3779378⟩,
  ⟨3485924,3779347⟩,
  ⟨3485889,3779317⟩,
  ⟨3485854,3779286⟩,
  ⟨3485819,3779255⟩,
  ⟨3485784,3779224⟩,
  ⟨3485749,3779193⟩,
  ⟨3485714,3779162⟩,
  ⟨3485679,3779131⟩,
  ⟨3485644,3779101⟩,
  ⟨3485609,3779070⟩,
  ⟨3485574,3779039⟩,
  ⟨3485539,3779008⟩,
  ⟨3485504,3778977⟩,
  ⟨3485469,3778946⟩,
  ⟨3485434,3778916⟩,
  ⟨3485399,3778885⟩,
  ⟨3485364,3778854⟩,
  ⟨3485329,3778823⟩,
  ⟨3485294,3778792⟩,
  ⟨3485259,3778761⟩,
  ⟨3485224,3778731⟩,
  ⟨3485189,3778700⟩,
  ⟨3485155,3778669⟩,
  ⟨3485120,3778638⟩
]

theorem screenB546400Block16128_16160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16128 screenB546400Boundary16160 screenB546400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16128 screenB546400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16160_16192 : List CellEndpoint := [
  ⟨3485085,3778607⟩,
  ⟨3485050,3778576⟩,
  ⟨3485015,3778546⟩,
  ⟨3484980,3778515⟩,
  ⟨3484945,3778484⟩,
  ⟨3484910,3778453⟩,
  ⟨3484875,3778422⟩,
  ⟨3484840,3778391⟩,
  ⟨3484805,3778361⟩,
  ⟨3484770,3778330⟩,
  ⟨3484735,3778299⟩,
  ⟨3484700,3778268⟩,
  ⟨3484666,3778237⟩,
  ⟨3484631,3778207⟩,
  ⟨3484596,3778176⟩,
  ⟨3484561,3778145⟩,
  ⟨3484526,3778114⟩,
  ⟨3484491,3778083⟩,
  ⟨3484456,3778053⟩,
  ⟨3484421,3778022⟩,
  ⟨3484386,3777991⟩,
  ⟨3484351,3777960⟩,
  ⟨3484316,3777929⟩,
  ⟨3484282,3777899⟩,
  ⟨3484247,3777868⟩,
  ⟨3484212,3777837⟩,
  ⟨3484177,3777806⟩,
  ⟨3484142,3777776⟩,
  ⟨3484107,3777745⟩,
  ⟨3484072,3777714⟩,
  ⟨3484037,3777683⟩,
  ⟨3484002,3777652⟩
]

theorem screenB546400Block16160_16192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16160 screenB546400Boundary16192 screenB546400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16160 screenB546400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16192_16224 : List CellEndpoint := [
  ⟨3483968,3777622⟩,
  ⟨3483933,3777591⟩,
  ⟨3483898,3777560⟩,
  ⟨3483863,3777529⟩,
  ⟨3483828,3777499⟩,
  ⟨3483793,3777468⟩,
  ⟨3483758,3777437⟩,
  ⟨3483723,3777406⟩,
  ⟨3483689,3777376⟩,
  ⟨3483654,3777345⟩,
  ⟨3483619,3777314⟩,
  ⟨3483584,3777283⟩,
  ⟨3483549,3777253⟩,
  ⟨3483514,3777222⟩,
  ⟨3483479,3777191⟩,
  ⟨3483445,3777160⟩,
  ⟨3483410,3777130⟩,
  ⟨3483375,3777099⟩,
  ⟨3483340,3777068⟩,
  ⟨3483305,3777037⟩,
  ⟨3483270,3777007⟩,
  ⟨3483235,3776976⟩,
  ⟨3483201,3776945⟩,
  ⟨3483166,3776914⟩,
  ⟨3483131,3776884⟩,
  ⟨3483096,3776853⟩,
  ⟨3483061,3776822⟩,
  ⟨3483026,3776791⟩,
  ⟨3482992,3776761⟩,
  ⟨3482957,3776730⟩,
  ⟨3482922,3776699⟩,
  ⟨3482887,3776669⟩
]

theorem screenB546400Block16192_16224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16192 screenB546400Boundary16224 screenB546400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16192 screenB546400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16224_16256 : List CellEndpoint := [
  ⟨3482852,3776638⟩,
  ⟨3482817,3776607⟩,
  ⟨3482783,3776576⟩,
  ⟨3482748,3776546⟩,
  ⟨3482713,3776515⟩,
  ⟨3482678,3776484⟩,
  ⟨3482643,3776454⟩,
  ⟨3482608,3776423⟩,
  ⟨3482574,3776392⟩,
  ⟨3482539,3776361⟩,
  ⟨3482504,3776331⟩,
  ⟨3482469,3776300⟩,
  ⟨3482434,3776269⟩,
  ⟨3482400,3776239⟩,
  ⟨3482365,3776208⟩,
  ⟨3482330,3776177⟩,
  ⟨3482295,3776147⟩,
  ⟨3482260,3776116⟩,
  ⟨3482226,3776085⟩,
  ⟨3482191,3776055⟩,
  ⟨3482156,3776024⟩,
  ⟨3482121,3775993⟩,
  ⟨3482086,3775962⟩,
  ⟨3482052,3775932⟩,
  ⟨3482017,3775901⟩,
  ⟨3481982,3775870⟩,
  ⟨3481947,3775840⟩,
  ⟨3481912,3775809⟩,
  ⟨3481878,3775778⟩,
  ⟨3481843,3775748⟩,
  ⟨3481808,3775717⟩,
  ⟨3481773,3775686⟩
]

theorem screenB546400Block16224_16256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16224 screenB546400Boundary16256 screenB546400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16224 screenB546400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16256_16288 : List CellEndpoint := [
  ⟨3481738,3775656⟩,
  ⟨3481704,3775625⟩,
  ⟨3481669,3775594⟩,
  ⟨3481634,3775564⟩,
  ⟨3481599,3775533⟩,
  ⟨3481565,3775502⟩,
  ⟨3481530,3775472⟩,
  ⟨3481495,3775441⟩,
  ⟨3481460,3775410⟩,
  ⟨3481426,3775380⟩,
  ⟨3481391,3775349⟩,
  ⟨3481356,3775319⟩,
  ⟨3481321,3775288⟩,
  ⟨3481287,3775257⟩,
  ⟨3481252,3775227⟩,
  ⟨3481217,3775196⟩,
  ⟨3481182,3775165⟩,
  ⟨3481148,3775135⟩,
  ⟨3481113,3775104⟩,
  ⟨3481078,3775073⟩,
  ⟨3481043,3775043⟩,
  ⟨3481009,3775012⟩,
  ⟨3480974,3774982⟩,
  ⟨3480939,3774951⟩,
  ⟨3480904,3774920⟩,
  ⟨3480870,3774890⟩,
  ⟨3480835,3774859⟩,
  ⟨3480800,3774828⟩,
  ⟨3480765,3774798⟩,
  ⟨3480731,3774767⟩,
  ⟨3480696,3774737⟩,
  ⟨3480661,3774706⟩
]

theorem screenB546400Block16256_16288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16256 screenB546400Boundary16288 screenB546400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16256 screenB546400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16288_16320 : List CellEndpoint := [
  ⟨3480627,3774675⟩,
  ⟨3480592,3774645⟩,
  ⟨3480557,3774614⟩,
  ⟨3480522,3774583⟩,
  ⟨3480488,3774553⟩,
  ⟨3480453,3774522⟩,
  ⟨3480418,3774492⟩,
  ⟨3480383,3774461⟩,
  ⟨3480349,3774430⟩,
  ⟨3480314,3774400⟩,
  ⟨3480279,3774369⟩,
  ⟨3480245,3774339⟩,
  ⟨3480210,3774308⟩,
  ⟨3480175,3774278⟩,
  ⟨3480141,3774247⟩,
  ⟨3480106,3774216⟩,
  ⟨3480071,3774186⟩,
  ⟨3480036,3774155⟩,
  ⟨3480002,3774125⟩,
  ⟨3479967,3774094⟩,
  ⟨3479932,3774063⟩,
  ⟨3479898,3774033⟩,
  ⟨3479863,3774002⟩,
  ⟨3479828,3773972⟩,
  ⟨3479794,3773941⟩,
  ⟨3479759,3773911⟩,
  ⟨3479724,3773880⟩,
  ⟨3479689,3773849⟩,
  ⟨3479655,3773819⟩,
  ⟨3479620,3773788⟩,
  ⟨3479585,3773758⟩,
  ⟨3479551,3773727⟩
]

theorem screenB546400Block16288_16320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16288 screenB546400Boundary16320 screenB546400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16288 screenB546400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16320_16352 : List CellEndpoint := [
  ⟨3479516,3773697⟩,
  ⟨3479481,3773666⟩,
  ⟨3479447,3773635⟩,
  ⟨3479412,3773605⟩,
  ⟨3479377,3773574⟩,
  ⟨3479343,3773544⟩,
  ⟨3479308,3773513⟩,
  ⟨3479273,3773483⟩,
  ⟨3479239,3773452⟩,
  ⟨3479204,3773422⟩,
  ⟨3479169,3773391⟩,
  ⟨3479135,3773361⟩,
  ⟨3479100,3773330⟩,
  ⟨3479066,3773299⟩,
  ⟨3479031,3773269⟩,
  ⟨3478996,3773238⟩,
  ⟨3478962,3773208⟩,
  ⟨3478927,3773177⟩,
  ⟨3478892,3773147⟩,
  ⟨3478858,3773116⟩,
  ⟨3478823,3773086⟩,
  ⟨3478788,3773055⟩,
  ⟨3478754,3773025⟩,
  ⟨3478719,3772994⟩,
  ⟨3478684,3772964⟩,
  ⟨3478650,3772933⟩,
  ⟨3478615,3772903⟩,
  ⟨3478581,3772872⟩,
  ⟨3478546,3772842⟩,
  ⟨3478511,3772811⟩,
  ⟨3478477,3772781⟩,
  ⟨3478442,3772750⟩
]

theorem screenB546400Block16320_16352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16320 screenB546400Boundary16352 screenB546400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16320 screenB546400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows16352_16384 : List CellEndpoint := [
  ⟨3478407,3772720⟩,
  ⟨3478373,3772689⟩,
  ⟨3478338,3772659⟩,
  ⟨3478304,3772628⟩,
  ⟨3478269,3772598⟩,
  ⟨3478234,3772567⟩,
  ⟨3478200,3772537⟩,
  ⟨3478165,3772506⟩,
  ⟨3478131,3772476⟩,
  ⟨3478096,3772445⟩,
  ⟨3478061,3772415⟩,
  ⟨3478027,3772384⟩,
  ⟨3477992,3772354⟩,
  ⟨3477958,3772323⟩,
  ⟨3477923,3772293⟩,
  ⟨3477888,3772262⟩,
  ⟨3477854,3772232⟩,
  ⟨3477819,3772201⟩,
  ⟨3477785,3772171⟩,
  ⟨3477750,3772140⟩,
  ⟨3477715,3772110⟩,
  ⟨3477681,3772079⟩,
  ⟨3477646,3772049⟩,
  ⟨3477612,3772018⟩,
  ⟨3477577,3771988⟩,
  ⟨3477542,3771957⟩,
  ⟨3477508,3771927⟩,
  ⟨3477473,3771897⟩,
  ⟨3477439,3771866⟩,
  ⟨3477404,3771836⟩,
  ⟨3477370,3771805⟩,
  ⟨3477335,3771775⟩
]

theorem screenB546400Block16352_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16352 screenB546400Boundary16384 screenB546400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 16352 screenB546400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15360_15424 : List CellEndpoint := screenB546400Rows15360_15392++screenB546400Rows15392_15424
theorem screenB546400Block15360_15424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary15424 screenB546400Rows15360_15424 :=
  screenB546400Block15360_15392.append screenB546400Block15392_15424

def screenB546400Rows15424_15488 : List CellEndpoint := screenB546400Rows15424_15456++screenB546400Rows15456_15488
theorem screenB546400Block15424_15488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15424 screenB546400Boundary15488 screenB546400Rows15424_15488 :=
  screenB546400Block15424_15456.append screenB546400Block15456_15488

def screenB546400Rows15360_15488 : List CellEndpoint := screenB546400Rows15360_15424++screenB546400Rows15424_15488
theorem screenB546400Block15360_15488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary15488 screenB546400Rows15360_15488 :=
  screenB546400Block15360_15424.append screenB546400Block15424_15488

def screenB546400Rows15488_15552 : List CellEndpoint := screenB546400Rows15488_15520++screenB546400Rows15520_15552
theorem screenB546400Block15488_15552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15488 screenB546400Boundary15552 screenB546400Rows15488_15552 :=
  screenB546400Block15488_15520.append screenB546400Block15520_15552

def screenB546400Rows15552_15616 : List CellEndpoint := screenB546400Rows15552_15584++screenB546400Rows15584_15616
theorem screenB546400Block15552_15616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15552 screenB546400Boundary15616 screenB546400Rows15552_15616 :=
  screenB546400Block15552_15584.append screenB546400Block15584_15616

def screenB546400Rows15488_15616 : List CellEndpoint := screenB546400Rows15488_15552++screenB546400Rows15552_15616
theorem screenB546400Block15488_15616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15488 screenB546400Boundary15616 screenB546400Rows15488_15616 :=
  screenB546400Block15488_15552.append screenB546400Block15552_15616

def screenB546400Rows15360_15616 : List CellEndpoint := screenB546400Rows15360_15488++screenB546400Rows15488_15616
theorem screenB546400Block15360_15616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary15616 screenB546400Rows15360_15616 :=
  screenB546400Block15360_15488.append screenB546400Block15488_15616

def screenB546400Rows15616_15680 : List CellEndpoint := screenB546400Rows15616_15648++screenB546400Rows15648_15680
theorem screenB546400Block15616_15680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15616 screenB546400Boundary15680 screenB546400Rows15616_15680 :=
  screenB546400Block15616_15648.append screenB546400Block15648_15680

def screenB546400Rows15680_15744 : List CellEndpoint := screenB546400Rows15680_15712++screenB546400Rows15712_15744
theorem screenB546400Block15680_15744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15680 screenB546400Boundary15744 screenB546400Rows15680_15744 :=
  screenB546400Block15680_15712.append screenB546400Block15712_15744

def screenB546400Rows15616_15744 : List CellEndpoint := screenB546400Rows15616_15680++screenB546400Rows15680_15744
theorem screenB546400Block15616_15744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15616 screenB546400Boundary15744 screenB546400Rows15616_15744 :=
  screenB546400Block15616_15680.append screenB546400Block15680_15744

def screenB546400Rows15744_15808 : List CellEndpoint := screenB546400Rows15744_15776++screenB546400Rows15776_15808
theorem screenB546400Block15744_15808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15744 screenB546400Boundary15808 screenB546400Rows15744_15808 :=
  screenB546400Block15744_15776.append screenB546400Block15776_15808

def screenB546400Rows15808_15872 : List CellEndpoint := screenB546400Rows15808_15840++screenB546400Rows15840_15872
theorem screenB546400Block15808_15872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15808 screenB546400Boundary15872 screenB546400Rows15808_15872 :=
  screenB546400Block15808_15840.append screenB546400Block15840_15872

def screenB546400Rows15744_15872 : List CellEndpoint := screenB546400Rows15744_15808++screenB546400Rows15808_15872
theorem screenB546400Block15744_15872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15744 screenB546400Boundary15872 screenB546400Rows15744_15872 :=
  screenB546400Block15744_15808.append screenB546400Block15808_15872

def screenB546400Rows15616_15872 : List CellEndpoint := screenB546400Rows15616_15744++screenB546400Rows15744_15872
theorem screenB546400Block15616_15872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15616 screenB546400Boundary15872 screenB546400Rows15616_15872 :=
  screenB546400Block15616_15744.append screenB546400Block15744_15872

def screenB546400Rows15360_15872 : List CellEndpoint := screenB546400Rows15360_15616++screenB546400Rows15616_15872
theorem screenB546400Block15360_15872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary15872 screenB546400Rows15360_15872 :=
  screenB546400Block15360_15616.append screenB546400Block15616_15872

def screenB546400Rows15872_15936 : List CellEndpoint := screenB546400Rows15872_15904++screenB546400Rows15904_15936
theorem screenB546400Block15872_15936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15872 screenB546400Boundary15936 screenB546400Rows15872_15936 :=
  screenB546400Block15872_15904.append screenB546400Block15904_15936

def screenB546400Rows15936_16000 : List CellEndpoint := screenB546400Rows15936_15968++screenB546400Rows15968_16000
theorem screenB546400Block15936_16000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15936 screenB546400Boundary16000 screenB546400Rows15936_16000 :=
  screenB546400Block15936_15968.append screenB546400Block15968_16000

def screenB546400Rows15872_16000 : List CellEndpoint := screenB546400Rows15872_15936++screenB546400Rows15936_16000
theorem screenB546400Block15872_16000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15872 screenB546400Boundary16000 screenB546400Rows15872_16000 :=
  screenB546400Block15872_15936.append screenB546400Block15936_16000

def screenB546400Rows16000_16064 : List CellEndpoint := screenB546400Rows16000_16032++screenB546400Rows16032_16064
theorem screenB546400Block16000_16064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16000 screenB546400Boundary16064 screenB546400Rows16000_16064 :=
  screenB546400Block16000_16032.append screenB546400Block16032_16064

def screenB546400Rows16064_16128 : List CellEndpoint := screenB546400Rows16064_16096++screenB546400Rows16096_16128
theorem screenB546400Block16064_16128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16064 screenB546400Boundary16128 screenB546400Rows16064_16128 :=
  screenB546400Block16064_16096.append screenB546400Block16096_16128

def screenB546400Rows16000_16128 : List CellEndpoint := screenB546400Rows16000_16064++screenB546400Rows16064_16128
theorem screenB546400Block16000_16128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16000 screenB546400Boundary16128 screenB546400Rows16000_16128 :=
  screenB546400Block16000_16064.append screenB546400Block16064_16128

def screenB546400Rows15872_16128 : List CellEndpoint := screenB546400Rows15872_16000++screenB546400Rows16000_16128
theorem screenB546400Block15872_16128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15872 screenB546400Boundary16128 screenB546400Rows15872_16128 :=
  screenB546400Block15872_16000.append screenB546400Block16000_16128

def screenB546400Rows16128_16192 : List CellEndpoint := screenB546400Rows16128_16160++screenB546400Rows16160_16192
theorem screenB546400Block16128_16192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16128 screenB546400Boundary16192 screenB546400Rows16128_16192 :=
  screenB546400Block16128_16160.append screenB546400Block16160_16192

def screenB546400Rows16192_16256 : List CellEndpoint := screenB546400Rows16192_16224++screenB546400Rows16224_16256
theorem screenB546400Block16192_16256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16192 screenB546400Boundary16256 screenB546400Rows16192_16256 :=
  screenB546400Block16192_16224.append screenB546400Block16224_16256

def screenB546400Rows16128_16256 : List CellEndpoint := screenB546400Rows16128_16192++screenB546400Rows16192_16256
theorem screenB546400Block16128_16256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16128 screenB546400Boundary16256 screenB546400Rows16128_16256 :=
  screenB546400Block16128_16192.append screenB546400Block16192_16256

def screenB546400Rows16256_16320 : List CellEndpoint := screenB546400Rows16256_16288++screenB546400Rows16288_16320
theorem screenB546400Block16256_16320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16256 screenB546400Boundary16320 screenB546400Rows16256_16320 :=
  screenB546400Block16256_16288.append screenB546400Block16288_16320

def screenB546400Rows16320_16384 : List CellEndpoint := screenB546400Rows16320_16352++screenB546400Rows16352_16384
theorem screenB546400Block16320_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16320 screenB546400Boundary16384 screenB546400Rows16320_16384 :=
  screenB546400Block16320_16352.append screenB546400Block16352_16384

def screenB546400Rows16256_16384 : List CellEndpoint := screenB546400Rows16256_16320++screenB546400Rows16320_16384
theorem screenB546400Block16256_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16256 screenB546400Boundary16384 screenB546400Rows16256_16384 :=
  screenB546400Block16256_16320.append screenB546400Block16320_16384

def screenB546400Rows16128_16384 : List CellEndpoint := screenB546400Rows16128_16256++screenB546400Rows16256_16384
theorem screenB546400Block16128_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary16128 screenB546400Boundary16384 screenB546400Rows16128_16384 :=
  screenB546400Block16128_16256.append screenB546400Block16256_16384

def screenB546400Rows15872_16384 : List CellEndpoint := screenB546400Rows15872_16128++screenB546400Rows16128_16384
theorem screenB546400Block15872_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15872 screenB546400Boundary16384 screenB546400Rows15872_16384 :=
  screenB546400Block15872_16128.append screenB546400Block16128_16384

def screenB546400Rows15360_16384 : List CellEndpoint := screenB546400Rows15360_15872++screenB546400Rows15872_16384
theorem screenB546400Block15360_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15360 screenB546400Boundary16384 screenB546400Rows15360_16384 :=
  screenB546400Block15360_15872.append screenB546400Block15872_16384

end V8.RealModel.ScreenGrid
