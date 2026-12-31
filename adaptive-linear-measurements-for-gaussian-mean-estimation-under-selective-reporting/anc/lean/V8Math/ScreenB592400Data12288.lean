import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows12288_12320 : List CellEndpoint := [
  ⟨3656674,3932570⟩,
  ⟨3656631,3932531⟩,
  ⟨3656589,3932492⟩,
  ⟨3656546,3932453⟩,
  ⟨3656503,3932414⟩,
  ⟨3656460,3932374⟩,
  ⟨3656417,3932335⟩,
  ⟨3656374,3932296⟩,
  ⟨3656331,3932257⟩,
  ⟨3656288,3932218⟩,
  ⟨3656246,3932179⟩,
  ⟨3656203,3932140⟩,
  ⟨3656160,3932101⟩,
  ⟨3656117,3932062⟩,
  ⟨3656074,3932023⟩,
  ⟨3656031,3931984⟩,
  ⟨3655988,3931945⟩,
  ⟨3655946,3931905⟩,
  ⟨3655903,3931866⟩,
  ⟨3655860,3931827⟩,
  ⟨3655817,3931788⟩,
  ⟨3655774,3931749⟩,
  ⟨3655731,3931710⟩,
  ⟨3655689,3931671⟩,
  ⟨3655646,3931632⟩,
  ⟨3655603,3931593⟩,
  ⟨3655560,3931554⟩,
  ⟨3655517,3931515⟩,
  ⟨3655474,3931476⟩,
  ⟨3655432,3931437⟩,
  ⟨3655389,3931398⟩,
  ⟨3655346,3931359⟩
]

theorem screenB592400Block12288_12320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary12320 screenB592400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12288 screenB592400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12320_12352 : List CellEndpoint := [
  ⟨3655303,3931320⟩,
  ⟨3655260,3931281⟩,
  ⟨3655218,3931242⟩,
  ⟨3655175,3931203⟩,
  ⟨3655132,3931164⟩,
  ⟨3655089,3931125⟩,
  ⟨3655047,3931086⟩,
  ⟨3655004,3931047⟩,
  ⟨3654961,3931008⟩,
  ⟨3654918,3930969⟩,
  ⟨3654875,3930930⟩,
  ⟨3654833,3930891⟩,
  ⟨3654790,3930852⟩,
  ⟨3654747,3930813⟩,
  ⟨3654704,3930774⟩,
  ⟨3654662,3930735⟩,
  ⟨3654619,3930696⟩,
  ⟨3654576,3930657⟩,
  ⟨3654533,3930618⟩,
  ⟨3654491,3930579⟩,
  ⟨3654448,3930540⟩,
  ⟨3654405,3930501⟩,
  ⟨3654362,3930462⟩,
  ⟨3654320,3930423⟩,
  ⟨3654277,3930384⟩,
  ⟨3654234,3930345⟩,
  ⟨3654191,3930306⟩,
  ⟨3654149,3930267⟩,
  ⟨3654106,3930228⟩,
  ⟨3654063,3930189⟩,
  ⟨3654021,3930150⟩,
  ⟨3653978,3930112⟩
]

theorem screenB592400Block12320_12352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12320 screenB592400Boundary12352 screenB592400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12320 screenB592400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12352_12384 : List CellEndpoint := [
  ⟨3653935,3930073⟩,
  ⟨3653892,3930034⟩,
  ⟨3653850,3929995⟩,
  ⟨3653807,3929956⟩,
  ⟨3653764,3929917⟩,
  ⟨3653722,3929878⟩,
  ⟨3653679,3929839⟩,
  ⟨3653636,3929800⟩,
  ⟨3653594,3929761⟩,
  ⟨3653551,3929722⟩,
  ⟨3653508,3929683⟩,
  ⟨3653465,3929644⟩,
  ⟨3653423,3929606⟩,
  ⟨3653380,3929567⟩,
  ⟨3653337,3929528⟩,
  ⟨3653295,3929489⟩,
  ⟨3653252,3929450⟩,
  ⟨3653209,3929411⟩,
  ⟨3653167,3929372⟩,
  ⟨3653124,3929333⟩,
  ⟨3653081,3929294⟩,
  ⟨3653039,3929256⟩,
  ⟨3652996,3929217⟩,
  ⟨3652953,3929178⟩,
  ⟨3652911,3929139⟩,
  ⟨3652868,3929100⟩,
  ⟨3652825,3929061⟩,
  ⟨3652783,3929022⟩,
  ⟨3652740,3928984⟩,
  ⟨3652697,3928945⟩,
  ⟨3652655,3928906⟩,
  ⟨3652612,3928867⟩
]

theorem screenB592400Block12352_12384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12352 screenB592400Boundary12384 screenB592400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12352 screenB592400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12384_12416 : List CellEndpoint := [
  ⟨3652570,3928828⟩,
  ⟨3652527,3928789⟩,
  ⟨3652484,3928751⟩,
  ⟨3652442,3928712⟩,
  ⟨3652399,3928673⟩,
  ⟨3652356,3928634⟩,
  ⟨3652314,3928595⟩,
  ⟨3652271,3928556⟩,
  ⟨3652229,3928518⟩,
  ⟨3652186,3928479⟩,
  ⟨3652143,3928440⟩,
  ⟨3652101,3928401⟩,
  ⟨3652058,3928362⟩,
  ⟨3652016,3928323⟩,
  ⟨3651973,3928285⟩,
  ⟨3651930,3928246⟩,
  ⟨3651888,3928207⟩,
  ⟨3651845,3928168⟩,
  ⟨3651803,3928129⟩,
  ⟨3651760,3928091⟩,
  ⟨3651717,3928052⟩,
  ⟨3651675,3928013⟩,
  ⟨3651632,3927974⟩,
  ⟨3651590,3927936⟩,
  ⟨3651547,3927897⟩,
  ⟨3651505,3927858⟩,
  ⟨3651462,3927819⟩,
  ⟨3651420,3927780⟩,
  ⟨3651377,3927742⟩,
  ⟨3651334,3927703⟩,
  ⟨3651292,3927664⟩,
  ⟨3651249,3927625⟩
]

theorem screenB592400Block12384_12416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12384 screenB592400Boundary12416 screenB592400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12384 screenB592400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12416_12448 : List CellEndpoint := [
  ⟨3651207,3927587⟩,
  ⟨3651164,3927548⟩,
  ⟨3651122,3927509⟩,
  ⟨3651079,3927470⟩,
  ⟨3651037,3927432⟩,
  ⟨3650994,3927393⟩,
  ⟨3650952,3927354⟩,
  ⟨3650909,3927315⟩,
  ⟨3650867,3927277⟩,
  ⟨3650824,3927238⟩,
  ⟨3650781,3927199⟩,
  ⟨3650739,3927161⟩,
  ⟨3650696,3927122⟩,
  ⟨3650654,3927083⟩,
  ⟨3650611,3927044⟩,
  ⟨3650569,3927006⟩,
  ⟨3650526,3926967⟩,
  ⟨3650484,3926928⟩,
  ⟨3650441,3926890⟩,
  ⟨3650399,3926851⟩,
  ⟨3650356,3926812⟩,
  ⟨3650314,3926773⟩,
  ⟨3650271,3926735⟩,
  ⟨3650229,3926696⟩,
  ⟨3650187,3926657⟩,
  ⟨3650144,3926619⟩,
  ⟨3650102,3926580⟩,
  ⟨3650059,3926541⟩,
  ⟨3650017,3926503⟩,
  ⟨3649974,3926464⟩,
  ⟨3649932,3926425⟩,
  ⟨3649889,3926387⟩
]

theorem screenB592400Block12416_12448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12416 screenB592400Boundary12448 screenB592400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12416 screenB592400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12448_12480 : List CellEndpoint := [
  ⟨3649847,3926348⟩,
  ⟨3649804,3926309⟩,
  ⟨3649762,3926271⟩,
  ⟨3649719,3926232⟩,
  ⟨3649677,3926193⟩,
  ⟨3649635,3926155⟩,
  ⟨3649592,3926116⟩,
  ⟨3649550,3926077⟩,
  ⟨3649507,3926039⟩,
  ⟨3649465,3926000⟩,
  ⟨3649422,3925961⟩,
  ⟨3649380,3925923⟩,
  ⟨3649338,3925884⟩,
  ⟨3649295,3925846⟩,
  ⟨3649253,3925807⟩,
  ⟨3649210,3925768⟩,
  ⟨3649168,3925730⟩,
  ⟨3649125,3925691⟩,
  ⟨3649083,3925652⟩,
  ⟨3649041,3925614⟩,
  ⟨3648998,3925575⟩,
  ⟨3648956,3925537⟩,
  ⟨3648913,3925498⟩,
  ⟨3648871,3925459⟩,
  ⟨3648829,3925421⟩,
  ⟨3648786,3925382⟩,
  ⟨3648744,3925344⟩,
  ⟨3648702,3925305⟩,
  ⟨3648659,3925266⟩,
  ⟨3648617,3925228⟩,
  ⟨3648574,3925189⟩,
  ⟨3648532,3925151⟩
]

theorem screenB592400Block12448_12480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12448 screenB592400Boundary12480 screenB592400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12448 screenB592400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12480_12512 : List CellEndpoint := [
  ⟨3648490,3925112⟩,
  ⟨3648447,3925074⟩,
  ⟨3648405,3925035⟩,
  ⟨3648363,3924996⟩,
  ⟨3648320,3924958⟩,
  ⟨3648278,3924919⟩,
  ⟨3648236,3924881⟩,
  ⟨3648193,3924842⟩,
  ⟨3648151,3924804⟩,
  ⟨3648109,3924765⟩,
  ⟨3648066,3924726⟩,
  ⟨3648024,3924688⟩,
  ⟨3647982,3924649⟩,
  ⟨3647939,3924611⟩,
  ⟨3647897,3924572⟩,
  ⟨3647855,3924534⟩,
  ⟨3647812,3924495⟩,
  ⟨3647770,3924457⟩,
  ⟨3647728,3924418⟩,
  ⟨3647685,3924380⟩,
  ⟨3647643,3924341⟩,
  ⟨3647601,3924303⟩,
  ⟨3647558,3924264⟩,
  ⟨3647516,3924226⟩,
  ⟨3647474,3924187⟩,
  ⟨3647431,3924149⟩,
  ⟨3647389,3924110⟩,
  ⟨3647347,3924072⟩,
  ⟨3647305,3924033⟩,
  ⟨3647262,3923995⟩,
  ⟨3647220,3923956⟩,
  ⟨3647178,3923918⟩
]

theorem screenB592400Block12480_12512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12480 screenB592400Boundary12512 screenB592400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12480 screenB592400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12512_12544 : List CellEndpoint := [
  ⟨3647135,3923879⟩,
  ⟨3647093,3923841⟩,
  ⟨3647051,3923802⟩,
  ⟨3647009,3923764⟩,
  ⟨3646966,3923725⟩,
  ⟨3646924,3923687⟩,
  ⟨3646882,3923648⟩,
  ⟨3646840,3923610⟩,
  ⟨3646797,3923571⟩,
  ⟨3646755,3923533⟩,
  ⟨3646713,3923494⟩,
  ⟨3646671,3923456⟩,
  ⟨3646628,3923417⟩,
  ⟨3646586,3923379⟩,
  ⟨3646544,3923341⟩,
  ⟨3646502,3923302⟩,
  ⟨3646459,3923264⟩,
  ⟨3646417,3923225⟩,
  ⟨3646375,3923187⟩,
  ⟨3646333,3923148⟩,
  ⟨3646290,3923110⟩,
  ⟨3646248,3923071⟩,
  ⟨3646206,3923033⟩,
  ⟨3646164,3922995⟩,
  ⟨3646121,3922956⟩,
  ⟨3646079,3922918⟩,
  ⟨3646037,3922879⟩,
  ⟨3645995,3922841⟩,
  ⟨3645953,3922802⟩,
  ⟨3645910,3922764⟩,
  ⟨3645868,3922726⟩,
  ⟨3645826,3922687⟩
]

theorem screenB592400Block12512_12544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12512 screenB592400Boundary12544 screenB592400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12512 screenB592400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12544_12576 : List CellEndpoint := [
  ⟨3645784,3922649⟩,
  ⟨3645742,3922610⟩,
  ⟨3645699,3922572⟩,
  ⟨3645657,3922534⟩,
  ⟨3645615,3922495⟩,
  ⟨3645573,3922457⟩,
  ⟨3645531,3922418⟩,
  ⟨3645488,3922380⟩,
  ⟨3645446,3922342⟩,
  ⟨3645404,3922303⟩,
  ⟨3645362,3922265⟩,
  ⟨3645320,3922227⟩,
  ⟨3645278,3922188⟩,
  ⟨3645235,3922150⟩,
  ⟨3645193,3922111⟩,
  ⟨3645151,3922073⟩,
  ⟨3645109,3922035⟩,
  ⟨3645067,3921996⟩,
  ⟨3645025,3921958⟩,
  ⟨3644982,3921920⟩,
  ⟨3644940,3921881⟩,
  ⟨3644898,3921843⟩,
  ⟨3644856,3921805⟩,
  ⟨3644814,3921766⟩,
  ⟨3644772,3921728⟩,
  ⟨3644730,3921690⟩,
  ⟨3644687,3921651⟩,
  ⟨3644645,3921613⟩,
  ⟨3644603,3921575⟩,
  ⟨3644561,3921536⟩,
  ⟨3644519,3921498⟩,
  ⟨3644477,3921460⟩
]

theorem screenB592400Block12544_12576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12544 screenB592400Boundary12576 screenB592400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12544 screenB592400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12576_12608 : List CellEndpoint := [
  ⟨3644435,3921421⟩,
  ⟨3644393,3921383⟩,
  ⟨3644351,3921345⟩,
  ⟨3644308,3921306⟩,
  ⟨3644266,3921268⟩,
  ⟨3644224,3921230⟩,
  ⟨3644182,3921192⟩,
  ⟨3644140,3921153⟩,
  ⟨3644098,3921115⟩,
  ⟨3644056,3921077⟩,
  ⟨3644014,3921038⟩,
  ⟨3643972,3921000⟩,
  ⟨3643930,3920962⟩,
  ⟨3643887,3920924⟩,
  ⟨3643845,3920885⟩,
  ⟨3643803,3920847⟩,
  ⟨3643761,3920809⟩,
  ⟨3643719,3920770⟩,
  ⟨3643677,3920732⟩,
  ⟨3643635,3920694⟩,
  ⟨3643593,3920656⟩,
  ⟨3643551,3920617⟩,
  ⟨3643509,3920579⟩,
  ⟨3643467,3920541⟩,
  ⟨3643425,3920503⟩,
  ⟨3643383,3920464⟩,
  ⟨3643341,3920426⟩,
  ⟨3643299,3920388⟩,
  ⟨3643257,3920350⟩,
  ⟨3643215,3920311⟩,
  ⟨3643173,3920273⟩,
  ⟨3643131,3920235⟩
]

theorem screenB592400Block12576_12608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12576 screenB592400Boundary12608 screenB592400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12576 screenB592400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12608_12640 : List CellEndpoint := [
  ⟨3643089,3920197⟩,
  ⟨3643047,3920158⟩,
  ⟨3643005,3920120⟩,
  ⟨3642963,3920082⟩,
  ⟨3642921,3920044⟩,
  ⟨3642878,3920006⟩,
  ⟨3642836,3919967⟩,
  ⟨3642794,3919929⟩,
  ⟨3642752,3919891⟩,
  ⟨3642710,3919853⟩,
  ⟨3642668,3919815⟩,
  ⟨3642626,3919776⟩,
  ⟨3642584,3919738⟩,
  ⟨3642542,3919700⟩,
  ⟨3642501,3919662⟩,
  ⟨3642459,3919624⟩,
  ⟨3642417,3919585⟩,
  ⟨3642375,3919547⟩,
  ⟨3642333,3919509⟩,
  ⟨3642291,3919471⟩,
  ⟨3642249,3919433⟩,
  ⟨3642207,3919395⟩,
  ⟨3642165,3919356⟩,
  ⟨3642123,3919318⟩,
  ⟨3642081,3919280⟩,
  ⟨3642039,3919242⟩,
  ⟨3641997,3919204⟩,
  ⟨3641955,3919166⟩,
  ⟨3641913,3919127⟩,
  ⟨3641871,3919089⟩,
  ⟨3641829,3919051⟩,
  ⟨3641787,3919013⟩
]

theorem screenB592400Block12608_12640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12608 screenB592400Boundary12640 screenB592400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12608 screenB592400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12640_12672 : List CellEndpoint := [
  ⟨3641745,3918975⟩,
  ⟨3641703,3918937⟩,
  ⟨3641661,3918899⟩,
  ⟨3641619,3918860⟩,
  ⟨3641577,3918822⟩,
  ⟨3641536,3918784⟩,
  ⟨3641494,3918746⟩,
  ⟨3641452,3918708⟩,
  ⟨3641410,3918670⟩,
  ⟨3641368,3918632⟩,
  ⟨3641326,3918594⟩,
  ⟨3641284,3918555⟩,
  ⟨3641242,3918517⟩,
  ⟨3641200,3918479⟩,
  ⟨3641158,3918441⟩,
  ⟨3641116,3918403⟩,
  ⟨3641074,3918365⟩,
  ⟨3641033,3918327⟩,
  ⟨3640991,3918289⟩,
  ⟨3640949,3918251⟩,
  ⟨3640907,3918213⟩,
  ⟨3640865,3918174⟩,
  ⟨3640823,3918136⟩,
  ⟨3640781,3918098⟩,
  ⟨3640739,3918060⟩,
  ⟨3640697,3918022⟩,
  ⟨3640656,3917984⟩,
  ⟨3640614,3917946⟩,
  ⟨3640572,3917908⟩,
  ⟨3640530,3917870⟩,
  ⟨3640488,3917832⟩,
  ⟨3640446,3917794⟩
]

theorem screenB592400Block12640_12672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12640 screenB592400Boundary12672 screenB592400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12640 screenB592400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12672_12704 : List CellEndpoint := [
  ⟨3640404,3917756⟩,
  ⟨3640363,3917718⟩,
  ⟨3640321,3917680⟩,
  ⟨3640279,3917641⟩,
  ⟨3640237,3917603⟩,
  ⟨3640195,3917565⟩,
  ⟨3640153,3917527⟩,
  ⟨3640111,3917489⟩,
  ⟨3640070,3917451⟩,
  ⟨3640028,3917413⟩,
  ⟨3639986,3917375⟩,
  ⟨3639944,3917337⟩,
  ⟨3639902,3917299⟩,
  ⟨3639860,3917261⟩,
  ⟨3639819,3917223⟩,
  ⟨3639777,3917185⟩,
  ⟨3639735,3917147⟩,
  ⟨3639693,3917109⟩,
  ⟨3639651,3917071⟩,
  ⟨3639610,3917033⟩,
  ⟨3639568,3916995⟩,
  ⟨3639526,3916957⟩,
  ⟨3639484,3916919⟩,
  ⟨3639442,3916881⟩,
  ⟨3639401,3916843⟩,
  ⟨3639359,3916805⟩,
  ⟨3639317,3916767⟩,
  ⟨3639275,3916729⟩,
  ⟨3639233,3916691⟩,
  ⟨3639192,3916653⟩,
  ⟨3639150,3916615⟩,
  ⟨3639108,3916577⟩
]

theorem screenB592400Block12672_12704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12672 screenB592400Boundary12704 screenB592400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12672 screenB592400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12704_12736 : List CellEndpoint := [
  ⟨3639066,3916539⟩,
  ⟨3639024,3916501⟩,
  ⟨3638983,3916463⟩,
  ⟨3638941,3916425⟩,
  ⟨3638899,3916387⟩,
  ⟨3638857,3916349⟩,
  ⟨3638816,3916311⟩,
  ⟨3638774,3916273⟩,
  ⟨3638732,3916236⟩,
  ⟨3638690,3916198⟩,
  ⟨3638649,3916160⟩,
  ⟨3638607,3916122⟩,
  ⟨3638565,3916084⟩,
  ⟨3638523,3916046⟩,
  ⟨3638482,3916008⟩,
  ⟨3638440,3915970⟩,
  ⟨3638398,3915932⟩,
  ⟨3638356,3915894⟩,
  ⟨3638315,3915856⟩,
  ⟨3638273,3915818⟩,
  ⟨3638231,3915780⟩,
  ⟨3638190,3915742⟩,
  ⟨3638148,3915705⟩,
  ⟨3638106,3915667⟩,
  ⟨3638064,3915629⟩,
  ⟨3638023,3915591⟩,
  ⟨3637981,3915553⟩,
  ⟨3637939,3915515⟩,
  ⟨3637898,3915477⟩,
  ⟨3637856,3915439⟩,
  ⟨3637814,3915401⟩,
  ⟨3637772,3915363⟩
]

theorem screenB592400Block12704_12736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12704 screenB592400Boundary12736 screenB592400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12704 screenB592400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12736_12768 : List CellEndpoint := [
  ⟨3637731,3915326⟩,
  ⟨3637689,3915288⟩,
  ⟨3637647,3915250⟩,
  ⟨3637606,3915212⟩,
  ⟨3637564,3915174⟩,
  ⟨3637522,3915136⟩,
  ⟨3637481,3915098⟩,
  ⟨3637439,3915060⟩,
  ⟨3637397,3915023⟩,
  ⟨3637356,3914985⟩,
  ⟨3637314,3914947⟩,
  ⟨3637272,3914909⟩,
  ⟨3637231,3914871⟩,
  ⟨3637189,3914833⟩,
  ⟨3637147,3914795⟩,
  ⟨3637106,3914758⟩,
  ⟨3637064,3914720⟩,
  ⟨3637022,3914682⟩,
  ⟨3636981,3914644⟩,
  ⟨3636939,3914606⟩,
  ⟨3636897,3914568⟩,
  ⟨3636856,3914530⟩,
  ⟨3636814,3914493⟩,
  ⟨3636773,3914455⟩,
  ⟨3636731,3914417⟩,
  ⟨3636689,3914379⟩,
  ⟨3636648,3914341⟩,
  ⟨3636606,3914304⟩,
  ⟨3636564,3914266⟩,
  ⟨3636523,3914228⟩,
  ⟨3636481,3914190⟩,
  ⟨3636440,3914152⟩
]

theorem screenB592400Block12736_12768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12736 screenB592400Boundary12768 screenB592400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12736 screenB592400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12768_12800 : List CellEndpoint := [
  ⟨3636398,3914115⟩,
  ⟨3636356,3914077⟩,
  ⟨3636315,3914039⟩,
  ⟨3636273,3914001⟩,
  ⟨3636232,3913963⟩,
  ⟨3636190,3913926⟩,
  ⟨3636148,3913888⟩,
  ⟨3636107,3913850⟩,
  ⟨3636065,3913812⟩,
  ⟨3636024,3913774⟩,
  ⟨3635982,3913737⟩,
  ⟨3635940,3913699⟩,
  ⟨3635899,3913661⟩,
  ⟨3635857,3913623⟩,
  ⟨3635816,3913586⟩,
  ⟨3635774,3913548⟩,
  ⟨3635733,3913510⟩,
  ⟨3635691,3913472⟩,
  ⟨3635649,3913435⟩,
  ⟨3635608,3913397⟩,
  ⟨3635566,3913359⟩,
  ⟨3635525,3913321⟩,
  ⟨3635483,3913284⟩,
  ⟨3635442,3913246⟩,
  ⟨3635400,3913208⟩,
  ⟨3635359,3913170⟩,
  ⟨3635317,3913133⟩,
  ⟨3635276,3913095⟩,
  ⟨3635234,3913057⟩,
  ⟨3635192,3913019⟩,
  ⟨3635151,3912982⟩,
  ⟨3635109,3912944⟩
]

theorem screenB592400Block12768_12800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12768 screenB592400Boundary12800 screenB592400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12768 screenB592400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12800_12832 : List CellEndpoint := [
  ⟨3635068,3912906⟩,
  ⟨3635026,3912869⟩,
  ⟨3634985,3912831⟩,
  ⟨3634943,3912793⟩,
  ⟨3634902,3912755⟩,
  ⟨3634860,3912718⟩,
  ⟨3634819,3912680⟩,
  ⟨3634777,3912642⟩,
  ⟨3634736,3912605⟩,
  ⟨3634694,3912567⟩,
  ⟨3634653,3912529⟩,
  ⟨3634611,3912491⟩,
  ⟨3634570,3912454⟩,
  ⟨3634528,3912416⟩,
  ⟨3634487,3912378⟩,
  ⟨3634445,3912341⟩,
  ⟨3634404,3912303⟩,
  ⟨3634362,3912265⟩,
  ⟨3634321,3912228⟩,
  ⟨3634279,3912190⟩,
  ⟨3634238,3912152⟩,
  ⟨3634196,3912115⟩,
  ⟨3634155,3912077⟩,
  ⟨3634113,3912039⟩,
  ⟨3634072,3912002⟩,
  ⟨3634030,3911964⟩,
  ⟨3633989,3911926⟩,
  ⟨3633948,3911889⟩,
  ⟨3633906,3911851⟩,
  ⟨3633865,3911814⟩,
  ⟨3633823,3911776⟩,
  ⟨3633782,3911738⟩
]

theorem screenB592400Block12800_12832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12800 screenB592400Boundary12832 screenB592400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12800 screenB592400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12832_12864 : List CellEndpoint := [
  ⟨3633740,3911701⟩,
  ⟨3633699,3911663⟩,
  ⟨3633657,3911625⟩,
  ⟨3633616,3911588⟩,
  ⟨3633575,3911550⟩,
  ⟨3633533,3911512⟩,
  ⟨3633492,3911475⟩,
  ⟨3633450,3911437⟩,
  ⟨3633409,3911400⟩,
  ⟨3633367,3911362⟩,
  ⟨3633326,3911324⟩,
  ⟨3633285,3911287⟩,
  ⟨3633243,3911249⟩,
  ⟨3633202,3911212⟩,
  ⟨3633160,3911174⟩,
  ⟨3633119,3911136⟩,
  ⟨3633078,3911099⟩,
  ⟨3633036,3911061⟩,
  ⟨3632995,3911024⟩,
  ⟨3632953,3910986⟩,
  ⟨3632912,3910948⟩,
  ⟨3632871,3910911⟩,
  ⟨3632829,3910873⟩,
  ⟨3632788,3910836⟩,
  ⟨3632746,3910798⟩,
  ⟨3632705,3910761⟩,
  ⟨3632664,3910723⟩,
  ⟨3632622,3910685⟩,
  ⟨3632581,3910648⟩,
  ⟨3632540,3910610⟩,
  ⟨3632498,3910573⟩,
  ⟨3632457,3910535⟩
]

theorem screenB592400Block12832_12864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12832 screenB592400Boundary12864 screenB592400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12832 screenB592400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12864_12896 : List CellEndpoint := [
  ⟨3632415,3910498⟩,
  ⟨3632374,3910460⟩,
  ⟨3632333,3910423⟩,
  ⟨3632291,3910385⟩,
  ⟨3632250,3910347⟩,
  ⟨3632209,3910310⟩,
  ⟨3632167,3910272⟩,
  ⟨3632126,3910235⟩,
  ⟨3632085,3910197⟩,
  ⟨3632043,3910160⟩,
  ⟨3632002,3910122⟩,
  ⟨3631961,3910085⟩,
  ⟨3631919,3910047⟩,
  ⟨3631878,3910010⟩,
  ⟨3631837,3909972⟩,
  ⟨3631795,3909935⟩,
  ⟨3631754,3909897⟩,
  ⟨3631713,3909860⟩,
  ⟨3631671,3909822⟩,
  ⟨3631630,3909785⟩,
  ⟨3631589,3909747⟩,
  ⟨3631547,3909710⟩,
  ⟨3631506,3909672⟩,
  ⟨3631465,3909635⟩,
  ⟨3631424,3909597⟩,
  ⟨3631382,3909560⟩,
  ⟨3631341,3909522⟩,
  ⟨3631300,3909485⟩,
  ⟨3631258,3909447⟩,
  ⟨3631217,3909410⟩,
  ⟨3631176,3909372⟩,
  ⟨3631134,3909335⟩
]

theorem screenB592400Block12864_12896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12864 screenB592400Boundary12896 screenB592400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12864 screenB592400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12896_12928 : List CellEndpoint := [
  ⟨3631093,3909297⟩,
  ⟨3631052,3909260⟩,
  ⟨3631011,3909222⟩,
  ⟨3630969,3909185⟩,
  ⟨3630928,3909148⟩,
  ⟨3630887,3909110⟩,
  ⟨3630846,3909073⟩,
  ⟨3630804,3909035⟩,
  ⟨3630763,3908998⟩,
  ⟨3630722,3908960⟩,
  ⟨3630680,3908923⟩,
  ⟨3630639,3908885⟩,
  ⟨3630598,3908848⟩,
  ⟨3630557,3908810⟩,
  ⟨3630515,3908773⟩,
  ⟨3630474,3908736⟩,
  ⟨3630433,3908698⟩,
  ⟨3630392,3908661⟩,
  ⟨3630350,3908623⟩,
  ⟨3630309,3908586⟩,
  ⟨3630268,3908549⟩,
  ⟨3630227,3908511⟩,
  ⟨3630186,3908474⟩,
  ⟨3630144,3908436⟩,
  ⟨3630103,3908399⟩,
  ⟨3630062,3908361⟩,
  ⟨3630021,3908324⟩,
  ⟨3629979,3908287⟩,
  ⟨3629938,3908249⟩,
  ⟨3629897,3908212⟩,
  ⟨3629856,3908174⟩,
  ⟨3629815,3908137⟩
]

theorem screenB592400Block12896_12928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12896 screenB592400Boundary12928 screenB592400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12896 screenB592400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12928_12960 : List CellEndpoint := [
  ⟨3629773,3908100⟩,
  ⟨3629732,3908062⟩,
  ⟨3629691,3908025⟩,
  ⟨3629650,3907988⟩,
  ⟨3629609,3907950⟩,
  ⟨3629567,3907913⟩,
  ⟨3629526,3907875⟩,
  ⟨3629485,3907838⟩,
  ⟨3629444,3907801⟩,
  ⟨3629403,3907763⟩,
  ⟨3629362,3907726⟩,
  ⟨3629320,3907689⟩,
  ⟨3629279,3907651⟩,
  ⟨3629238,3907614⟩,
  ⟨3629197,3907577⟩,
  ⟨3629156,3907539⟩,
  ⟨3629115,3907502⟩,
  ⟨3629073,3907465⟩,
  ⟨3629032,3907427⟩,
  ⟨3628991,3907390⟩,
  ⟨3628950,3907353⟩,
  ⟨3628909,3907315⟩,
  ⟨3628868,3907278⟩,
  ⟨3628826,3907241⟩,
  ⟨3628785,3907203⟩,
  ⟨3628744,3907166⟩,
  ⟨3628703,3907129⟩,
  ⟨3628662,3907091⟩,
  ⟨3628621,3907054⟩,
  ⟨3628580,3907017⟩,
  ⟨3628538,3906979⟩,
  ⟨3628497,3906942⟩
]

theorem screenB592400Block12928_12960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12928 screenB592400Boundary12960 screenB592400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12928 screenB592400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12960_12992 : List CellEndpoint := [
  ⟨3628456,3906905⟩,
  ⟨3628415,3906867⟩,
  ⟨3628374,3906830⟩,
  ⟨3628333,3906793⟩,
  ⟨3628292,3906756⟩,
  ⟨3628251,3906718⟩,
  ⟨3628210,3906681⟩,
  ⟨3628168,3906644⟩,
  ⟨3628127,3906606⟩,
  ⟨3628086,3906569⟩,
  ⟨3628045,3906532⟩,
  ⟨3628004,3906495⟩,
  ⟨3627963,3906457⟩,
  ⟨3627922,3906420⟩,
  ⟨3627881,3906383⟩,
  ⟨3627840,3906345⟩,
  ⟨3627799,3906308⟩,
  ⟨3627758,3906271⟩,
  ⟨3627716,3906234⟩,
  ⟨3627675,3906196⟩,
  ⟨3627634,3906159⟩,
  ⟨3627593,3906122⟩,
  ⟨3627552,3906085⟩,
  ⟨3627511,3906047⟩,
  ⟨3627470,3906010⟩,
  ⟨3627429,3905973⟩,
  ⟨3627388,3905936⟩,
  ⟨3627347,3905898⟩,
  ⟨3627306,3905861⟩,
  ⟨3627265,3905824⟩,
  ⟨3627224,3905787⟩,
  ⟨3627183,3905750⟩
]

theorem screenB592400Block12960_12992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12960 screenB592400Boundary12992 screenB592400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12960 screenB592400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12992_13024 : List CellEndpoint := [
  ⟨3627142,3905712⟩,
  ⟨3627101,3905675⟩,
  ⟨3627060,3905638⟩,
  ⟨3627019,3905601⟩,
  ⟨3626978,3905563⟩,
  ⟨3626937,3905526⟩,
  ⟨3626895,3905489⟩,
  ⟨3626854,3905452⟩,
  ⟨3626813,3905415⟩,
  ⟨3626772,3905377⟩,
  ⟨3626731,3905340⟩,
  ⟨3626690,3905303⟩,
  ⟨3626649,3905266⟩,
  ⟨3626608,3905229⟩,
  ⟨3626567,3905191⟩,
  ⟨3626526,3905154⟩,
  ⟨3626485,3905117⟩,
  ⟨3626444,3905080⟩,
  ⟨3626403,3905043⟩,
  ⟨3626362,3905006⟩,
  ⟨3626321,3904968⟩,
  ⟨3626280,3904931⟩,
  ⟨3626239,3904894⟩,
  ⟨3626198,3904857⟩,
  ⟨3626157,3904820⟩,
  ⟨3626116,3904783⟩,
  ⟨3626075,3904745⟩,
  ⟨3626035,3904708⟩,
  ⟨3625994,3904671⟩,
  ⟨3625953,3904634⟩,
  ⟨3625912,3904597⟩,
  ⟨3625871,3904560⟩
]

theorem screenB592400Block12992_13024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12992 screenB592400Boundary13024 screenB592400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12992 screenB592400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13024_13056 : List CellEndpoint := [
  ⟨3625830,3904523⟩,
  ⟨3625789,3904485⟩,
  ⟨3625748,3904448⟩,
  ⟨3625707,3904411⟩,
  ⟨3625666,3904374⟩,
  ⟨3625625,3904337⟩,
  ⟨3625584,3904300⟩,
  ⟨3625543,3904263⟩,
  ⟨3625502,3904225⟩,
  ⟨3625461,3904188⟩,
  ⟨3625420,3904151⟩,
  ⟨3625379,3904114⟩,
  ⟨3625338,3904077⟩,
  ⟨3625297,3904040⟩,
  ⟨3625257,3904003⟩,
  ⟨3625216,3903966⟩,
  ⟨3625175,3903929⟩,
  ⟨3625134,3903891⟩,
  ⟨3625093,3903854⟩,
  ⟨3625052,3903817⟩,
  ⟨3625011,3903780⟩,
  ⟨3624970,3903743⟩,
  ⟨3624929,3903706⟩,
  ⟨3624888,3903669⟩,
  ⟨3624847,3903632⟩,
  ⟨3624806,3903595⟩,
  ⟨3624766,3903558⟩,
  ⟨3624725,3903521⟩,
  ⟨3624684,3903484⟩,
  ⟨3624643,3903447⟩,
  ⟨3624602,3903409⟩,
  ⟨3624561,3903372⟩
]

theorem screenB592400Block13024_13056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13024 screenB592400Boundary13056 screenB592400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13024 screenB592400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13056_13088 : List CellEndpoint := [
  ⟨3624520,3903335⟩,
  ⟨3624479,3903298⟩,
  ⟨3624438,3903261⟩,
  ⟨3624398,3903224⟩,
  ⟨3624357,3903187⟩,
  ⟨3624316,3903150⟩,
  ⟨3624275,3903113⟩,
  ⟨3624234,3903076⟩,
  ⟨3624193,3903039⟩,
  ⟨3624152,3903002⟩,
  ⟨3624112,3902965⟩,
  ⟨3624071,3902928⟩,
  ⟨3624030,3902891⟩,
  ⟨3623989,3902854⟩,
  ⟨3623948,3902817⟩,
  ⟨3623907,3902780⟩,
  ⟨3623866,3902743⟩,
  ⟨3623826,3902706⟩,
  ⟨3623785,3902669⟩,
  ⟨3623744,3902632⟩,
  ⟨3623703,3902595⟩,
  ⟨3623662,3902558⟩,
  ⟨3623621,3902521⟩,
  ⟨3623581,3902484⟩,
  ⟨3623540,3902447⟩,
  ⟨3623499,3902410⟩,
  ⟨3623458,3902373⟩,
  ⟨3623417,3902336⟩,
  ⟨3623377,3902299⟩,
  ⟨3623336,3902262⟩,
  ⟨3623295,3902225⟩,
  ⟨3623254,3902188⟩
]

theorem screenB592400Block13056_13088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13056 screenB592400Boundary13088 screenB592400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13056 screenB592400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13088_13120 : List CellEndpoint := [
  ⟨3623213,3902151⟩,
  ⟨3623173,3902114⟩,
  ⟨3623132,3902077⟩,
  ⟨3623091,3902040⟩,
  ⟨3623050,3902003⟩,
  ⟨3623009,3901966⟩,
  ⟨3622969,3901929⟩,
  ⟨3622928,3901892⟩,
  ⟨3622887,3901855⟩,
  ⟨3622846,3901818⟩,
  ⟨3622805,3901781⟩,
  ⟨3622765,3901744⟩,
  ⟨3622724,3901707⟩,
  ⟨3622683,3901670⟩,
  ⟨3622642,3901633⟩,
  ⟨3622602,3901596⟩,
  ⟨3622561,3901559⟩,
  ⟨3622520,3901522⟩,
  ⟨3622479,3901485⟩,
  ⟨3622438,3901449⟩,
  ⟨3622398,3901412⟩,
  ⟨3622357,3901375⟩,
  ⟨3622316,3901338⟩,
  ⟨3622275,3901301⟩,
  ⟨3622235,3901264⟩,
  ⟨3622194,3901227⟩,
  ⟨3622153,3901190⟩,
  ⟨3622112,3901153⟩,
  ⟨3622072,3901116⟩,
  ⟨3622031,3901079⟩,
  ⟨3621990,3901042⟩,
  ⟨3621950,3901006⟩
]

theorem screenB592400Block13088_13120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13088 screenB592400Boundary13120 screenB592400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13088 screenB592400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13120_13152 : List CellEndpoint := [
  ⟨3621909,3900969⟩,
  ⟨3621868,3900932⟩,
  ⟨3621827,3900895⟩,
  ⟨3621787,3900858⟩,
  ⟨3621746,3900821⟩,
  ⟨3621705,3900784⟩,
  ⟨3621665,3900747⟩,
  ⟨3621624,3900710⟩,
  ⟨3621583,3900674⟩,
  ⟨3621542,3900637⟩,
  ⟨3621502,3900600⟩,
  ⟨3621461,3900563⟩,
  ⟨3621420,3900526⟩,
  ⟨3621380,3900489⟩,
  ⟨3621339,3900452⟩,
  ⟨3621298,3900415⟩,
  ⟨3621258,3900379⟩,
  ⟨3621217,3900342⟩,
  ⟨3621176,3900305⟩,
  ⟨3621136,3900268⟩,
  ⟨3621095,3900231⟩,
  ⟨3621054,3900194⟩,
  ⟨3621014,3900158⟩,
  ⟨3620973,3900121⟩,
  ⟨3620932,3900084⟩,
  ⟨3620891,3900047⟩,
  ⟨3620851,3900010⟩,
  ⟨3620810,3899973⟩,
  ⟨3620770,3899936⟩,
  ⟨3620729,3899900⟩,
  ⟨3620688,3899863⟩,
  ⟨3620648,3899826⟩
]

theorem screenB592400Block13120_13152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13120 screenB592400Boundary13152 screenB592400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13120 screenB592400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13152_13184 : List CellEndpoint := [
  ⟨3620607,3899789⟩,
  ⟨3620566,3899752⟩,
  ⟨3620526,3899716⟩,
  ⟨3620485,3899679⟩,
  ⟨3620444,3899642⟩,
  ⟨3620404,3899605⟩,
  ⟨3620363,3899568⟩,
  ⟨3620322,3899532⟩,
  ⟨3620282,3899495⟩,
  ⟨3620241,3899458⟩,
  ⟨3620201,3899421⟩,
  ⟨3620160,3899384⟩,
  ⟨3620119,3899348⟩,
  ⟨3620079,3899311⟩,
  ⟨3620038,3899274⟩,
  ⟨3619997,3899237⟩,
  ⟨3619957,3899200⟩,
  ⟨3619916,3899164⟩,
  ⟨3619876,3899127⟩,
  ⟨3619835,3899090⟩,
  ⟨3619794,3899053⟩,
  ⟨3619754,3899017⟩,
  ⟨3619713,3898980⟩,
  ⟨3619673,3898943⟩,
  ⟨3619632,3898906⟩,
  ⟨3619592,3898869⟩,
  ⟨3619551,3898833⟩,
  ⟨3619510,3898796⟩,
  ⟨3619470,3898759⟩,
  ⟨3619429,3898722⟩,
  ⟨3619389,3898686⟩,
  ⟨3619348,3898649⟩
]

theorem screenB592400Block13152_13184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13152 screenB592400Boundary13184 screenB592400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13152 screenB592400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13184_13216 : List CellEndpoint := [
  ⟨3619307,3898612⟩,
  ⟨3619267,3898576⟩,
  ⟨3619226,3898539⟩,
  ⟨3619186,3898502⟩,
  ⟨3619145,3898465⟩,
  ⟨3619105,3898429⟩,
  ⟨3619064,3898392⟩,
  ⟨3619024,3898355⟩,
  ⟨3618983,3898318⟩,
  ⟨3618943,3898282⟩,
  ⟨3618902,3898245⟩,
  ⟨3618861,3898208⟩,
  ⟨3618821,3898172⟩,
  ⟨3618780,3898135⟩,
  ⟨3618740,3898098⟩,
  ⟨3618699,3898061⟩,
  ⟨3618659,3898025⟩,
  ⟨3618618,3897988⟩,
  ⟨3618578,3897951⟩,
  ⟨3618537,3897915⟩,
  ⟨3618497,3897878⟩,
  ⟨3618456,3897841⟩,
  ⟨3618416,3897805⟩,
  ⟨3618375,3897768⟩,
  ⟨3618335,3897731⟩,
  ⟨3618294,3897695⟩,
  ⟨3618254,3897658⟩,
  ⟨3618213,3897621⟩,
  ⟨3618173,3897585⟩,
  ⟨3618132,3897548⟩,
  ⟨3618092,3897511⟩,
  ⟨3618051,3897475⟩
]

theorem screenB592400Block13184_13216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13184 screenB592400Boundary13216 screenB592400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13184 screenB592400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13216_13248 : List CellEndpoint := [
  ⟨3618011,3897438⟩,
  ⟨3617970,3897401⟩,
  ⟨3617930,3897365⟩,
  ⟨3617889,3897328⟩,
  ⟨3617849,3897291⟩,
  ⟨3617808,3897255⟩,
  ⟨3617768,3897218⟩,
  ⟨3617727,3897181⟩,
  ⟨3617687,3897145⟩,
  ⟨3617646,3897108⟩,
  ⟨3617606,3897071⟩,
  ⟨3617565,3897035⟩,
  ⟨3617525,3896998⟩,
  ⟨3617485,3896961⟩,
  ⟨3617444,3896925⟩,
  ⟨3617404,3896888⟩,
  ⟨3617363,3896852⟩,
  ⟨3617323,3896815⟩,
  ⟨3617282,3896778⟩,
  ⟨3617242,3896742⟩,
  ⟨3617201,3896705⟩,
  ⟨3617161,3896669⟩,
  ⟨3617120,3896632⟩,
  ⟨3617080,3896595⟩,
  ⟨3617040,3896559⟩,
  ⟨3616999,3896522⟩,
  ⟨3616959,3896486⟩,
  ⟨3616918,3896449⟩,
  ⟨3616878,3896412⟩,
  ⟨3616837,3896376⟩,
  ⟨3616797,3896339⟩,
  ⟨3616757,3896303⟩
]

theorem screenB592400Block13216_13248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13216 screenB592400Boundary13248 screenB592400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13216 screenB592400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13248_13280 : List CellEndpoint := [
  ⟨3616716,3896266⟩,
  ⟨3616676,3896229⟩,
  ⟨3616635,3896193⟩,
  ⟨3616595,3896156⟩,
  ⟨3616555,3896120⟩,
  ⟨3616514,3896083⟩,
  ⟨3616474,3896047⟩,
  ⟨3616433,3896010⟩,
  ⟨3616393,3895973⟩,
  ⟨3616353,3895937⟩,
  ⟨3616312,3895900⟩,
  ⟨3616272,3895864⟩,
  ⟨3616231,3895827⟩,
  ⟨3616191,3895791⟩,
  ⟨3616151,3895754⟩,
  ⟨3616110,3895718⟩,
  ⟨3616070,3895681⟩,
  ⟨3616029,3895644⟩,
  ⟨3615989,3895608⟩,
  ⟨3615949,3895571⟩,
  ⟨3615908,3895535⟩,
  ⟨3615868,3895498⟩,
  ⟨3615828,3895462⟩,
  ⟨3615787,3895425⟩,
  ⟨3615747,3895389⟩,
  ⟨3615707,3895352⟩,
  ⟨3615666,3895316⟩,
  ⟨3615626,3895279⟩,
  ⟨3615585,3895243⟩,
  ⟨3615545,3895206⟩,
  ⟨3615505,3895170⟩,
  ⟨3615464,3895133⟩
]

theorem screenB592400Block13248_13280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13248 screenB592400Boundary13280 screenB592400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13248 screenB592400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13280_13312 : List CellEndpoint := [
  ⟨3615424,3895097⟩,
  ⟨3615384,3895060⟩,
  ⟨3615343,3895024⟩,
  ⟨3615303,3894987⟩,
  ⟨3615263,3894951⟩,
  ⟨3615222,3894914⟩,
  ⟨3615182,3894878⟩,
  ⟨3615142,3894841⟩,
  ⟨3615101,3894805⟩,
  ⟨3615061,3894768⟩,
  ⟨3615021,3894732⟩,
  ⟨3614981,3894695⟩,
  ⟨3614940,3894659⟩,
  ⟨3614900,3894622⟩,
  ⟨3614860,3894586⟩,
  ⟨3614819,3894549⟩,
  ⟨3614779,3894513⟩,
  ⟨3614739,3894476⟩,
  ⟨3614698,3894440⟩,
  ⟨3614658,3894403⟩,
  ⟨3614618,3894367⟩,
  ⟨3614578,3894331⟩,
  ⟨3614537,3894294⟩,
  ⟨3614497,3894258⟩,
  ⟨3614457,3894221⟩,
  ⟨3614416,3894185⟩,
  ⟨3614376,3894148⟩,
  ⟨3614336,3894112⟩,
  ⟨3614296,3894075⟩,
  ⟨3614255,3894039⟩,
  ⟨3614215,3894003⟩,
  ⟨3614175,3893966⟩
]

theorem screenB592400Block13280_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13280 screenB592400Boundary13312 screenB592400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13280 screenB592400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12288_12352 : List CellEndpoint := screenB592400Rows12288_12320++screenB592400Rows12320_12352
theorem screenB592400Block12288_12352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary12352 screenB592400Rows12288_12352 :=
  screenB592400Block12288_12320.append screenB592400Block12320_12352

def screenB592400Rows12352_12416 : List CellEndpoint := screenB592400Rows12352_12384++screenB592400Rows12384_12416
theorem screenB592400Block12352_12416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12352 screenB592400Boundary12416 screenB592400Rows12352_12416 :=
  screenB592400Block12352_12384.append screenB592400Block12384_12416

def screenB592400Rows12288_12416 : List CellEndpoint := screenB592400Rows12288_12352++screenB592400Rows12352_12416
theorem screenB592400Block12288_12416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary12416 screenB592400Rows12288_12416 :=
  screenB592400Block12288_12352.append screenB592400Block12352_12416

def screenB592400Rows12416_12480 : List CellEndpoint := screenB592400Rows12416_12448++screenB592400Rows12448_12480
theorem screenB592400Block12416_12480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12416 screenB592400Boundary12480 screenB592400Rows12416_12480 :=
  screenB592400Block12416_12448.append screenB592400Block12448_12480

def screenB592400Rows12480_12544 : List CellEndpoint := screenB592400Rows12480_12512++screenB592400Rows12512_12544
theorem screenB592400Block12480_12544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12480 screenB592400Boundary12544 screenB592400Rows12480_12544 :=
  screenB592400Block12480_12512.append screenB592400Block12512_12544

def screenB592400Rows12416_12544 : List CellEndpoint := screenB592400Rows12416_12480++screenB592400Rows12480_12544
theorem screenB592400Block12416_12544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12416 screenB592400Boundary12544 screenB592400Rows12416_12544 :=
  screenB592400Block12416_12480.append screenB592400Block12480_12544

def screenB592400Rows12288_12544 : List CellEndpoint := screenB592400Rows12288_12416++screenB592400Rows12416_12544
theorem screenB592400Block12288_12544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary12544 screenB592400Rows12288_12544 :=
  screenB592400Block12288_12416.append screenB592400Block12416_12544

def screenB592400Rows12544_12608 : List CellEndpoint := screenB592400Rows12544_12576++screenB592400Rows12576_12608
theorem screenB592400Block12544_12608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12544 screenB592400Boundary12608 screenB592400Rows12544_12608 :=
  screenB592400Block12544_12576.append screenB592400Block12576_12608

def screenB592400Rows12608_12672 : List CellEndpoint := screenB592400Rows12608_12640++screenB592400Rows12640_12672
theorem screenB592400Block12608_12672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12608 screenB592400Boundary12672 screenB592400Rows12608_12672 :=
  screenB592400Block12608_12640.append screenB592400Block12640_12672

def screenB592400Rows12544_12672 : List CellEndpoint := screenB592400Rows12544_12608++screenB592400Rows12608_12672
theorem screenB592400Block12544_12672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12544 screenB592400Boundary12672 screenB592400Rows12544_12672 :=
  screenB592400Block12544_12608.append screenB592400Block12608_12672

def screenB592400Rows12672_12736 : List CellEndpoint := screenB592400Rows12672_12704++screenB592400Rows12704_12736
theorem screenB592400Block12672_12736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12672 screenB592400Boundary12736 screenB592400Rows12672_12736 :=
  screenB592400Block12672_12704.append screenB592400Block12704_12736

def screenB592400Rows12736_12800 : List CellEndpoint := screenB592400Rows12736_12768++screenB592400Rows12768_12800
theorem screenB592400Block12736_12800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12736 screenB592400Boundary12800 screenB592400Rows12736_12800 :=
  screenB592400Block12736_12768.append screenB592400Block12768_12800

def screenB592400Rows12672_12800 : List CellEndpoint := screenB592400Rows12672_12736++screenB592400Rows12736_12800
theorem screenB592400Block12672_12800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12672 screenB592400Boundary12800 screenB592400Rows12672_12800 :=
  screenB592400Block12672_12736.append screenB592400Block12736_12800

def screenB592400Rows12544_12800 : List CellEndpoint := screenB592400Rows12544_12672++screenB592400Rows12672_12800
theorem screenB592400Block12544_12800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12544 screenB592400Boundary12800 screenB592400Rows12544_12800 :=
  screenB592400Block12544_12672.append screenB592400Block12672_12800

def screenB592400Rows12288_12800 : List CellEndpoint := screenB592400Rows12288_12544++screenB592400Rows12544_12800
theorem screenB592400Block12288_12800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary12800 screenB592400Rows12288_12800 :=
  screenB592400Block12288_12544.append screenB592400Block12544_12800

def screenB592400Rows12800_12864 : List CellEndpoint := screenB592400Rows12800_12832++screenB592400Rows12832_12864
theorem screenB592400Block12800_12864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12800 screenB592400Boundary12864 screenB592400Rows12800_12864 :=
  screenB592400Block12800_12832.append screenB592400Block12832_12864

def screenB592400Rows12864_12928 : List CellEndpoint := screenB592400Rows12864_12896++screenB592400Rows12896_12928
theorem screenB592400Block12864_12928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12864 screenB592400Boundary12928 screenB592400Rows12864_12928 :=
  screenB592400Block12864_12896.append screenB592400Block12896_12928

def screenB592400Rows12800_12928 : List CellEndpoint := screenB592400Rows12800_12864++screenB592400Rows12864_12928
theorem screenB592400Block12800_12928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12800 screenB592400Boundary12928 screenB592400Rows12800_12928 :=
  screenB592400Block12800_12864.append screenB592400Block12864_12928

def screenB592400Rows12928_12992 : List CellEndpoint := screenB592400Rows12928_12960++screenB592400Rows12960_12992
theorem screenB592400Block12928_12992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12928 screenB592400Boundary12992 screenB592400Rows12928_12992 :=
  screenB592400Block12928_12960.append screenB592400Block12960_12992

def screenB592400Rows12992_13056 : List CellEndpoint := screenB592400Rows12992_13024++screenB592400Rows13024_13056
theorem screenB592400Block12992_13056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12992 screenB592400Boundary13056 screenB592400Rows12992_13056 :=
  screenB592400Block12992_13024.append screenB592400Block13024_13056

def screenB592400Rows12928_13056 : List CellEndpoint := screenB592400Rows12928_12992++screenB592400Rows12992_13056
theorem screenB592400Block12928_13056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12928 screenB592400Boundary13056 screenB592400Rows12928_13056 :=
  screenB592400Block12928_12992.append screenB592400Block12992_13056

def screenB592400Rows12800_13056 : List CellEndpoint := screenB592400Rows12800_12928++screenB592400Rows12928_13056
theorem screenB592400Block12800_13056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12800 screenB592400Boundary13056 screenB592400Rows12800_13056 :=
  screenB592400Block12800_12928.append screenB592400Block12928_13056

def screenB592400Rows13056_13120 : List CellEndpoint := screenB592400Rows13056_13088++screenB592400Rows13088_13120
theorem screenB592400Block13056_13120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13056 screenB592400Boundary13120 screenB592400Rows13056_13120 :=
  screenB592400Block13056_13088.append screenB592400Block13088_13120

def screenB592400Rows13120_13184 : List CellEndpoint := screenB592400Rows13120_13152++screenB592400Rows13152_13184
theorem screenB592400Block13120_13184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13120 screenB592400Boundary13184 screenB592400Rows13120_13184 :=
  screenB592400Block13120_13152.append screenB592400Block13152_13184

def screenB592400Rows13056_13184 : List CellEndpoint := screenB592400Rows13056_13120++screenB592400Rows13120_13184
theorem screenB592400Block13056_13184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13056 screenB592400Boundary13184 screenB592400Rows13056_13184 :=
  screenB592400Block13056_13120.append screenB592400Block13120_13184

def screenB592400Rows13184_13248 : List CellEndpoint := screenB592400Rows13184_13216++screenB592400Rows13216_13248
theorem screenB592400Block13184_13248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13184 screenB592400Boundary13248 screenB592400Rows13184_13248 :=
  screenB592400Block13184_13216.append screenB592400Block13216_13248

def screenB592400Rows13248_13312 : List CellEndpoint := screenB592400Rows13248_13280++screenB592400Rows13280_13312
theorem screenB592400Block13248_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13248 screenB592400Boundary13312 screenB592400Rows13248_13312 :=
  screenB592400Block13248_13280.append screenB592400Block13280_13312

def screenB592400Rows13184_13312 : List CellEndpoint := screenB592400Rows13184_13248++screenB592400Rows13248_13312
theorem screenB592400Block13184_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13184 screenB592400Boundary13312 screenB592400Rows13184_13312 :=
  screenB592400Block13184_13248.append screenB592400Block13248_13312

def screenB592400Rows13056_13312 : List CellEndpoint := screenB592400Rows13056_13184++screenB592400Rows13184_13312
theorem screenB592400Block13056_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13056 screenB592400Boundary13312 screenB592400Rows13056_13312 :=
  screenB592400Block13056_13184.append screenB592400Block13184_13312

def screenB592400Rows12800_13312 : List CellEndpoint := screenB592400Rows12800_13056++screenB592400Rows13056_13312
theorem screenB592400Block12800_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12800 screenB592400Boundary13312 screenB592400Rows12800_13312 :=
  screenB592400Block12800_13056.append screenB592400Block13056_13312

def screenB592400Rows12288_13312 : List CellEndpoint := screenB592400Rows12288_12800++screenB592400Rows12800_13312
theorem screenB592400Block12288_13312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary13312 screenB592400Rows12288_13312 :=
  screenB592400Block12288_12800.append screenB592400Block12800_13312

end V8.RealModel.ScreenGrid
