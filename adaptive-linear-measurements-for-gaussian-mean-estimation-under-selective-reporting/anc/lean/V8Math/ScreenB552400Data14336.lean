import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows14336_14368 : List CellEndpoint := [
  ⟨3554838,3840582⟩,
  ⟨3554800,3840548⟩,
  ⟨3554761,3840514⟩,
  ⟨3554723,3840480⟩,
  ⟨3554685,3840445⟩,
  ⟨3554647,3840411⟩,
  ⟨3554608,3840377⟩,
  ⟨3554570,3840343⟩,
  ⟨3554532,3840308⟩,
  ⟨3554494,3840274⟩,
  ⟨3554455,3840240⟩,
  ⟨3554417,3840206⟩,
  ⟨3554379,3840172⟩,
  ⟨3554341,3840137⟩,
  ⟨3554302,3840103⟩,
  ⟨3554264,3840069⟩,
  ⟨3554226,3840035⟩,
  ⟨3554188,3840001⟩,
  ⟨3554149,3839966⟩,
  ⟨3554111,3839932⟩,
  ⟨3554073,3839898⟩,
  ⟨3554035,3839864⟩,
  ⟨3553996,3839830⟩,
  ⟨3553958,3839795⟩,
  ⟨3553920,3839761⟩,
  ⟨3553882,3839727⟩,
  ⟨3553843,3839693⟩,
  ⟨3553805,3839659⟩,
  ⟨3553767,3839624⟩,
  ⟨3553729,3839590⟩,
  ⟨3553691,3839556⟩,
  ⟨3553652,3839522⟩
]

theorem screenB552400Block14336_14368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary14368 screenB552400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14336 screenB552400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14368_14400 : List CellEndpoint := [
  ⟨3553614,3839488⟩,
  ⟨3553576,3839453⟩,
  ⟨3553538,3839419⟩,
  ⟨3553500,3839385⟩,
  ⟨3553461,3839351⟩,
  ⟨3553423,3839317⟩,
  ⟨3553385,3839283⟩,
  ⟨3553347,3839248⟩,
  ⟨3553309,3839214⟩,
  ⟨3553270,3839180⟩,
  ⟨3553232,3839146⟩,
  ⟨3553194,3839112⟩,
  ⟨3553156,3839078⟩,
  ⟨3553118,3839043⟩,
  ⟨3553079,3839009⟩,
  ⟨3553041,3838975⟩,
  ⟨3553003,3838941⟩,
  ⟨3552965,3838907⟩,
  ⟨3552927,3838873⟩,
  ⟨3552889,3838839⟩,
  ⟨3552850,3838804⟩,
  ⟨3552812,3838770⟩,
  ⟨3552774,3838736⟩,
  ⟨3552736,3838702⟩,
  ⟨3552698,3838668⟩,
  ⟨3552660,3838634⟩,
  ⟨3552621,3838600⟩,
  ⟨3552583,3838566⟩,
  ⟨3552545,3838531⟩,
  ⟨3552507,3838497⟩,
  ⟨3552469,3838463⟩,
  ⟨3552431,3838429⟩
]

theorem screenB552400Block14368_14400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14368 screenB552400Boundary14400 screenB552400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14368 screenB552400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14400_14432 : List CellEndpoint := [
  ⟨3552392,3838395⟩,
  ⟨3552354,3838361⟩,
  ⟨3552316,3838327⟩,
  ⟨3552278,3838293⟩,
  ⟨3552240,3838259⟩,
  ⟨3552202,3838225⟩,
  ⟨3552164,3838190⟩,
  ⟨3552125,3838156⟩,
  ⟨3552087,3838122⟩,
  ⟨3552049,3838088⟩,
  ⟨3552011,3838054⟩,
  ⟨3551973,3838020⟩,
  ⟨3551935,3837986⟩,
  ⟨3551897,3837952⟩,
  ⟨3551859,3837918⟩,
  ⟨3551820,3837884⟩,
  ⟨3551782,3837850⟩,
  ⟨3551744,3837815⟩,
  ⟨3551706,3837781⟩,
  ⟨3551668,3837747⟩,
  ⟨3551630,3837713⟩,
  ⟨3551592,3837679⟩,
  ⟨3551554,3837645⟩,
  ⟨3551516,3837611⟩,
  ⟨3551477,3837577⟩,
  ⟨3551439,3837543⟩,
  ⟨3551401,3837509⟩,
  ⟨3551363,3837475⟩,
  ⟨3551325,3837441⟩,
  ⟨3551287,3837407⟩,
  ⟨3551249,3837373⟩,
  ⟨3551211,3837339⟩
]

theorem screenB552400Block14400_14432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14400 screenB552400Boundary14432 screenB552400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14400 screenB552400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14432_14464 : List CellEndpoint := [
  ⟨3551173,3837305⟩,
  ⟨3551135,3837271⟩,
  ⟨3551097,3837236⟩,
  ⟨3551059,3837202⟩,
  ⟨3551020,3837168⟩,
  ⟨3550982,3837134⟩,
  ⟨3550944,3837100⟩,
  ⟨3550906,3837066⟩,
  ⟨3550868,3837032⟩,
  ⟨3550830,3836998⟩,
  ⟨3550792,3836964⟩,
  ⟨3550754,3836930⟩,
  ⟨3550716,3836896⟩,
  ⟨3550678,3836862⟩,
  ⟨3550640,3836828⟩,
  ⟨3550602,3836794⟩,
  ⟨3550564,3836760⟩,
  ⟨3550526,3836726⟩,
  ⟨3550488,3836692⟩,
  ⟨3550450,3836658⟩,
  ⟨3550411,3836624⟩,
  ⟨3550373,3836590⟩,
  ⟨3550335,3836556⟩,
  ⟨3550297,3836522⟩,
  ⟨3550259,3836488⟩,
  ⟨3550221,3836454⟩,
  ⟨3550183,3836420⟩,
  ⟨3550145,3836386⟩,
  ⟨3550107,3836352⟩,
  ⟨3550069,3836318⟩,
  ⟨3550031,3836284⟩,
  ⟨3549993,3836250⟩
]

theorem screenB552400Block14432_14464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14432 screenB552400Boundary14464 screenB552400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14432 screenB552400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14464_14496 : List CellEndpoint := [
  ⟨3549955,3836216⟩,
  ⟨3549917,3836182⟩,
  ⟨3549879,3836148⟩,
  ⟨3549841,3836114⟩,
  ⟨3549803,3836080⟩,
  ⟨3549765,3836046⟩,
  ⟨3549727,3836012⟩,
  ⟨3549689,3835978⟩,
  ⟨3549651,3835945⟩,
  ⟨3549613,3835911⟩,
  ⟨3549575,3835877⟩,
  ⟨3549537,3835843⟩,
  ⟨3549499,3835809⟩,
  ⟨3549461,3835775⟩,
  ⟨3549423,3835741⟩,
  ⟨3549385,3835707⟩,
  ⟨3549347,3835673⟩,
  ⟨3549309,3835639⟩,
  ⟨3549271,3835605⟩,
  ⟨3549233,3835571⟩,
  ⟨3549195,3835537⟩,
  ⟨3549157,3835503⟩,
  ⟨3549119,3835469⟩,
  ⟨3549081,3835435⟩,
  ⟨3549043,3835401⟩,
  ⟨3549005,3835368⟩,
  ⟨3548967,3835334⟩,
  ⟨3548929,3835300⟩,
  ⟨3548891,3835266⟩,
  ⟨3548853,3835232⟩,
  ⟨3548816,3835198⟩,
  ⟨3548778,3835164⟩
]

theorem screenB552400Block14464_14496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14464 screenB552400Boundary14496 screenB552400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14464 screenB552400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14496_14528 : List CellEndpoint := [
  ⟨3548740,3835130⟩,
  ⟨3548702,3835096⟩,
  ⟨3548664,3835062⟩,
  ⟨3548626,3835028⟩,
  ⟨3548588,3834994⟩,
  ⟨3548550,3834961⟩,
  ⟨3548512,3834927⟩,
  ⟨3548474,3834893⟩,
  ⟨3548436,3834859⟩,
  ⟨3548398,3834825⟩,
  ⟨3548360,3834791⟩,
  ⟨3548322,3834757⟩,
  ⟨3548284,3834723⟩,
  ⟨3548246,3834689⟩,
  ⟨3548209,3834656⟩,
  ⟨3548171,3834622⟩,
  ⟨3548133,3834588⟩,
  ⟨3548095,3834554⟩,
  ⟨3548057,3834520⟩,
  ⟨3548019,3834486⟩,
  ⟨3547981,3834452⟩,
  ⟨3547943,3834418⟩,
  ⟨3547905,3834385⟩,
  ⟨3547867,3834351⟩,
  ⟨3547829,3834317⟩,
  ⟨3547792,3834283⟩,
  ⟨3547754,3834249⟩,
  ⟨3547716,3834215⟩,
  ⟨3547678,3834181⟩,
  ⟨3547640,3834148⟩,
  ⟨3547602,3834114⟩,
  ⟨3547564,3834080⟩
]

theorem screenB552400Block14496_14528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14496 screenB552400Boundary14528 screenB552400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14496 screenB552400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14528_14560 : List CellEndpoint := [
  ⟨3547526,3834046⟩,
  ⟨3547488,3834012⟩,
  ⟨3547451,3833978⟩,
  ⟨3547413,3833944⟩,
  ⟨3547375,3833911⟩,
  ⟨3547337,3833877⟩,
  ⟨3547299,3833843⟩,
  ⟨3547261,3833809⟩,
  ⟨3547223,3833775⟩,
  ⟨3547186,3833742⟩,
  ⟨3547148,3833708⟩,
  ⟨3547110,3833674⟩,
  ⟨3547072,3833640⟩,
  ⟨3547034,3833606⟩,
  ⟨3546996,3833572⟩,
  ⟨3546958,3833539⟩,
  ⟨3546920,3833505⟩,
  ⟨3546883,3833471⟩,
  ⟨3546845,3833437⟩,
  ⟨3546807,3833403⟩,
  ⟨3546769,3833370⟩,
  ⟨3546731,3833336⟩,
  ⟨3546693,3833302⟩,
  ⟨3546656,3833268⟩,
  ⟨3546618,3833234⟩,
  ⟨3546580,3833201⟩,
  ⟨3546542,3833167⟩,
  ⟨3546504,3833133⟩,
  ⟨3546466,3833099⟩,
  ⟨3546429,3833065⟩,
  ⟨3546391,3833032⟩,
  ⟨3546353,3832998⟩
]

theorem screenB552400Block14528_14560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14528 screenB552400Boundary14560 screenB552400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14528 screenB552400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14560_14592 : List CellEndpoint := [
  ⟨3546315,3832964⟩,
  ⟨3546277,3832930⟩,
  ⟨3546239,3832897⟩,
  ⟨3546202,3832863⟩,
  ⟨3546164,3832829⟩,
  ⟨3546126,3832795⟩,
  ⟨3546088,3832761⟩,
  ⟨3546050,3832728⟩,
  ⟨3546013,3832694⟩,
  ⟨3545975,3832660⟩,
  ⟨3545937,3832626⟩,
  ⟨3545899,3832593⟩,
  ⟨3545861,3832559⟩,
  ⟨3545824,3832525⟩,
  ⟨3545786,3832491⟩,
  ⟨3545748,3832458⟩,
  ⟨3545710,3832424⟩,
  ⟨3545672,3832390⟩,
  ⟨3545635,3832356⟩,
  ⟨3545597,3832323⟩,
  ⟨3545559,3832289⟩,
  ⟨3545521,3832255⟩,
  ⟨3545483,3832221⟩,
  ⟨3545446,3832188⟩,
  ⟨3545408,3832154⟩,
  ⟨3545370,3832120⟩,
  ⟨3545332,3832087⟩,
  ⟨3545295,3832053⟩,
  ⟨3545257,3832019⟩,
  ⟨3545219,3831985⟩,
  ⟨3545181,3831952⟩,
  ⟨3545143,3831918⟩
]

theorem screenB552400Block14560_14592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14560 screenB552400Boundary14592 screenB552400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14560 screenB552400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14592_14624 : List CellEndpoint := [
  ⟨3545106,3831884⟩,
  ⟨3545068,3831851⟩,
  ⟨3545030,3831817⟩,
  ⟨3544992,3831783⟩,
  ⟨3544955,3831749⟩,
  ⟨3544917,3831716⟩,
  ⟨3544879,3831682⟩,
  ⟨3544841,3831648⟩,
  ⟨3544804,3831615⟩,
  ⟨3544766,3831581⟩,
  ⟨3544728,3831547⟩,
  ⟨3544691,3831514⟩,
  ⟨3544653,3831480⟩,
  ⟨3544615,3831446⟩,
  ⟨3544577,3831412⟩,
  ⟨3544540,3831379⟩,
  ⟨3544502,3831345⟩,
  ⟨3544464,3831311⟩,
  ⟨3544426,3831278⟩,
  ⟨3544389,3831244⟩,
  ⟨3544351,3831210⟩,
  ⟨3544313,3831177⟩,
  ⟨3544276,3831143⟩,
  ⟨3544238,3831109⟩,
  ⟨3544200,3831076⟩,
  ⟨3544162,3831042⟩,
  ⟨3544125,3831008⟩,
  ⟨3544087,3830975⟩,
  ⟨3544049,3830941⟩,
  ⟨3544012,3830907⟩,
  ⟨3543974,3830874⟩,
  ⟨3543936,3830840⟩
]

theorem screenB552400Block14592_14624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14592 screenB552400Boundary14624 screenB552400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14592 screenB552400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14624_14656 : List CellEndpoint := [
  ⟨3543899,3830806⟩,
  ⟨3543861,3830773⟩,
  ⟨3543823,3830739⟩,
  ⟨3543785,3830706⟩,
  ⟨3543748,3830672⟩,
  ⟨3543710,3830638⟩,
  ⟨3543672,3830605⟩,
  ⟨3543635,3830571⟩,
  ⟨3543597,3830537⟩,
  ⟨3543559,3830504⟩,
  ⟨3543522,3830470⟩,
  ⟨3543484,3830436⟩,
  ⟨3543446,3830403⟩,
  ⟨3543409,3830369⟩,
  ⟨3543371,3830336⟩,
  ⟨3543333,3830302⟩,
  ⟨3543296,3830268⟩,
  ⟨3543258,3830235⟩,
  ⟨3543220,3830201⟩,
  ⟨3543183,3830168⟩,
  ⟨3543145,3830134⟩,
  ⟨3543108,3830100⟩,
  ⟨3543070,3830067⟩,
  ⟨3543032,3830033⟩,
  ⟨3542995,3830000⟩,
  ⟨3542957,3829966⟩,
  ⟨3542919,3829932⟩,
  ⟨3542882,3829899⟩,
  ⟨3542844,3829865⟩,
  ⟨3542806,3829832⟩,
  ⟨3542769,3829798⟩,
  ⟨3542731,3829764⟩
]

theorem screenB552400Block14624_14656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14624 screenB552400Boundary14656 screenB552400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14624 screenB552400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14656_14688 : List CellEndpoint := [
  ⟨3542694,3829731⟩,
  ⟨3542656,3829697⟩,
  ⟨3542618,3829664⟩,
  ⟨3542581,3829630⟩,
  ⟨3542543,3829596⟩,
  ⟨3542505,3829563⟩,
  ⟨3542468,3829529⟩,
  ⟨3542430,3829496⟩,
  ⟨3542393,3829462⟩,
  ⟨3542355,3829429⟩,
  ⟨3542317,3829395⟩,
  ⟨3542280,3829362⟩,
  ⟨3542242,3829328⟩,
  ⟨3542205,3829294⟩,
  ⟨3542167,3829261⟩,
  ⟨3542129,3829227⟩,
  ⟨3542092,3829194⟩,
  ⟨3542054,3829160⟩,
  ⟨3542017,3829127⟩,
  ⟨3541979,3829093⟩,
  ⟨3541941,3829060⟩,
  ⟨3541904,3829026⟩,
  ⟨3541866,3828992⟩,
  ⟨3541829,3828959⟩,
  ⟨3541791,3828925⟩,
  ⟨3541754,3828892⟩,
  ⟨3541716,3828858⟩,
  ⟨3541678,3828825⟩,
  ⟨3541641,3828791⟩,
  ⟨3541603,3828758⟩,
  ⟨3541566,3828724⟩,
  ⟨3541528,3828691⟩
]

theorem screenB552400Block14656_14688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14656 screenB552400Boundary14688 screenB552400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14656 screenB552400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14688_14720 : List CellEndpoint := [
  ⟨3541491,3828657⟩,
  ⟨3541453,3828624⟩,
  ⟨3541415,3828590⟩,
  ⟨3541378,3828557⟩,
  ⟨3541340,3828523⟩,
  ⟨3541303,3828490⟩,
  ⟨3541265,3828456⟩,
  ⟨3541228,3828423⟩,
  ⟨3541190,3828389⟩,
  ⟨3541153,3828356⟩,
  ⟨3541115,3828322⟩,
  ⟨3541077,3828289⟩,
  ⟨3541040,3828255⟩,
  ⟨3541002,3828222⟩,
  ⟨3540965,3828188⟩,
  ⟨3540927,3828155⟩,
  ⟨3540890,3828121⟩,
  ⟨3540852,3828088⟩,
  ⟨3540815,3828054⟩,
  ⟨3540777,3828021⟩,
  ⟨3540740,3827987⟩,
  ⟨3540702,3827954⟩,
  ⟨3540665,3827920⟩,
  ⟨3540627,3827887⟩,
  ⟨3540590,3827853⟩,
  ⟨3540552,3827820⟩,
  ⟨3540514,3827786⟩,
  ⟨3540477,3827753⟩,
  ⟨3540439,3827720⟩,
  ⟨3540402,3827686⟩,
  ⟨3540364,3827653⟩,
  ⟨3540327,3827619⟩
]

theorem screenB552400Block14688_14720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14688 screenB552400Boundary14720 screenB552400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14688 screenB552400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14720_14752 : List CellEndpoint := [
  ⟨3540289,3827586⟩,
  ⟨3540252,3827552⟩,
  ⟨3540214,3827519⟩,
  ⟨3540177,3827485⟩,
  ⟨3540139,3827452⟩,
  ⟨3540102,3827418⟩,
  ⟨3540064,3827385⟩,
  ⟨3540027,3827352⟩,
  ⟨3539989,3827318⟩,
  ⟨3539952,3827285⟩,
  ⟨3539914,3827251⟩,
  ⟨3539877,3827218⟩,
  ⟨3539839,3827184⟩,
  ⟨3539802,3827151⟩,
  ⟨3539765,3827118⟩,
  ⟨3539727,3827084⟩,
  ⟨3539690,3827051⟩,
  ⟨3539652,3827017⟩,
  ⟨3539615,3826984⟩,
  ⟨3539577,3826950⟩,
  ⟨3539540,3826917⟩,
  ⟨3539502,3826884⟩,
  ⟨3539465,3826850⟩,
  ⟨3539427,3826817⟩,
  ⟨3539390,3826783⟩,
  ⟨3539352,3826750⟩,
  ⟨3539315,3826717⟩,
  ⟨3539278,3826683⟩,
  ⟨3539240,3826650⟩,
  ⟨3539203,3826616⟩,
  ⟨3539165,3826583⟩,
  ⟨3539128,3826550⟩
]

theorem screenB552400Block14720_14752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14720 screenB552400Boundary14752 screenB552400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14720 screenB552400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14752_14784 : List CellEndpoint := [
  ⟨3539090,3826516⟩,
  ⟨3539053,3826483⟩,
  ⟨3539015,3826449⟩,
  ⟨3538978,3826416⟩,
  ⟨3538941,3826383⟩,
  ⟨3538903,3826349⟩,
  ⟨3538866,3826316⟩,
  ⟨3538828,3826283⟩,
  ⟨3538791,3826249⟩,
  ⟨3538753,3826216⟩,
  ⟨3538716,3826182⟩,
  ⟨3538679,3826149⟩,
  ⟨3538641,3826116⟩,
  ⟨3538604,3826082⟩,
  ⟨3538566,3826049⟩,
  ⟨3538529,3826016⟩,
  ⟨3538492,3825982⟩,
  ⟨3538454,3825949⟩,
  ⟨3538417,3825916⟩,
  ⟨3538379,3825882⟩,
  ⟨3538342,3825849⟩,
  ⟨3538305,3825815⟩,
  ⟨3538267,3825782⟩,
  ⟨3538230,3825749⟩,
  ⟨3538192,3825715⟩,
  ⟨3538155,3825682⟩,
  ⟨3538118,3825649⟩,
  ⟨3538080,3825615⟩,
  ⟨3538043,3825582⟩,
  ⟨3538005,3825549⟩,
  ⟨3537968,3825515⟩,
  ⟨3537931,3825482⟩
]

theorem screenB552400Block14752_14784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14752 screenB552400Boundary14784 screenB552400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14752 screenB552400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14784_14816 : List CellEndpoint := [
  ⟨3537893,3825449⟩,
  ⟨3537856,3825415⟩,
  ⟨3537819,3825382⟩,
  ⟨3537781,3825349⟩,
  ⟨3537744,3825316⟩,
  ⟨3537706,3825282⟩,
  ⟨3537669,3825249⟩,
  ⟨3537632,3825216⟩,
  ⟨3537594,3825182⟩,
  ⟨3537557,3825149⟩,
  ⟨3537520,3825116⟩,
  ⟨3537482,3825082⟩,
  ⟨3537445,3825049⟩,
  ⟨3537408,3825016⟩,
  ⟨3537370,3824982⟩,
  ⟨3537333,3824949⟩,
  ⟨3537296,3824916⟩,
  ⟨3537258,3824883⟩,
  ⟨3537221,3824849⟩,
  ⟨3537184,3824816⟩,
  ⟨3537146,3824783⟩,
  ⟨3537109,3824749⟩,
  ⟨3537072,3824716⟩,
  ⟨3537034,3824683⟩,
  ⟨3536997,3824650⟩,
  ⟨3536960,3824616⟩,
  ⟨3536922,3824583⟩,
  ⟨3536885,3824550⟩,
  ⟨3536848,3824516⟩,
  ⟨3536810,3824483⟩,
  ⟨3536773,3824450⟩,
  ⟨3536736,3824417⟩
]

theorem screenB552400Block14784_14816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14784 screenB552400Boundary14816 screenB552400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14784 screenB552400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14816_14848 : List CellEndpoint := [
  ⟨3536698,3824383⟩,
  ⟨3536661,3824350⟩,
  ⟨3536624,3824317⟩,
  ⟨3536586,3824284⟩,
  ⟨3536549,3824250⟩,
  ⟨3536512,3824217⟩,
  ⟨3536475,3824184⟩,
  ⟨3536437,3824151⟩,
  ⟨3536400,3824117⟩,
  ⟨3536363,3824084⟩,
  ⟨3536325,3824051⟩,
  ⟨3536288,3824018⟩,
  ⟨3536251,3823984⟩,
  ⟨3536214,3823951⟩,
  ⟨3536176,3823918⟩,
  ⟨3536139,3823885⟩,
  ⟨3536102,3823851⟩,
  ⟨3536064,3823818⟩,
  ⟨3536027,3823785⟩,
  ⟨3535990,3823752⟩,
  ⟨3535953,3823719⟩,
  ⟨3535915,3823685⟩,
  ⟨3535878,3823652⟩,
  ⟨3535841,3823619⟩,
  ⟨3535804,3823586⟩,
  ⟨3535766,3823553⟩,
  ⟨3535729,3823519⟩,
  ⟨3535692,3823486⟩,
  ⟨3535655,3823453⟩,
  ⟨3535617,3823420⟩,
  ⟨3535580,3823386⟩,
  ⟨3535543,3823353⟩
]

theorem screenB552400Block14816_14848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14816 screenB552400Boundary14848 screenB552400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14816 screenB552400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14848_14880 : List CellEndpoint := [
  ⟨3535506,3823320⟩,
  ⟨3535468,3823287⟩,
  ⟨3535431,3823254⟩,
  ⟨3535394,3823220⟩,
  ⟨3535357,3823187⟩,
  ⟨3535319,3823154⟩,
  ⟨3535282,3823121⟩,
  ⟨3535245,3823088⟩,
  ⟨3535208,3823055⟩,
  ⟨3535170,3823021⟩,
  ⟨3535133,3822988⟩,
  ⟨3535096,3822955⟩,
  ⟨3535059,3822922⟩,
  ⟨3535021,3822889⟩,
  ⟨3534984,3822856⟩,
  ⟨3534947,3822822⟩,
  ⟨3534910,3822789⟩,
  ⟨3534873,3822756⟩,
  ⟨3534835,3822723⟩,
  ⟨3534798,3822690⟩,
  ⟨3534761,3822657⟩,
  ⟨3534724,3822623⟩,
  ⟨3534686,3822590⟩,
  ⟨3534649,3822557⟩,
  ⟨3534612,3822524⟩,
  ⟨3534575,3822491⟩,
  ⟨3534538,3822458⟩,
  ⟨3534500,3822424⟩,
  ⟨3534463,3822391⟩,
  ⟨3534426,3822358⟩,
  ⟨3534389,3822325⟩,
  ⟨3534352,3822292⟩
]

theorem screenB552400Block14848_14880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14848 screenB552400Boundary14880 screenB552400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14848 screenB552400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14880_14912 : List CellEndpoint := [
  ⟨3534314,3822259⟩,
  ⟨3534277,3822226⟩,
  ⟨3534240,3822193⟩,
  ⟨3534203,3822159⟩,
  ⟨3534166,3822126⟩,
  ⟨3534129,3822093⟩,
  ⟨3534091,3822060⟩,
  ⟨3534054,3822027⟩,
  ⟨3534017,3821994⟩,
  ⟨3533980,3821961⟩,
  ⟨3533943,3821928⟩,
  ⟨3533906,3821894⟩,
  ⟨3533868,3821861⟩,
  ⟨3533831,3821828⟩,
  ⟨3533794,3821795⟩,
  ⟨3533757,3821762⟩,
  ⟨3533720,3821729⟩,
  ⟨3533683,3821696⟩,
  ⟨3533645,3821663⟩,
  ⟨3533608,3821630⟩,
  ⟨3533571,3821596⟩,
  ⟨3533534,3821563⟩,
  ⟨3533497,3821530⟩,
  ⟨3533460,3821497⟩,
  ⟨3533422,3821464⟩,
  ⟨3533385,3821431⟩,
  ⟨3533348,3821398⟩,
  ⟨3533311,3821365⟩,
  ⟨3533274,3821332⟩,
  ⟨3533237,3821299⟩,
  ⟨3533200,3821266⟩,
  ⟨3533163,3821233⟩
]

theorem screenB552400Block14880_14912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14880 screenB552400Boundary14912 screenB552400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14880 screenB552400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14912_14944 : List CellEndpoint := [
  ⟨3533125,3821199⟩,
  ⟨3533088,3821166⟩,
  ⟨3533051,3821133⟩,
  ⟨3533014,3821100⟩,
  ⟨3532977,3821067⟩,
  ⟨3532940,3821034⟩,
  ⟨3532903,3821001⟩,
  ⟨3532866,3820968⟩,
  ⟨3532828,3820935⟩,
  ⟨3532791,3820902⟩,
  ⟨3532754,3820869⟩,
  ⟨3532717,3820836⟩,
  ⟨3532680,3820803⟩,
  ⟨3532643,3820770⟩,
  ⟨3532606,3820737⟩,
  ⟨3532569,3820704⟩,
  ⟨3532532,3820671⟩,
  ⟨3532495,3820638⟩,
  ⟨3532457,3820604⟩,
  ⟨3532420,3820571⟩,
  ⟨3532383,3820538⟩,
  ⟨3532346,3820505⟩,
  ⟨3532309,3820472⟩,
  ⟨3532272,3820439⟩,
  ⟨3532235,3820406⟩,
  ⟨3532198,3820373⟩,
  ⟨3532161,3820340⟩,
  ⟨3532124,3820307⟩,
  ⟨3532087,3820274⟩,
  ⟨3532050,3820241⟩,
  ⟨3532012,3820208⟩,
  ⟨3531975,3820175⟩
]

theorem screenB552400Block14912_14944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14912 screenB552400Boundary14944 screenB552400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14912 screenB552400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14944_14976 : List CellEndpoint := [
  ⟨3531938,3820142⟩,
  ⟨3531901,3820109⟩,
  ⟨3531864,3820076⟩,
  ⟨3531827,3820043⟩,
  ⟨3531790,3820010⟩,
  ⟨3531753,3819977⟩,
  ⟨3531716,3819944⟩,
  ⟨3531679,3819911⟩,
  ⟨3531642,3819878⟩,
  ⟨3531605,3819845⟩,
  ⟨3531568,3819812⟩,
  ⟨3531531,3819779⟩,
  ⟨3531494,3819746⟩,
  ⟨3531457,3819713⟩,
  ⟨3531420,3819680⟩,
  ⟨3531383,3819647⟩,
  ⟨3531346,3819614⟩,
  ⟨3531309,3819581⟩,
  ⟨3531272,3819548⟩,
  ⟨3531235,3819515⟩,
  ⟨3531197,3819482⟩,
  ⟨3531160,3819449⟩,
  ⟨3531123,3819416⟩,
  ⟨3531086,3819383⟩,
  ⟨3531049,3819351⟩,
  ⟨3531012,3819318⟩,
  ⟨3530975,3819285⟩,
  ⟨3530938,3819252⟩,
  ⟨3530901,3819219⟩,
  ⟨3530864,3819186⟩,
  ⟨3530827,3819153⟩,
  ⟨3530790,3819120⟩
]

theorem screenB552400Block14944_14976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14944 screenB552400Boundary14976 screenB552400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14944 screenB552400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14976_15008 : List CellEndpoint := [
  ⟨3530753,3819087⟩,
  ⟨3530716,3819054⟩,
  ⟨3530679,3819021⟩,
  ⟨3530642,3818988⟩,
  ⟨3530605,3818955⟩,
  ⟨3530568,3818922⟩,
  ⟨3530531,3818889⟩,
  ⟨3530494,3818856⟩,
  ⟨3530457,3818823⟩,
  ⟨3530420,3818790⟩,
  ⟨3530383,3818758⟩,
  ⟨3530346,3818725⟩,
  ⟨3530309,3818692⟩,
  ⟨3530272,3818659⟩,
  ⟨3530236,3818626⟩,
  ⟨3530199,3818593⟩,
  ⟨3530162,3818560⟩,
  ⟨3530125,3818527⟩,
  ⟨3530088,3818494⟩,
  ⟨3530051,3818461⟩,
  ⟨3530014,3818428⟩,
  ⟨3529977,3818395⟩,
  ⟨3529940,3818363⟩,
  ⟨3529903,3818330⟩,
  ⟨3529866,3818297⟩,
  ⟨3529829,3818264⟩,
  ⟨3529792,3818231⟩,
  ⟨3529755,3818198⟩,
  ⟨3529718,3818165⟩,
  ⟨3529681,3818132⟩,
  ⟨3529644,3818099⟩,
  ⟨3529607,3818066⟩
]

theorem screenB552400Block14976_15008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14976 screenB552400Boundary15008 screenB552400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14976 screenB552400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15008_15040 : List CellEndpoint := [
  ⟨3529570,3818034⟩,
  ⟨3529533,3818001⟩,
  ⟨3529496,3817968⟩,
  ⟨3529460,3817935⟩,
  ⟨3529423,3817902⟩,
  ⟨3529386,3817869⟩,
  ⟨3529349,3817836⟩,
  ⟨3529312,3817803⟩,
  ⟨3529275,3817771⟩,
  ⟨3529238,3817738⟩,
  ⟨3529201,3817705⟩,
  ⟨3529164,3817672⟩,
  ⟨3529127,3817639⟩,
  ⟨3529090,3817606⟩,
  ⟨3529053,3817573⟩,
  ⟨3529016,3817541⟩,
  ⟨3528980,3817508⟩,
  ⟨3528943,3817475⟩,
  ⟨3528906,3817442⟩,
  ⟨3528869,3817409⟩,
  ⟨3528832,3817376⟩,
  ⟨3528795,3817343⟩,
  ⟨3528758,3817311⟩,
  ⟨3528721,3817278⟩,
  ⟨3528684,3817245⟩,
  ⟨3528647,3817212⟩,
  ⟨3528610,3817179⟩,
  ⟨3528574,3817146⟩,
  ⟨3528537,3817114⟩,
  ⟨3528500,3817081⟩,
  ⟨3528463,3817048⟩,
  ⟨3528426,3817015⟩
]

theorem screenB552400Block15008_15040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15008 screenB552400Boundary15040 screenB552400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15008 screenB552400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15040_15072 : List CellEndpoint := [
  ⟨3528389,3816982⟩,
  ⟨3528352,3816949⟩,
  ⟨3528315,3816917⟩,
  ⟨3528279,3816884⟩,
  ⟨3528242,3816851⟩,
  ⟨3528205,3816818⟩,
  ⟨3528168,3816785⟩,
  ⟨3528131,3816753⟩,
  ⟨3528094,3816720⟩,
  ⟨3528057,3816687⟩,
  ⟨3528020,3816654⟩,
  ⟨3527984,3816621⟩,
  ⟨3527947,3816589⟩,
  ⟨3527910,3816556⟩,
  ⟨3527873,3816523⟩,
  ⟨3527836,3816490⟩,
  ⟨3527799,3816457⟩,
  ⟨3527762,3816425⟩,
  ⟨3527726,3816392⟩,
  ⟨3527689,3816359⟩,
  ⟨3527652,3816326⟩,
  ⟨3527615,3816293⟩,
  ⟨3527578,3816261⟩,
  ⟨3527541,3816228⟩,
  ⟨3527505,3816195⟩,
  ⟨3527468,3816162⟩,
  ⟨3527431,3816130⟩,
  ⟨3527394,3816097⟩,
  ⟨3527357,3816064⟩,
  ⟨3527320,3816031⟩,
  ⟨3527284,3815998⟩,
  ⟨3527247,3815966⟩
]

theorem screenB552400Block15040_15072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15040 screenB552400Boundary15072 screenB552400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15040 screenB552400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15072_15104 : List CellEndpoint := [
  ⟨3527210,3815933⟩,
  ⟨3527173,3815900⟩,
  ⟨3527136,3815867⟩,
  ⟨3527099,3815835⟩,
  ⟨3527063,3815802⟩,
  ⟨3527026,3815769⟩,
  ⟨3526989,3815736⟩,
  ⟨3526952,3815704⟩,
  ⟨3526915,3815671⟩,
  ⟨3526879,3815638⟩,
  ⟨3526842,3815605⟩,
  ⟨3526805,3815573⟩,
  ⟨3526768,3815540⟩,
  ⟨3526731,3815507⟩,
  ⟨3526695,3815474⟩,
  ⟨3526658,3815442⟩,
  ⟨3526621,3815409⟩,
  ⟨3526584,3815376⟩,
  ⟨3526548,3815344⟩,
  ⟨3526511,3815311⟩,
  ⟨3526474,3815278⟩,
  ⟨3526437,3815245⟩,
  ⟨3526400,3815213⟩,
  ⟨3526364,3815180⟩,
  ⟨3526327,3815147⟩,
  ⟨3526290,3815115⟩,
  ⟨3526253,3815082⟩,
  ⟨3526217,3815049⟩,
  ⟨3526180,3815016⟩,
  ⟨3526143,3814984⟩,
  ⟨3526106,3814951⟩,
  ⟨3526069,3814918⟩
]

theorem screenB552400Block15072_15104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15072 screenB552400Boundary15104 screenB552400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15072 screenB552400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15104_15136 : List CellEndpoint := [
  ⟨3526033,3814886⟩,
  ⟨3525996,3814853⟩,
  ⟨3525959,3814820⟩,
  ⟨3525922,3814787⟩,
  ⟨3525886,3814755⟩,
  ⟨3525849,3814722⟩,
  ⟨3525812,3814689⟩,
  ⟨3525775,3814657⟩,
  ⟨3525739,3814624⟩,
  ⟨3525702,3814591⟩,
  ⟨3525665,3814559⟩,
  ⟨3525628,3814526⟩,
  ⟨3525592,3814493⟩,
  ⟨3525555,3814461⟩,
  ⟨3525518,3814428⟩,
  ⟨3525482,3814395⟩,
  ⟨3525445,3814363⟩,
  ⟨3525408,3814330⟩,
  ⟨3525371,3814297⟩,
  ⟨3525335,3814265⟩,
  ⟨3525298,3814232⟩,
  ⟨3525261,3814199⟩,
  ⟨3525224,3814167⟩,
  ⟨3525188,3814134⟩,
  ⟨3525151,3814101⟩,
  ⟨3525114,3814069⟩,
  ⟨3525078,3814036⟩,
  ⟨3525041,3814003⟩,
  ⟨3525004,3813971⟩,
  ⟨3524967,3813938⟩,
  ⟨3524931,3813905⟩,
  ⟨3524894,3813873⟩
]

theorem screenB552400Block15104_15136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15104 screenB552400Boundary15136 screenB552400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15104 screenB552400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15136_15168 : List CellEndpoint := [
  ⟨3524857,3813840⟩,
  ⟨3524821,3813808⟩,
  ⟨3524784,3813775⟩,
  ⟨3524747,3813742⟩,
  ⟨3524711,3813710⟩,
  ⟨3524674,3813677⟩,
  ⟨3524637,3813644⟩,
  ⟨3524601,3813612⟩,
  ⟨3524564,3813579⟩,
  ⟨3524527,3813547⟩,
  ⟨3524490,3813514⟩,
  ⟨3524454,3813481⟩,
  ⟨3524417,3813449⟩,
  ⟨3524380,3813416⟩,
  ⟨3524344,3813383⟩,
  ⟨3524307,3813351⟩,
  ⟨3524270,3813318⟩,
  ⟨3524234,3813286⟩,
  ⟨3524197,3813253⟩,
  ⟨3524160,3813220⟩,
  ⟨3524124,3813188⟩,
  ⟨3524087,3813155⟩,
  ⟨3524050,3813123⟩,
  ⟨3524014,3813090⟩,
  ⟨3523977,3813057⟩,
  ⟨3523941,3813025⟩,
  ⟨3523904,3812992⟩,
  ⟨3523867,3812960⟩,
  ⟨3523831,3812927⟩,
  ⟨3523794,3812894⟩,
  ⟨3523757,3812862⟩,
  ⟨3523721,3812829⟩
]

theorem screenB552400Block15136_15168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15136 screenB552400Boundary15168 screenB552400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15136 screenB552400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15168_15200 : List CellEndpoint := [
  ⟨3523684,3812797⟩,
  ⟨3523647,3812764⟩,
  ⟨3523611,3812732⟩,
  ⟨3523574,3812699⟩,
  ⟨3523537,3812666⟩,
  ⟨3523501,3812634⟩,
  ⟨3523464,3812601⟩,
  ⟨3523428,3812569⟩,
  ⟨3523391,3812536⟩,
  ⟨3523354,3812504⟩,
  ⟨3523318,3812471⟩,
  ⟨3523281,3812438⟩,
  ⟨3523244,3812406⟩,
  ⟨3523208,3812373⟩,
  ⟨3523171,3812341⟩,
  ⟨3523135,3812308⟩,
  ⟨3523098,3812276⟩,
  ⟨3523061,3812243⟩,
  ⟨3523025,3812211⟩,
  ⟨3522988,3812178⟩,
  ⟨3522952,3812146⟩,
  ⟨3522915,3812113⟩,
  ⟨3522878,3812080⟩,
  ⟨3522842,3812048⟩,
  ⟨3522805,3812015⟩,
  ⟨3522769,3811983⟩,
  ⟨3522732,3811950⟩,
  ⟨3522695,3811918⟩,
  ⟨3522659,3811885⟩,
  ⟨3522622,3811853⟩,
  ⟨3522586,3811820⟩,
  ⟨3522549,3811788⟩
]

theorem screenB552400Block15168_15200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15168 screenB552400Boundary15200 screenB552400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15168 screenB552400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15200_15232 : List CellEndpoint := [
  ⟨3522512,3811755⟩,
  ⟨3522476,3811723⟩,
  ⟨3522439,3811690⟩,
  ⟨3522403,3811658⟩,
  ⟨3522366,3811625⟩,
  ⟨3522330,3811593⟩,
  ⟨3522293,3811560⟩,
  ⟨3522256,3811528⟩,
  ⟨3522220,3811495⟩,
  ⟨3522183,3811463⟩,
  ⟨3522147,3811430⟩,
  ⟨3522110,3811398⟩,
  ⟨3522074,3811365⟩,
  ⟨3522037,3811333⟩,
  ⟨3522001,3811300⟩,
  ⟨3521964,3811268⟩,
  ⟨3521927,3811235⟩,
  ⟨3521891,3811203⟩,
  ⟨3521854,3811170⟩,
  ⟨3521818,3811138⟩,
  ⟨3521781,3811105⟩,
  ⟨3521745,3811073⟩,
  ⟨3521708,3811040⟩,
  ⟨3521672,3811008⟩,
  ⟨3521635,3810975⟩,
  ⟨3521599,3810943⟩,
  ⟨3521562,3810910⟩,
  ⟨3521526,3810878⟩,
  ⟨3521489,3810845⟩,
  ⟨3521452,3810813⟩,
  ⟨3521416,3810781⟩,
  ⟨3521379,3810748⟩
]

theorem screenB552400Block15200_15232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15200 screenB552400Boundary15232 screenB552400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15200 screenB552400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15232_15264 : List CellEndpoint := [
  ⟨3521343,3810716⟩,
  ⟨3521306,3810683⟩,
  ⟨3521270,3810651⟩,
  ⟨3521233,3810618⟩,
  ⟨3521197,3810586⟩,
  ⟨3521160,3810553⟩,
  ⟨3521124,3810521⟩,
  ⟨3521087,3810488⟩,
  ⟨3521051,3810456⟩,
  ⟨3521014,3810424⟩,
  ⟨3520978,3810391⟩,
  ⟨3520941,3810359⟩,
  ⟨3520905,3810326⟩,
  ⟨3520868,3810294⟩,
  ⟨3520832,3810261⟩,
  ⟨3520795,3810229⟩,
  ⟨3520759,3810197⟩,
  ⟨3520722,3810164⟩,
  ⟨3520686,3810132⟩,
  ⟨3520649,3810099⟩,
  ⟨3520613,3810067⟩,
  ⟨3520576,3810034⟩,
  ⟨3520540,3810002⟩,
  ⟨3520503,3809970⟩,
  ⟨3520467,3809937⟩,
  ⟨3520431,3809905⟩,
  ⟨3520394,3809872⟩,
  ⟨3520358,3809840⟩,
  ⟨3520321,3809808⟩,
  ⟨3520285,3809775⟩,
  ⟨3520248,3809743⟩,
  ⟨3520212,3809710⟩
]

theorem screenB552400Block15232_15264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15232 screenB552400Boundary15264 screenB552400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15232 screenB552400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15264_15296 : List CellEndpoint := [
  ⟨3520175,3809678⟩,
  ⟨3520139,3809646⟩,
  ⟨3520102,3809613⟩,
  ⟨3520066,3809581⟩,
  ⟨3520029,3809548⟩,
  ⟨3519993,3809516⟩,
  ⟨3519957,3809484⟩,
  ⟨3519920,3809451⟩,
  ⟨3519884,3809419⟩,
  ⟨3519847,3809386⟩,
  ⟨3519811,3809354⟩,
  ⟨3519774,3809322⟩,
  ⟨3519738,3809289⟩,
  ⟨3519701,3809257⟩,
  ⟨3519665,3809225⟩,
  ⟨3519629,3809192⟩,
  ⟨3519592,3809160⟩,
  ⟨3519556,3809128⟩,
  ⟨3519519,3809095⟩,
  ⟨3519483,3809063⟩,
  ⟨3519446,3809030⟩,
  ⟨3519410,3808998⟩,
  ⟨3519374,3808966⟩,
  ⟨3519337,3808933⟩,
  ⟨3519301,3808901⟩,
  ⟨3519264,3808869⟩,
  ⟨3519228,3808836⟩,
  ⟨3519192,3808804⟩,
  ⟨3519155,3808772⟩,
  ⟨3519119,3808739⟩,
  ⟨3519082,3808707⟩,
  ⟨3519046,3808675⟩
]

theorem screenB552400Block15264_15296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15264 screenB552400Boundary15296 screenB552400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15264 screenB552400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15296_15328 : List CellEndpoint := [
  ⟨3519010,3808642⟩,
  ⟨3518973,3808610⟩,
  ⟨3518937,3808578⟩,
  ⟨3518900,3808545⟩,
  ⟨3518864,3808513⟩,
  ⟨3518828,3808481⟩,
  ⟨3518791,3808448⟩,
  ⟨3518755,3808416⟩,
  ⟨3518718,3808384⟩,
  ⟨3518682,3808351⟩,
  ⟨3518646,3808319⟩,
  ⟨3518609,3808287⟩,
  ⟨3518573,3808254⟩,
  ⟨3518536,3808222⟩,
  ⟨3518500,3808190⟩,
  ⟨3518464,3808157⟩,
  ⟨3518427,3808125⟩,
  ⟨3518391,3808093⟩,
  ⟨3518355,3808061⟩,
  ⟨3518318,3808028⟩,
  ⟨3518282,3807996⟩,
  ⟨3518246,3807964⟩,
  ⟨3518209,3807931⟩,
  ⟨3518173,3807899⟩,
  ⟨3518136,3807867⟩,
  ⟨3518100,3807834⟩,
  ⟨3518064,3807802⟩,
  ⟨3518027,3807770⟩,
  ⟨3517991,3807738⟩,
  ⟨3517955,3807705⟩,
  ⟨3517918,3807673⟩,
  ⟨3517882,3807641⟩
]

theorem screenB552400Block15296_15328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15296 screenB552400Boundary15328 screenB552400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15296 screenB552400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15328_15360 : List CellEndpoint := [
  ⟨3517846,3807608⟩,
  ⟨3517809,3807576⟩,
  ⟨3517773,3807544⟩,
  ⟨3517737,3807512⟩,
  ⟨3517700,3807479⟩,
  ⟨3517664,3807447⟩,
  ⟨3517628,3807415⟩,
  ⟨3517591,3807383⟩,
  ⟨3517555,3807350⟩,
  ⟨3517519,3807318⟩,
  ⟨3517482,3807286⟩,
  ⟨3517446,3807254⟩,
  ⟨3517410,3807221⟩,
  ⟨3517373,3807189⟩,
  ⟨3517337,3807157⟩,
  ⟨3517301,3807125⟩,
  ⟨3517264,3807092⟩,
  ⟨3517228,3807060⟩,
  ⟨3517192,3807028⟩,
  ⟨3517155,3806996⟩,
  ⟨3517119,3806963⟩,
  ⟨3517083,3806931⟩,
  ⟨3517047,3806899⟩,
  ⟨3517010,3806867⟩,
  ⟨3516974,3806834⟩,
  ⟨3516938,3806802⟩,
  ⟨3516901,3806770⟩,
  ⟨3516865,3806738⟩,
  ⟨3516829,3806705⟩,
  ⟨3516792,3806673⟩,
  ⟨3516756,3806641⟩,
  ⟨3516720,3806609⟩
]

theorem screenB552400Block15328_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15328 screenB552400Boundary15360 screenB552400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15328 screenB552400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14336_14400 : List CellEndpoint := screenB552400Rows14336_14368++screenB552400Rows14368_14400
theorem screenB552400Block14336_14400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary14400 screenB552400Rows14336_14400 :=
  screenB552400Block14336_14368.append screenB552400Block14368_14400

def screenB552400Rows14400_14464 : List CellEndpoint := screenB552400Rows14400_14432++screenB552400Rows14432_14464
theorem screenB552400Block14400_14464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14400 screenB552400Boundary14464 screenB552400Rows14400_14464 :=
  screenB552400Block14400_14432.append screenB552400Block14432_14464

def screenB552400Rows14336_14464 : List CellEndpoint := screenB552400Rows14336_14400++screenB552400Rows14400_14464
theorem screenB552400Block14336_14464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary14464 screenB552400Rows14336_14464 :=
  screenB552400Block14336_14400.append screenB552400Block14400_14464

def screenB552400Rows14464_14528 : List CellEndpoint := screenB552400Rows14464_14496++screenB552400Rows14496_14528
theorem screenB552400Block14464_14528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14464 screenB552400Boundary14528 screenB552400Rows14464_14528 :=
  screenB552400Block14464_14496.append screenB552400Block14496_14528

def screenB552400Rows14528_14592 : List CellEndpoint := screenB552400Rows14528_14560++screenB552400Rows14560_14592
theorem screenB552400Block14528_14592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14528 screenB552400Boundary14592 screenB552400Rows14528_14592 :=
  screenB552400Block14528_14560.append screenB552400Block14560_14592

def screenB552400Rows14464_14592 : List CellEndpoint := screenB552400Rows14464_14528++screenB552400Rows14528_14592
theorem screenB552400Block14464_14592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14464 screenB552400Boundary14592 screenB552400Rows14464_14592 :=
  screenB552400Block14464_14528.append screenB552400Block14528_14592

def screenB552400Rows14336_14592 : List CellEndpoint := screenB552400Rows14336_14464++screenB552400Rows14464_14592
theorem screenB552400Block14336_14592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary14592 screenB552400Rows14336_14592 :=
  screenB552400Block14336_14464.append screenB552400Block14464_14592

def screenB552400Rows14592_14656 : List CellEndpoint := screenB552400Rows14592_14624++screenB552400Rows14624_14656
theorem screenB552400Block14592_14656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14592 screenB552400Boundary14656 screenB552400Rows14592_14656 :=
  screenB552400Block14592_14624.append screenB552400Block14624_14656

def screenB552400Rows14656_14720 : List CellEndpoint := screenB552400Rows14656_14688++screenB552400Rows14688_14720
theorem screenB552400Block14656_14720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14656 screenB552400Boundary14720 screenB552400Rows14656_14720 :=
  screenB552400Block14656_14688.append screenB552400Block14688_14720

def screenB552400Rows14592_14720 : List CellEndpoint := screenB552400Rows14592_14656++screenB552400Rows14656_14720
theorem screenB552400Block14592_14720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14592 screenB552400Boundary14720 screenB552400Rows14592_14720 :=
  screenB552400Block14592_14656.append screenB552400Block14656_14720

def screenB552400Rows14720_14784 : List CellEndpoint := screenB552400Rows14720_14752++screenB552400Rows14752_14784
theorem screenB552400Block14720_14784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14720 screenB552400Boundary14784 screenB552400Rows14720_14784 :=
  screenB552400Block14720_14752.append screenB552400Block14752_14784

def screenB552400Rows14784_14848 : List CellEndpoint := screenB552400Rows14784_14816++screenB552400Rows14816_14848
theorem screenB552400Block14784_14848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14784 screenB552400Boundary14848 screenB552400Rows14784_14848 :=
  screenB552400Block14784_14816.append screenB552400Block14816_14848

def screenB552400Rows14720_14848 : List CellEndpoint := screenB552400Rows14720_14784++screenB552400Rows14784_14848
theorem screenB552400Block14720_14848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14720 screenB552400Boundary14848 screenB552400Rows14720_14848 :=
  screenB552400Block14720_14784.append screenB552400Block14784_14848

def screenB552400Rows14592_14848 : List CellEndpoint := screenB552400Rows14592_14720++screenB552400Rows14720_14848
theorem screenB552400Block14592_14848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14592 screenB552400Boundary14848 screenB552400Rows14592_14848 :=
  screenB552400Block14592_14720.append screenB552400Block14720_14848

def screenB552400Rows14336_14848 : List CellEndpoint := screenB552400Rows14336_14592++screenB552400Rows14592_14848
theorem screenB552400Block14336_14848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary14848 screenB552400Rows14336_14848 :=
  screenB552400Block14336_14592.append screenB552400Block14592_14848

def screenB552400Rows14848_14912 : List CellEndpoint := screenB552400Rows14848_14880++screenB552400Rows14880_14912
theorem screenB552400Block14848_14912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14848 screenB552400Boundary14912 screenB552400Rows14848_14912 :=
  screenB552400Block14848_14880.append screenB552400Block14880_14912

def screenB552400Rows14912_14976 : List CellEndpoint := screenB552400Rows14912_14944++screenB552400Rows14944_14976
theorem screenB552400Block14912_14976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14912 screenB552400Boundary14976 screenB552400Rows14912_14976 :=
  screenB552400Block14912_14944.append screenB552400Block14944_14976

def screenB552400Rows14848_14976 : List CellEndpoint := screenB552400Rows14848_14912++screenB552400Rows14912_14976
theorem screenB552400Block14848_14976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14848 screenB552400Boundary14976 screenB552400Rows14848_14976 :=
  screenB552400Block14848_14912.append screenB552400Block14912_14976

def screenB552400Rows14976_15040 : List CellEndpoint := screenB552400Rows14976_15008++screenB552400Rows15008_15040
theorem screenB552400Block14976_15040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14976 screenB552400Boundary15040 screenB552400Rows14976_15040 :=
  screenB552400Block14976_15008.append screenB552400Block15008_15040

def screenB552400Rows15040_15104 : List CellEndpoint := screenB552400Rows15040_15072++screenB552400Rows15072_15104
theorem screenB552400Block15040_15104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15040 screenB552400Boundary15104 screenB552400Rows15040_15104 :=
  screenB552400Block15040_15072.append screenB552400Block15072_15104

def screenB552400Rows14976_15104 : List CellEndpoint := screenB552400Rows14976_15040++screenB552400Rows15040_15104
theorem screenB552400Block14976_15104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14976 screenB552400Boundary15104 screenB552400Rows14976_15104 :=
  screenB552400Block14976_15040.append screenB552400Block15040_15104

def screenB552400Rows14848_15104 : List CellEndpoint := screenB552400Rows14848_14976++screenB552400Rows14976_15104
theorem screenB552400Block14848_15104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14848 screenB552400Boundary15104 screenB552400Rows14848_15104 :=
  screenB552400Block14848_14976.append screenB552400Block14976_15104

def screenB552400Rows15104_15168 : List CellEndpoint := screenB552400Rows15104_15136++screenB552400Rows15136_15168
theorem screenB552400Block15104_15168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15104 screenB552400Boundary15168 screenB552400Rows15104_15168 :=
  screenB552400Block15104_15136.append screenB552400Block15136_15168

def screenB552400Rows15168_15232 : List CellEndpoint := screenB552400Rows15168_15200++screenB552400Rows15200_15232
theorem screenB552400Block15168_15232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15168 screenB552400Boundary15232 screenB552400Rows15168_15232 :=
  screenB552400Block15168_15200.append screenB552400Block15200_15232

def screenB552400Rows15104_15232 : List CellEndpoint := screenB552400Rows15104_15168++screenB552400Rows15168_15232
theorem screenB552400Block15104_15232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15104 screenB552400Boundary15232 screenB552400Rows15104_15232 :=
  screenB552400Block15104_15168.append screenB552400Block15168_15232

def screenB552400Rows15232_15296 : List CellEndpoint := screenB552400Rows15232_15264++screenB552400Rows15264_15296
theorem screenB552400Block15232_15296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15232 screenB552400Boundary15296 screenB552400Rows15232_15296 :=
  screenB552400Block15232_15264.append screenB552400Block15264_15296

def screenB552400Rows15296_15360 : List CellEndpoint := screenB552400Rows15296_15328++screenB552400Rows15328_15360
theorem screenB552400Block15296_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15296 screenB552400Boundary15360 screenB552400Rows15296_15360 :=
  screenB552400Block15296_15328.append screenB552400Block15328_15360

def screenB552400Rows15232_15360 : List CellEndpoint := screenB552400Rows15232_15296++screenB552400Rows15296_15360
theorem screenB552400Block15232_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15232 screenB552400Boundary15360 screenB552400Rows15232_15360 :=
  screenB552400Block15232_15296.append screenB552400Block15296_15360

def screenB552400Rows15104_15360 : List CellEndpoint := screenB552400Rows15104_15232++screenB552400Rows15232_15360
theorem screenB552400Block15104_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15104 screenB552400Boundary15360 screenB552400Rows15104_15360 :=
  screenB552400Block15104_15232.append screenB552400Block15232_15360

def screenB552400Rows14848_15360 : List CellEndpoint := screenB552400Rows14848_15104++screenB552400Rows15104_15360
theorem screenB552400Block14848_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14848 screenB552400Boundary15360 screenB552400Rows14848_15360 :=
  screenB552400Block14848_15104.append screenB552400Block15104_15360

def screenB552400Rows14336_15360 : List CellEndpoint := screenB552400Rows14336_14848++screenB552400Rows14848_15360
theorem screenB552400Block14336_15360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary15360 screenB552400Rows14336_15360 :=
  screenB552400Block14336_14848.append screenB552400Block14848_15360

end V8.RealModel.ScreenGrid
