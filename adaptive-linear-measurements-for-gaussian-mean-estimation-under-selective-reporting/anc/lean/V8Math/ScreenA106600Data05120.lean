import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows05120_05152 : List CellEndpoint := [
  ⟨3643530,3917220⟩,
  ⟨3643430,3917126⟩,
  ⟨3643329,3917032⟩,
  ⟨3643229,3916938⟩,
  ⟨3643128,3916844⟩,
  ⟨3643028,3916749⟩,
  ⟨3642927,3916655⟩,
  ⟨3642827,3916561⟩,
  ⟨3642726,3916467⟩,
  ⟨3642626,3916373⟩,
  ⟨3642525,3916279⟩,
  ⟨3642425,3916185⟩,
  ⟨3642324,3916091⟩,
  ⟨3642224,3915997⟩,
  ⟨3642124,3915903⟩,
  ⟨3642023,3915809⟩,
  ⟨3641923,3915715⟩,
  ⟨3641823,3915621⟩,
  ⟨3641723,3915527⟩,
  ⟨3641622,3915433⟩,
  ⟨3641522,3915340⟩,
  ⟨3641422,3915246⟩,
  ⟨3641322,3915152⟩,
  ⟨3641221,3915058⟩,
  ⟨3641121,3914964⟩,
  ⟨3641021,3914870⟩,
  ⟨3640921,3914777⟩,
  ⟨3640821,3914683⟩,
  ⟨3640721,3914589⟩,
  ⟨3640620,3914495⟩,
  ⟨3640520,3914402⟩,
  ⟨3640420,3914308⟩
]

theorem screenA106600Block05120_05152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary05152 screenA106600Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5120 screenA106600Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05152_05184 : List CellEndpoint := [
  ⟨3640320,3914214⟩,
  ⟨3640220,3914121⟩,
  ⟨3640120,3914027⟩,
  ⟨3640020,3913933⟩,
  ⟨3639920,3913840⟩,
  ⟨3639820,3913746⟩,
  ⟨3639720,3913652⟩,
  ⟨3639620,3913559⟩,
  ⟨3639520,3913465⟩,
  ⟨3639420,3913372⟩,
  ⟨3639321,3913278⟩,
  ⟨3639221,3913185⟩,
  ⟨3639121,3913091⟩,
  ⟨3639021,3912998⟩,
  ⟨3638921,3912904⟩,
  ⟨3638821,3912811⟩,
  ⟨3638722,3912717⟩,
  ⟨3638622,3912624⟩,
  ⟨3638522,3912531⟩,
  ⟨3638422,3912437⟩,
  ⟨3638323,3912344⟩,
  ⟨3638223,3912250⟩,
  ⟨3638123,3912157⟩,
  ⟨3638024,3912064⟩,
  ⟨3637924,3911971⟩,
  ⟨3637824,3911877⟩,
  ⟨3637725,3911784⟩,
  ⟨3637625,3911691⟩,
  ⟨3637525,3911597⟩,
  ⟨3637426,3911504⟩,
  ⟨3637326,3911411⟩,
  ⟨3637227,3911318⟩
]

theorem screenA106600Block05152_05184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05152 screenA106600Boundary05184 screenA106600Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5152 screenA106600Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05184_05216 : List CellEndpoint := [
  ⟨3637127,3911225⟩,
  ⟨3637028,3911132⟩,
  ⟨3636928,3911038⟩,
  ⟨3636829,3910945⟩,
  ⟨3636729,3910852⟩,
  ⟨3636630,3910759⟩,
  ⟨3636531,3910666⟩,
  ⟨3636431,3910573⟩,
  ⟨3636332,3910480⟩,
  ⟨3636232,3910387⟩,
  ⟨3636133,3910294⟩,
  ⟨3636034,3910201⟩,
  ⟨3635934,3910108⟩,
  ⟨3635835,3910015⟩,
  ⟨3635736,3909922⟩,
  ⟨3635637,3909829⟩,
  ⟨3635537,3909736⟩,
  ⟨3635438,3909643⟩,
  ⟨3635339,3909550⟩,
  ⟨3635240,3909457⟩,
  ⟨3635140,3909365⟩,
  ⟨3635041,3909272⟩,
  ⟨3634942,3909179⟩,
  ⟨3634843,3909086⟩,
  ⟨3634744,3908993⟩,
  ⟨3634645,3908901⟩,
  ⟨3634546,3908808⟩,
  ⟨3634447,3908715⟩,
  ⟨3634348,3908622⟩,
  ⟨3634249,3908530⟩,
  ⟨3634149,3908437⟩,
  ⟨3634050,3908344⟩
]

theorem screenA106600Block05184_05216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05184 screenA106600Boundary05216 screenA106600Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5184 screenA106600Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05216_05248 : List CellEndpoint := [
  ⟨3633951,3908252⟩,
  ⟨3633853,3908159⟩,
  ⟨3633754,3908066⟩,
  ⟨3633655,3907974⟩,
  ⟨3633556,3907881⟩,
  ⟨3633457,3907788⟩,
  ⟨3633358,3907696⟩,
  ⟨3633259,3907603⟩,
  ⟨3633160,3907511⟩,
  ⟨3633061,3907418⟩,
  ⟨3632963,3907326⟩,
  ⟨3632864,3907233⟩,
  ⟨3632765,3907141⟩,
  ⟨3632666,3907048⟩,
  ⟨3632567,3906956⟩,
  ⟨3632469,3906863⟩,
  ⟨3632370,3906771⟩,
  ⟨3632271,3906679⟩,
  ⟨3632173,3906586⟩,
  ⟨3632074,3906494⟩,
  ⟨3631975,3906402⟩,
  ⟨3631877,3906309⟩,
  ⟨3631778,3906217⟩,
  ⟨3631679,3906125⟩,
  ⟨3631581,3906032⟩,
  ⟨3631482,3905940⟩,
  ⟨3631384,3905848⟩,
  ⟨3631285,3905756⟩,
  ⟨3631186,3905663⟩,
  ⟨3631088,3905571⟩,
  ⟨3630989,3905479⟩,
  ⟨3630891,3905387⟩
]

theorem screenA106600Block05216_05248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05216 screenA106600Boundary05248 screenA106600Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5216 screenA106600Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05248_05280 : List CellEndpoint := [
  ⟨3630793,3905295⟩,
  ⟨3630694,3905202⟩,
  ⟨3630596,3905110⟩,
  ⟨3630497,3905018⟩,
  ⟨3630399,3904926⟩,
  ⟨3630300,3904834⟩,
  ⟨3630202,3904742⟩,
  ⟨3630104,3904650⟩,
  ⟨3630005,3904558⟩,
  ⟨3629907,3904466⟩,
  ⟨3629809,3904374⟩,
  ⟨3629710,3904282⟩,
  ⟨3629612,3904190⟩,
  ⟨3629514,3904098⟩,
  ⟨3629416,3904006⟩,
  ⟨3629317,3903914⟩,
  ⟨3629219,3903822⟩,
  ⟨3629121,3903730⟩,
  ⟨3629023,3903638⟩,
  ⟨3628925,3903546⟩,
  ⟨3628827,3903455⟩,
  ⟨3628728,3903363⟩,
  ⟨3628630,3903271⟩,
  ⟨3628532,3903179⟩,
  ⟨3628434,3903087⟩,
  ⟨3628336,3902996⟩,
  ⟨3628238,3902904⟩,
  ⟨3628140,3902812⟩,
  ⟨3628042,3902720⟩,
  ⟨3627944,3902629⟩,
  ⟨3627846,3902537⟩,
  ⟨3627748,3902445⟩
]

theorem screenA106600Block05248_05280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05248 screenA106600Boundary05280 screenA106600Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5248 screenA106600Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05280_05312 : List CellEndpoint := [
  ⟨3627650,3902354⟩,
  ⟨3627552,3902262⟩,
  ⟨3627454,3902170⟩,
  ⟨3627356,3902079⟩,
  ⟨3627258,3901987⟩,
  ⟨3627161,3901895⟩,
  ⟨3627063,3901804⟩,
  ⟨3626965,3901712⟩,
  ⟨3626867,3901621⟩,
  ⟨3626769,3901529⟩,
  ⟨3626671,3901438⟩,
  ⟨3626574,3901346⟩,
  ⟨3626476,3901255⟩,
  ⟨3626378,3901163⟩,
  ⟨3626280,3901072⟩,
  ⟨3626183,3900980⟩,
  ⟨3626085,3900889⟩,
  ⟨3625987,3900798⟩,
  ⟨3625890,3900706⟩,
  ⟨3625792,3900615⟩,
  ⟨3625694,3900523⟩,
  ⟨3625597,3900432⟩,
  ⟨3625499,3900341⟩,
  ⟨3625402,3900249⟩,
  ⟨3625304,3900158⟩,
  ⟨3625207,3900067⟩,
  ⟨3625109,3899976⟩,
  ⟨3625012,3899884⟩,
  ⟨3624914,3899793⟩,
  ⟨3624817,3899702⟩,
  ⟨3624719,3899611⟩,
  ⟨3624622,3899520⟩
]

theorem screenA106600Block05280_05312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05280 screenA106600Boundary05312 screenA106600Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5280 screenA106600Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05312_05344 : List CellEndpoint := [
  ⟨3624524,3899428⟩,
  ⟨3624427,3899337⟩,
  ⟨3624329,3899246⟩,
  ⟨3624232,3899155⟩,
  ⟨3624135,3899064⟩,
  ⟨3624037,3898973⟩,
  ⟨3623940,3898882⟩,
  ⟨3623843,3898791⟩,
  ⟨3623745,3898700⟩,
  ⟨3623648,3898608⟩,
  ⟨3623551,3898517⟩,
  ⟨3623453,3898426⟩,
  ⟨3623356,3898335⟩,
  ⟨3623259,3898244⟩,
  ⟨3623162,3898154⟩,
  ⟨3623065,3898063⟩,
  ⟨3622967,3897972⟩,
  ⟨3622870,3897881⟩,
  ⟨3622773,3897790⟩,
  ⟨3622676,3897699⟩,
  ⟨3622579,3897608⟩,
  ⟨3622482,3897517⟩,
  ⟨3622385,3897426⟩,
  ⟨3622287,3897336⟩,
  ⟨3622190,3897245⟩,
  ⟨3622093,3897154⟩,
  ⟨3621996,3897063⟩,
  ⟨3621899,3896972⟩,
  ⟨3621802,3896882⟩,
  ⟨3621705,3896791⟩,
  ⟨3621608,3896700⟩,
  ⟨3621511,3896609⟩
]

theorem screenA106600Block05312_05344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05312 screenA106600Boundary05344 screenA106600Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5312 screenA106600Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05344_05376 : List CellEndpoint := [
  ⟨3621415,3896519⟩,
  ⟨3621318,3896428⟩,
  ⟨3621221,3896337⟩,
  ⟨3621124,3896247⟩,
  ⟨3621027,3896156⟩,
  ⟨3620930,3896066⟩,
  ⟨3620833,3895975⟩,
  ⟨3620736,3895884⟩,
  ⟨3620640,3895794⟩,
  ⟨3620543,3895703⟩,
  ⟨3620446,3895613⟩,
  ⟨3620349,3895522⟩,
  ⟨3620253,3895432⟩,
  ⟨3620156,3895341⟩,
  ⟨3620059,3895251⟩,
  ⟨3619962,3895160⟩,
  ⟨3619866,3895070⟩,
  ⟨3619769,3894979⟩,
  ⟨3619672,3894889⟩,
  ⟨3619576,3894799⟩,
  ⟨3619479,3894708⟩,
  ⟨3619383,3894618⟩,
  ⟨3619286,3894527⟩,
  ⟨3619189,3894437⟩,
  ⟨3619093,3894347⟩,
  ⟨3618996,3894256⟩,
  ⟨3618900,3894166⟩,
  ⟨3618803,3894076⟩,
  ⟨3618707,3893986⟩,
  ⟨3618610,3893895⟩,
  ⟨3618514,3893805⟩,
  ⟨3618417,3893715⟩
]

theorem screenA106600Block05344_05376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05344 screenA106600Boundary05376 screenA106600Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5344 screenA106600Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05376_05408 : List CellEndpoint := [
  ⟨3618321,3893625⟩,
  ⟨3618224,3893534⟩,
  ⟨3618128,3893444⟩,
  ⟨3618032,3893354⟩,
  ⟨3617935,3893264⟩,
  ⟨3617839,3893174⟩,
  ⟨3617743,3893084⟩,
  ⟨3617646,3892994⟩,
  ⟨3617550,3892903⟩,
  ⟨3617454,3892813⟩,
  ⟨3617357,3892723⟩,
  ⟨3617261,3892633⟩,
  ⟨3617165,3892543⟩,
  ⟨3617069,3892453⟩,
  ⟨3616972,3892363⟩,
  ⟨3616876,3892273⟩,
  ⟨3616780,3892183⟩,
  ⟨3616684,3892093⟩,
  ⟨3616588,3892003⟩,
  ⟨3616492,3891913⟩,
  ⟨3616395,3891824⟩,
  ⟨3616299,3891734⟩,
  ⟨3616203,3891644⟩,
  ⟨3616107,3891554⟩,
  ⟨3616011,3891464⟩,
  ⟨3615915,3891374⟩,
  ⟨3615819,3891284⟩,
  ⟨3615723,3891195⟩,
  ⟨3615627,3891105⟩,
  ⟨3615531,3891015⟩,
  ⟨3615435,3890925⟩,
  ⟨3615339,3890835⟩
]

theorem screenA106600Block05376_05408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05376 screenA106600Boundary05408 screenA106600Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5376 screenA106600Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05408_05440 : List CellEndpoint := [
  ⟨3615243,3890746⟩,
  ⟨3615147,3890656⟩,
  ⟨3615051,3890566⟩,
  ⟨3614955,3890477⟩,
  ⟨3614859,3890387⟩,
  ⟨3614764,3890297⟩,
  ⟨3614668,3890208⟩,
  ⟨3614572,3890118⟩,
  ⟨3614476,3890028⟩,
  ⟨3614380,3889939⟩,
  ⟨3614285,3889849⟩,
  ⟨3614189,3889760⟩,
  ⟨3614093,3889670⟩,
  ⟨3613997,3889581⟩,
  ⟨3613902,3889491⟩,
  ⟨3613806,3889401⟩,
  ⟨3613710,3889312⟩,
  ⟨3613614,3889222⟩,
  ⟨3613519,3889133⟩,
  ⟨3613423,3889044⟩,
  ⟨3613327,3888954⟩,
  ⟨3613232,3888865⟩,
  ⟨3613136,3888775⟩,
  ⟨3613041,3888686⟩,
  ⟨3612945,3888596⟩,
  ⟨3612850,3888507⟩,
  ⟨3612754,3888418⟩,
  ⟨3612658,3888328⟩,
  ⟨3612563,3888239⟩,
  ⟨3612467,3888150⟩,
  ⟨3612372,3888060⟩,
  ⟨3612277,3887971⟩
]

theorem screenA106600Block05408_05440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05408 screenA106600Boundary05440 screenA106600Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5408 screenA106600Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05440_05472 : List CellEndpoint := [
  ⟨3612181,3887882⟩,
  ⟨3612086,3887793⟩,
  ⟨3611990,3887703⟩,
  ⟨3611895,3887614⟩,
  ⟨3611799,3887525⟩,
  ⟨3611704,3887436⟩,
  ⟨3611609,3887347⟩,
  ⟨3611513,3887257⟩,
  ⟨3611418,3887168⟩,
  ⟨3611323,3887079⟩,
  ⟨3611227,3886990⟩,
  ⟨3611132,3886901⟩,
  ⟨3611037,3886812⟩,
  ⟨3610942,3886723⟩,
  ⟨3610846,3886634⟩,
  ⟨3610751,3886545⟩,
  ⟨3610656,3886456⟩,
  ⟨3610561,3886367⟩,
  ⟨3610465,3886278⟩,
  ⟨3610370,3886189⟩,
  ⟨3610275,3886100⟩,
  ⟨3610180,3886011⟩,
  ⟨3610085,3885922⟩,
  ⟨3609990,3885833⟩,
  ⟨3609895,3885744⟩,
  ⟨3609800,3885655⟩,
  ⟨3609705,3885566⟩,
  ⟨3609609,3885477⟩,
  ⟨3609514,3885388⟩,
  ⟨3609419,3885299⟩,
  ⟨3609324,3885211⟩,
  ⟨3609229,3885122⟩
]

theorem screenA106600Block05440_05472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05440 screenA106600Boundary05472 screenA106600Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5440 screenA106600Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05472_05504 : List CellEndpoint := [
  ⟨3609134,3885033⟩,
  ⟨3609040,3884944⟩,
  ⟨3608945,3884855⟩,
  ⟨3608850,3884767⟩,
  ⟨3608755,3884678⟩,
  ⟨3608660,3884589⟩,
  ⟨3608565,3884501⟩,
  ⟨3608470,3884412⟩,
  ⟨3608375,3884323⟩,
  ⟨3608280,3884234⟩,
  ⟨3608186,3884146⟩,
  ⟨3608091,3884057⟩,
  ⟨3607996,3883969⟩,
  ⟨3607901,3883880⟩,
  ⟨3607806,3883791⟩,
  ⟨3607712,3883703⟩,
  ⟨3607617,3883614⟩,
  ⟨3607522,3883526⟩,
  ⟨3607428,3883437⟩,
  ⟨3607333,3883349⟩,
  ⟨3607238,3883260⟩,
  ⟨3607143,3883171⟩,
  ⟨3607049,3883083⟩,
  ⟨3606954,3882995⟩,
  ⟨3606860,3882906⟩,
  ⟨3606765,3882818⟩,
  ⟨3606670,3882729⟩,
  ⟨3606576,3882641⟩,
  ⟨3606481,3882552⟩,
  ⟨3606387,3882464⟩,
  ⟨3606292,3882376⟩,
  ⟨3606198,3882287⟩
]

theorem screenA106600Block05472_05504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05472 screenA106600Boundary05504 screenA106600Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5472 screenA106600Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05504_05536 : List CellEndpoint := [
  ⟨3606103,3882199⟩,
  ⟨3606009,3882111⟩,
  ⟨3605914,3882022⟩,
  ⟨3605820,3881934⟩,
  ⟨3605725,3881846⟩,
  ⟨3605631,3881757⟩,
  ⟨3605537,3881669⟩,
  ⟨3605442,3881581⟩,
  ⟨3605348,3881493⟩,
  ⟨3605253,3881404⟩,
  ⟨3605159,3881316⟩,
  ⟨3605065,3881228⟩,
  ⟨3604970,3881140⟩,
  ⟨3604876,3881052⟩,
  ⟨3604782,3880964⟩,
  ⟨3604688,3880875⟩,
  ⟨3604593,3880787⟩,
  ⟨3604499,3880699⟩,
  ⟨3604405,3880611⟩,
  ⟨3604311,3880523⟩,
  ⟨3604216,3880435⟩,
  ⟨3604122,3880347⟩,
  ⟨3604028,3880259⟩,
  ⟨3603934,3880171⟩,
  ⟨3603840,3880083⟩,
  ⟨3603746,3879995⟩,
  ⟨3603651,3879907⟩,
  ⟨3603557,3879819⟩,
  ⟨3603463,3879731⟩,
  ⟨3603369,3879643⟩,
  ⟨3603275,3879555⟩,
  ⟨3603181,3879467⟩
]

theorem screenA106600Block05504_05536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05504 screenA106600Boundary05536 screenA106600Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5504 screenA106600Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05536_05568 : List CellEndpoint := [
  ⟨3603087,3879379⟩,
  ⟨3602993,3879291⟩,
  ⟨3602899,3879204⟩,
  ⟨3602805,3879116⟩,
  ⟨3602711,3879028⟩,
  ⟨3602617,3878940⟩,
  ⟨3602523,3878852⟩,
  ⟨3602429,3878765⟩,
  ⟨3602335,3878677⟩,
  ⟨3602242,3878589⟩,
  ⟨3602148,3878501⟩,
  ⟨3602054,3878413⟩,
  ⟨3601960,3878326⟩,
  ⟨3601866,3878238⟩,
  ⟨3601772,3878150⟩,
  ⟨3601678,3878063⟩,
  ⟨3601585,3877975⟩,
  ⟨3601491,3877887⟩,
  ⟨3601397,3877800⟩,
  ⟨3601303,3877712⟩,
  ⟨3601210,3877624⟩,
  ⟨3601116,3877537⟩,
  ⟨3601022,3877449⟩,
  ⟨3600929,3877362⟩,
  ⟨3600835,3877274⟩,
  ⟨3600741,3877187⟩,
  ⟨3600648,3877099⟩,
  ⟨3600554,3877012⟩,
  ⟨3600460,3876924⟩,
  ⟨3600367,3876837⟩,
  ⟨3600273,3876749⟩,
  ⟨3600180,3876662⟩
]

theorem screenA106600Block05536_05568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05536 screenA106600Boundary05568 screenA106600Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5536 screenA106600Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05568_05600 : List CellEndpoint := [
  ⟨3600086,3876574⟩,
  ⟨3599992,3876487⟩,
  ⟨3599899,3876399⟩,
  ⟨3599805,3876312⟩,
  ⟨3599712,3876225⟩,
  ⟨3599618,3876137⟩,
  ⟨3599525,3876050⟩,
  ⟨3599432,3875963⟩,
  ⟨3599338,3875875⟩,
  ⟨3599245,3875788⟩,
  ⟨3599151,3875701⟩,
  ⟨3599058,3875613⟩,
  ⟨3598964,3875526⟩,
  ⟨3598871,3875439⟩,
  ⟨3598778,3875351⟩,
  ⟨3598684,3875264⟩,
  ⟨3598591,3875177⟩,
  ⟨3598498,3875090⟩,
  ⟨3598404,3875003⟩,
  ⟨3598311,3874915⟩,
  ⟨3598218,3874828⟩,
  ⟨3598125,3874741⟩,
  ⟨3598031,3874654⟩,
  ⟨3597938,3874567⟩,
  ⟨3597845,3874480⟩,
  ⟨3597752,3874393⟩,
  ⟨3597658,3874306⟩,
  ⟨3597565,3874219⟩,
  ⟨3597472,3874131⟩,
  ⟨3597379,3874044⟩,
  ⟨3597286,3873957⟩,
  ⟨3597193,3873870⟩
]

theorem screenA106600Block05568_05600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05568 screenA106600Boundary05600 screenA106600Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5568 screenA106600Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05600_05632 : List CellEndpoint := [
  ⟨3597100,3873783⟩,
  ⟨3597007,3873696⟩,
  ⟨3596914,3873609⟩,
  ⟨3596820,3873522⟩,
  ⟨3596727,3873436⟩,
  ⟨3596634,3873349⟩,
  ⟨3596541,3873262⟩,
  ⟨3596448,3873175⟩,
  ⟨3596355,3873088⟩,
  ⟨3596262,3873001⟩,
  ⟨3596169,3872914⟩,
  ⟨3596077,3872827⟩,
  ⟨3595984,3872740⟩,
  ⟨3595891,3872654⟩,
  ⟨3595798,3872567⟩,
  ⟨3595705,3872480⟩,
  ⟨3595612,3872393⟩,
  ⟨3595519,3872306⟩,
  ⟨3595426,3872220⟩,
  ⟨3595334,3872133⟩,
  ⟨3595241,3872046⟩,
  ⟨3595148,3871960⟩,
  ⟨3595055,3871873⟩,
  ⟨3594962,3871786⟩,
  ⟨3594870,3871700⟩,
  ⟨3594777,3871613⟩,
  ⟨3594684,3871526⟩,
  ⟨3594591,3871440⟩,
  ⟨3594499,3871353⟩,
  ⟨3594406,3871266⟩,
  ⟨3594313,3871180⟩,
  ⟨3594221,3871093⟩
]

theorem screenA106600Block05600_05632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05600 screenA106600Boundary05632 screenA106600Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5600 screenA106600Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05120_05184 : List CellEndpoint := screenA106600Rows05120_05152++screenA106600Rows05152_05184
theorem screenA106600Block05120_05184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary05184 screenA106600Rows05120_05184 :=
  screenA106600Block05120_05152.append screenA106600Block05152_05184

def screenA106600Rows05184_05248 : List CellEndpoint := screenA106600Rows05184_05216++screenA106600Rows05216_05248
theorem screenA106600Block05184_05248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05184 screenA106600Boundary05248 screenA106600Rows05184_05248 :=
  screenA106600Block05184_05216.append screenA106600Block05216_05248

def screenA106600Rows05120_05248 : List CellEndpoint := screenA106600Rows05120_05184++screenA106600Rows05184_05248
theorem screenA106600Block05120_05248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary05248 screenA106600Rows05120_05248 :=
  screenA106600Block05120_05184.append screenA106600Block05184_05248

def screenA106600Rows05248_05312 : List CellEndpoint := screenA106600Rows05248_05280++screenA106600Rows05280_05312
theorem screenA106600Block05248_05312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05248 screenA106600Boundary05312 screenA106600Rows05248_05312 :=
  screenA106600Block05248_05280.append screenA106600Block05280_05312

def screenA106600Rows05312_05376 : List CellEndpoint := screenA106600Rows05312_05344++screenA106600Rows05344_05376
theorem screenA106600Block05312_05376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05312 screenA106600Boundary05376 screenA106600Rows05312_05376 :=
  screenA106600Block05312_05344.append screenA106600Block05344_05376

def screenA106600Rows05248_05376 : List CellEndpoint := screenA106600Rows05248_05312++screenA106600Rows05312_05376
theorem screenA106600Block05248_05376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05248 screenA106600Boundary05376 screenA106600Rows05248_05376 :=
  screenA106600Block05248_05312.append screenA106600Block05312_05376

def screenA106600Rows05120_05376 : List CellEndpoint := screenA106600Rows05120_05248++screenA106600Rows05248_05376
theorem screenA106600Block05120_05376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary05376 screenA106600Rows05120_05376 :=
  screenA106600Block05120_05248.append screenA106600Block05248_05376

def screenA106600Rows05376_05440 : List CellEndpoint := screenA106600Rows05376_05408++screenA106600Rows05408_05440
theorem screenA106600Block05376_05440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05376 screenA106600Boundary05440 screenA106600Rows05376_05440 :=
  screenA106600Block05376_05408.append screenA106600Block05408_05440

def screenA106600Rows05440_05504 : List CellEndpoint := screenA106600Rows05440_05472++screenA106600Rows05472_05504
theorem screenA106600Block05440_05504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05440 screenA106600Boundary05504 screenA106600Rows05440_05504 :=
  screenA106600Block05440_05472.append screenA106600Block05472_05504

def screenA106600Rows05376_05504 : List CellEndpoint := screenA106600Rows05376_05440++screenA106600Rows05440_05504
theorem screenA106600Block05376_05504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05376 screenA106600Boundary05504 screenA106600Rows05376_05504 :=
  screenA106600Block05376_05440.append screenA106600Block05440_05504

def screenA106600Rows05504_05568 : List CellEndpoint := screenA106600Rows05504_05536++screenA106600Rows05536_05568
theorem screenA106600Block05504_05568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05504 screenA106600Boundary05568 screenA106600Rows05504_05568 :=
  screenA106600Block05504_05536.append screenA106600Block05536_05568

def screenA106600Rows05568_05632 : List CellEndpoint := screenA106600Rows05568_05600++screenA106600Rows05600_05632
theorem screenA106600Block05568_05632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05568 screenA106600Boundary05632 screenA106600Rows05568_05632 :=
  screenA106600Block05568_05600.append screenA106600Block05600_05632

def screenA106600Rows05504_05632 : List CellEndpoint := screenA106600Rows05504_05568++screenA106600Rows05568_05632
theorem screenA106600Block05504_05632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05504 screenA106600Boundary05632 screenA106600Rows05504_05632 :=
  screenA106600Block05504_05568.append screenA106600Block05568_05632

def screenA106600Rows05376_05632 : List CellEndpoint := screenA106600Rows05376_05504++screenA106600Rows05504_05632
theorem screenA106600Block05376_05632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05376 screenA106600Boundary05632 screenA106600Rows05376_05632 :=
  screenA106600Block05376_05504.append screenA106600Block05504_05632

def screenA106600Rows05120_05632 : List CellEndpoint := screenA106600Rows05120_05376++screenA106600Rows05376_05632
theorem screenA106600Block05120_05632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary05632 screenA106600Rows05120_05632 :=
  screenA106600Block05120_05376.append screenA106600Block05376_05632

end V8.RealModel.ScreenGrid
