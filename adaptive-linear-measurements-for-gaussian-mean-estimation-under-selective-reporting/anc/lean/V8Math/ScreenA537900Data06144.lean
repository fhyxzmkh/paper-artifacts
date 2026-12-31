import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows06144_06176 : List CellEndpoint := [
  ⟨3977937,4232027⟩,
  ⟨3977859,4231954⟩,
  ⟨3977782,4231881⟩,
  ⟨3977704,4231808⟩,
  ⟨3977627,4231735⟩,
  ⟨3977549,4231661⟩,
  ⟨3977472,4231588⟩,
  ⟨3977395,4231515⟩,
  ⟨3977317,4231442⟩,
  ⟨3977240,4231369⟩,
  ⟨3977162,4231296⟩,
  ⟨3977085,4231223⟩,
  ⟨3977008,4231150⟩,
  ⟨3976930,4231077⟩,
  ⟨3976853,4231004⟩,
  ⟨3976776,4230931⟩,
  ⟨3976698,4230858⟩,
  ⟨3976621,4230785⟩,
  ⟨3976544,4230712⟩,
  ⟨3976467,4230639⟩,
  ⟨3976389,4230566⟩,
  ⟨3976312,4230493⟩,
  ⟨3976235,4230420⟩,
  ⟨3976158,4230347⟩,
  ⟨3976080,4230274⟩,
  ⟨3976003,4230201⟩,
  ⟨3975926,4230128⟩,
  ⟨3975849,4230055⟩,
  ⟨3975772,4229982⟩,
  ⟨3975694,4229909⟩,
  ⟨3975617,4229836⟩,
  ⟨3975540,4229763⟩
]

theorem screenA537900Block06144_06176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary06176 screenA537900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6144 screenA537900Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06176_06208 : List CellEndpoint := [
  ⟨3975463,4229691⟩,
  ⟨3975386,4229618⟩,
  ⟨3975309,4229545⟩,
  ⟨3975232,4229472⟩,
  ⟨3975155,4229399⟩,
  ⟨3975078,4229326⟩,
  ⟨3975000,4229254⟩,
  ⟨3974923,4229181⟩,
  ⟨3974846,4229108⟩,
  ⟨3974769,4229035⟩,
  ⟨3974692,4228963⟩,
  ⟨3974615,4228890⟩,
  ⟨3974538,4228817⟩,
  ⟨3974461,4228744⟩,
  ⟨3974384,4228672⟩,
  ⟨3974307,4228599⟩,
  ⟨3974230,4228526⟩,
  ⟨3974154,4228454⟩,
  ⟨3974077,4228381⟩,
  ⟨3974000,4228308⟩,
  ⟨3973923,4228236⟩,
  ⟨3973846,4228163⟩,
  ⟨3973769,4228090⟩,
  ⟨3973692,4228018⟩,
  ⟨3973615,4227945⟩,
  ⟨3973538,4227873⟩,
  ⟨3973462,4227800⟩,
  ⟨3973385,4227727⟩,
  ⟨3973308,4227655⟩,
  ⟨3973231,4227582⟩,
  ⟨3973154,4227510⟩,
  ⟨3973078,4227437⟩
]

theorem screenA537900Block06176_06208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06176 screenA537900Boundary06208 screenA537900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6176 screenA537900Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06208_06240 : List CellEndpoint := [
  ⟨3973001,4227365⟩,
  ⟨3972924,4227292⟩,
  ⟨3972847,4227220⟩,
  ⟨3972770,4227147⟩,
  ⟨3972694,4227075⟩,
  ⟨3972617,4227002⟩,
  ⟨3972540,4226930⟩,
  ⟨3972464,4226857⟩,
  ⟨3972387,4226785⟩,
  ⟨3972310,4226712⟩,
  ⟨3972234,4226640⟩,
  ⟨3972157,4226568⟩,
  ⟨3972080,4226495⟩,
  ⟨3972004,4226423⟩,
  ⟨3971927,4226350⟩,
  ⟨3971850,4226278⟩,
  ⟨3971774,4226206⟩,
  ⟨3971697,4226133⟩,
  ⟨3971621,4226061⟩,
  ⟨3971544,4225989⟩,
  ⟨3971467,4225916⟩,
  ⟨3971391,4225844⟩,
  ⟨3971314,4225772⟩,
  ⟨3971238,4225700⟩,
  ⟨3971161,4225627⟩,
  ⟨3971085,4225555⟩,
  ⟨3971008,4225483⟩,
  ⟨3970932,4225411⟩,
  ⟨3970855,4225338⟩,
  ⟨3970779,4225266⟩,
  ⟨3970702,4225194⟩,
  ⟨3970626,4225122⟩
]

theorem screenA537900Block06208_06240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06208 screenA537900Boundary06240 screenA537900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6208 screenA537900Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06240_06272 : List CellEndpoint := [
  ⟨3970550,4225050⟩,
  ⟨3970473,4224977⟩,
  ⟨3970397,4224905⟩,
  ⟨3970320,4224833⟩,
  ⟨3970244,4224761⟩,
  ⟨3970168,4224689⟩,
  ⟨3970091,4224617⟩,
  ⟨3970015,4224545⟩,
  ⟨3969939,4224472⟩,
  ⟨3969862,4224400⟩,
  ⟨3969786,4224328⟩,
  ⟨3969710,4224256⟩,
  ⟨3969633,4224184⟩,
  ⟨3969557,4224112⟩,
  ⟨3969481,4224040⟩,
  ⟨3969404,4223968⟩,
  ⟨3969328,4223896⟩,
  ⟨3969252,4223824⟩,
  ⟨3969176,4223752⟩,
  ⟨3969100,4223680⟩,
  ⟨3969023,4223608⟩,
  ⟨3968947,4223536⟩,
  ⟨3968871,4223464⟩,
  ⟨3968795,4223392⟩,
  ⟨3968719,4223320⟩,
  ⟨3968642,4223248⟩,
  ⟨3968566,4223176⟩,
  ⟨3968490,4223105⟩,
  ⟨3968414,4223033⟩,
  ⟨3968338,4222961⟩,
  ⟨3968262,4222889⟩,
  ⟨3968186,4222817⟩
]

theorem screenA537900Block06240_06272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06240 screenA537900Boundary06272 screenA537900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6240 screenA537900Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06272_06304 : List CellEndpoint := [
  ⟨3968110,4222745⟩,
  ⟨3968034,4222673⟩,
  ⟨3967958,4222602⟩,
  ⟨3967881,4222530⟩,
  ⟨3967805,4222458⟩,
  ⟨3967729,4222386⟩,
  ⟨3967653,4222314⟩,
  ⟨3967577,4222243⟩,
  ⟨3967501,4222171⟩,
  ⟨3967425,4222099⟩,
  ⟨3967349,4222027⟩,
  ⟨3967273,4221956⟩,
  ⟨3967197,4221884⟩,
  ⟨3967122,4221812⟩,
  ⟨3967046,4221740⟩,
  ⟨3966970,4221669⟩,
  ⟨3966894,4221597⟩,
  ⟨3966818,4221525⟩,
  ⟨3966742,4221454⟩,
  ⟨3966666,4221382⟩,
  ⟨3966590,4221310⟩,
  ⟨3966514,4221239⟩,
  ⟨3966439,4221167⟩,
  ⟨3966363,4221096⟩,
  ⟨3966287,4221024⟩,
  ⟨3966211,4220952⟩,
  ⟨3966135,4220881⟩,
  ⟨3966059,4220809⟩,
  ⟨3965984,4220738⟩,
  ⟨3965908,4220666⟩,
  ⟨3965832,4220594⟩,
  ⟨3965756,4220523⟩
]

theorem screenA537900Block06272_06304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06272 screenA537900Boundary06304 screenA537900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6272 screenA537900Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06304_06336 : List CellEndpoint := [
  ⟨3965681,4220451⟩,
  ⟨3965605,4220380⟩,
  ⟨3965529,4220308⟩,
  ⟨3965453,4220237⟩,
  ⟨3965378,4220165⟩,
  ⟨3965302,4220094⟩,
  ⟨3965226,4220023⟩,
  ⟨3965151,4219951⟩,
  ⟨3965075,4219880⟩,
  ⟨3964999,4219808⟩,
  ⟨3964924,4219737⟩,
  ⟨3964848,4219665⟩,
  ⟨3964772,4219594⟩,
  ⟨3964697,4219523⟩,
  ⟨3964621,4219451⟩,
  ⟨3964546,4219380⟩,
  ⟨3964470,4219308⟩,
  ⟨3964395,4219237⟩,
  ⟨3964319,4219166⟩,
  ⟨3964243,4219094⟩,
  ⟨3964168,4219023⟩,
  ⟨3964092,4218952⟩,
  ⟨3964017,4218881⟩,
  ⟨3963941,4218809⟩,
  ⟨3963866,4218738⟩,
  ⟨3963790,4218667⟩,
  ⟨3963715,4218595⟩,
  ⟨3963640,4218524⟩,
  ⟨3963564,4218453⟩,
  ⟨3963489,4218382⟩,
  ⟨3963413,4218311⟩,
  ⟨3963338,4218239⟩
]

theorem screenA537900Block06304_06336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06304 screenA537900Boundary06336 screenA537900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6304 screenA537900Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06336_06368 : List CellEndpoint := [
  ⟨3963262,4218168⟩,
  ⟨3963187,4218097⟩,
  ⟨3963112,4218026⟩,
  ⟨3963036,4217955⟩,
  ⟨3962961,4217883⟩,
  ⟨3962886,4217812⟩,
  ⟨3962810,4217741⟩,
  ⟨3962735,4217670⟩,
  ⟨3962660,4217599⟩,
  ⟨3962584,4217528⟩,
  ⟨3962509,4217457⟩,
  ⟨3962434,4217386⟩,
  ⟨3962358,4217315⟩,
  ⟨3962283,4217244⟩,
  ⟨3962208,4217172⟩,
  ⟨3962133,4217101⟩,
  ⟨3962057,4217030⟩,
  ⟨3961982,4216959⟩,
  ⟨3961907,4216888⟩,
  ⟨3961832,4216817⟩,
  ⟨3961757,4216746⟩,
  ⟨3961681,4216675⟩,
  ⟨3961606,4216604⟩,
  ⟨3961531,4216533⟩,
  ⟨3961456,4216463⟩,
  ⟨3961381,4216392⟩,
  ⟨3961306,4216321⟩,
  ⟨3961230,4216250⟩,
  ⟨3961155,4216179⟩,
  ⟨3961080,4216108⟩,
  ⟨3961005,4216037⟩,
  ⟨3960930,4215966⟩
]

theorem screenA537900Block06336_06368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06336 screenA537900Boundary06368 screenA537900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6336 screenA537900Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06368_06400 : List CellEndpoint := [
  ⟨3960855,4215895⟩,
  ⟨3960780,4215824⟩,
  ⟨3960705,4215754⟩,
  ⟨3960630,4215683⟩,
  ⟨3960555,4215612⟩,
  ⟨3960480,4215541⟩,
  ⟨3960405,4215470⟩,
  ⟨3960330,4215399⟩,
  ⟨3960255,4215329⟩,
  ⟨3960180,4215258⟩,
  ⟨3960105,4215187⟩,
  ⟨3960030,4215116⟩,
  ⟨3959955,4215046⟩,
  ⟨3959880,4214975⟩,
  ⟨3959805,4214904⟩,
  ⟨3959730,4214833⟩,
  ⟨3959655,4214763⟩,
  ⟨3959580,4214692⟩,
  ⟨3959506,4214621⟩,
  ⟨3959431,4214551⟩,
  ⟨3959356,4214480⟩,
  ⟨3959281,4214409⟩,
  ⟨3959206,4214339⟩,
  ⟨3959131,4214268⟩,
  ⟨3959056,4214197⟩,
  ⟨3958982,4214127⟩,
  ⟨3958907,4214056⟩,
  ⟨3958832,4213985⟩,
  ⟨3958757,4213915⟩,
  ⟨3958682,4213844⟩,
  ⟨3958608,4213774⟩,
  ⟨3958533,4213703⟩
]

theorem screenA537900Block06368_06400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06368 screenA537900Boundary06400 screenA537900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6368 screenA537900Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06400_06432 : List CellEndpoint := [
  ⟨3958458,4213633⟩,
  ⟨3958384,4213562⟩,
  ⟨3958309,4213492⟩,
  ⟨3958234,4213421⟩,
  ⟨3958159,4213351⟩,
  ⟨3958085,4213280⟩,
  ⟨3958010,4213210⟩,
  ⟨3957935,4213139⟩,
  ⟨3957861,4213069⟩,
  ⟨3957786,4212998⟩,
  ⟨3957711,4212928⟩,
  ⟨3957637,4212857⟩,
  ⟨3957562,4212787⟩,
  ⟨3957488,4212716⟩,
  ⟨3957413,4212646⟩,
  ⟨3957338,4212576⟩,
  ⟨3957264,4212505⟩,
  ⟨3957189,4212435⟩,
  ⟨3957115,4212364⟩,
  ⟨3957040,4212294⟩,
  ⟨3956966,4212224⟩,
  ⟨3956891,4212153⟩,
  ⟨3956817,4212083⟩,
  ⟨3956742,4212013⟩,
  ⟨3956668,4211942⟩,
  ⟨3956593,4211872⟩,
  ⟨3956519,4211802⟩,
  ⟨3956444,4211731⟩,
  ⟨3956370,4211661⟩,
  ⟨3956295,4211591⟩,
  ⟨3956221,4211521⟩,
  ⟨3956146,4211450⟩
]

theorem screenA537900Block06400_06432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06400 screenA537900Boundary06432 screenA537900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6400 screenA537900Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06432_06464 : List CellEndpoint := [
  ⟨3956072,4211380⟩,
  ⟨3955998,4211310⟩,
  ⟨3955923,4211240⟩,
  ⟨3955849,4211170⟩,
  ⟨3955774,4211099⟩,
  ⟨3955700,4211029⟩,
  ⟨3955626,4210959⟩,
  ⟨3955551,4210889⟩,
  ⟨3955477,4210819⟩,
  ⟨3955403,4210749⟩,
  ⟨3955328,4210678⟩,
  ⟨3955254,4210608⟩,
  ⟨3955180,4210538⟩,
  ⟨3955105,4210468⟩,
  ⟨3955031,4210398⟩,
  ⟨3954957,4210328⟩,
  ⟨3954883,4210258⟩,
  ⟨3954808,4210188⟩,
  ⟨3954734,4210118⟩,
  ⟨3954660,4210048⟩,
  ⟨3954586,4209978⟩,
  ⟨3954512,4209908⟩,
  ⟨3954437,4209838⟩,
  ⟨3954363,4209767⟩,
  ⟨3954289,4209697⟩,
  ⟨3954215,4209628⟩,
  ⟨3954141,4209558⟩,
  ⟨3954067,4209488⟩,
  ⟨3953993,4209418⟩,
  ⟨3953918,4209348⟩,
  ⟨3953844,4209278⟩,
  ⟨3953770,4209208⟩
]

theorem screenA537900Block06432_06464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06432 screenA537900Boundary06464 screenA537900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6432 screenA537900Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06464_06496 : List CellEndpoint := [
  ⟨3953696,4209138⟩,
  ⟨3953622,4209068⟩,
  ⟨3953548,4208998⟩,
  ⟨3953474,4208928⟩,
  ⟨3953400,4208858⟩,
  ⟨3953326,4208788⟩,
  ⟨3953252,4208719⟩,
  ⟨3953178,4208649⟩,
  ⟨3953104,4208579⟩,
  ⟨3953030,4208509⟩,
  ⟨3952956,4208439⟩,
  ⟨3952882,4208369⟩,
  ⟨3952808,4208300⟩,
  ⟨3952734,4208230⟩,
  ⟨3952660,4208160⟩,
  ⟨3952586,4208090⟩,
  ⟨3952512,4208020⟩,
  ⟨3952438,4207951⟩,
  ⟨3952364,4207881⟩,
  ⟨3952290,4207811⟩,
  ⟨3952217,4207741⟩,
  ⟨3952143,4207672⟩,
  ⟨3952069,4207602⟩,
  ⟨3951995,4207532⟩,
  ⟨3951921,4207463⟩,
  ⟨3951847,4207393⟩,
  ⟨3951773,4207323⟩,
  ⟨3951700,4207254⟩,
  ⟨3951626,4207184⟩,
  ⟨3951552,4207114⟩,
  ⟨3951478,4207045⟩,
  ⟨3951404,4206975⟩
]

theorem screenA537900Block06464_06496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06464 screenA537900Boundary06496 screenA537900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6464 screenA537900Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06496_06528 : List CellEndpoint := [
  ⟨3951331,4206906⟩,
  ⟨3951257,4206836⟩,
  ⟨3951183,4206766⟩,
  ⟨3951109,4206697⟩,
  ⟨3951036,4206627⟩,
  ⟨3950962,4206558⟩,
  ⟨3950888,4206488⟩,
  ⟨3950815,4206418⟩,
  ⟨3950741,4206349⟩,
  ⟨3950667,4206279⟩,
  ⟨3950594,4206210⟩,
  ⟨3950520,4206140⟩,
  ⟨3950446,4206071⟩,
  ⟨3950373,4206001⟩,
  ⟨3950299,4205932⟩,
  ⟨3950225,4205863⟩,
  ⟨3950152,4205793⟩,
  ⟨3950078,4205724⟩,
  ⟨3950005,4205654⟩,
  ⟨3949931,4205585⟩,
  ⟨3949857,4205515⟩,
  ⟨3949784,4205446⟩,
  ⟨3949710,4205377⟩,
  ⟨3949637,4205307⟩,
  ⟨3949563,4205238⟩,
  ⟨3949490,4205168⟩,
  ⟨3949416,4205099⟩,
  ⟨3949343,4205030⟩,
  ⟨3949269,4204960⟩,
  ⟨3949196,4204891⟩,
  ⟨3949122,4204822⟩,
  ⟨3949049,4204752⟩
]

theorem screenA537900Block06496_06528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06496 screenA537900Boundary06528 screenA537900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6496 screenA537900Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06528_06560 : List CellEndpoint := [
  ⟨3948975,4204683⟩,
  ⟨3948902,4204614⟩,
  ⟨3948829,4204544⟩,
  ⟨3948755,4204475⟩,
  ⟨3948682,4204406⟩,
  ⟨3948608,4204337⟩,
  ⟨3948535,4204267⟩,
  ⟨3948462,4204198⟩,
  ⟨3948388,4204129⟩,
  ⟨3948315,4204060⟩,
  ⟨3948241,4203991⟩,
  ⟨3948168,4203921⟩,
  ⟨3948095,4203852⟩,
  ⟨3948021,4203783⟩,
  ⟨3947948,4203714⟩,
  ⟨3947875,4203645⟩,
  ⟨3947802,4203576⟩,
  ⟨3947728,4203506⟩,
  ⟨3947655,4203437⟩,
  ⟨3947582,4203368⟩,
  ⟨3947508,4203299⟩,
  ⟨3947435,4203230⟩,
  ⟨3947362,4203161⟩,
  ⟨3947289,4203092⟩,
  ⟨3947216,4203023⟩,
  ⟨3947142,4202954⟩,
  ⟨3947069,4202885⟩,
  ⟨3946996,4202815⟩,
  ⟨3946923,4202746⟩,
  ⟨3946850,4202677⟩,
  ⟨3946777,4202608⟩,
  ⟨3946703,4202539⟩
]

theorem screenA537900Block06528_06560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06528 screenA537900Boundary06560 screenA537900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6528 screenA537900Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06560_06592 : List CellEndpoint := [
  ⟨3946630,4202470⟩,
  ⟨3946557,4202401⟩,
  ⟨3946484,4202332⟩,
  ⟨3946411,4202263⟩,
  ⟨3946338,4202195⟩,
  ⟨3946265,4202126⟩,
  ⟨3946192,4202057⟩,
  ⟨3946119,4201988⟩,
  ⟨3946046,4201919⟩,
  ⟨3945972,4201850⟩,
  ⟨3945899,4201781⟩,
  ⟨3945826,4201712⟩,
  ⟨3945753,4201643⟩,
  ⟨3945680,4201574⟩,
  ⟨3945607,4201505⟩,
  ⟨3945534,4201437⟩,
  ⟨3945461,4201368⟩,
  ⟨3945389,4201299⟩,
  ⟨3945316,4201230⟩,
  ⟨3945243,4201161⟩,
  ⟨3945170,4201092⟩,
  ⟨3945097,4201024⟩,
  ⟨3945024,4200955⟩,
  ⟨3944951,4200886⟩,
  ⟨3944878,4200817⟩,
  ⟨3944805,4200749⟩,
  ⟨3944732,4200680⟩,
  ⟨3944659,4200611⟩,
  ⟨3944587,4200542⟩,
  ⟨3944514,4200474⟩,
  ⟨3944441,4200405⟩,
  ⟨3944368,4200336⟩
]

theorem screenA537900Block06560_06592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06560 screenA537900Boundary06592 screenA537900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6560 screenA537900Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06592_06624 : List CellEndpoint := [
  ⟨3944295,4200267⟩,
  ⟨3944222,4200199⟩,
  ⟨3944150,4200130⟩,
  ⟨3944077,4200061⟩,
  ⟨3944004,4199993⟩,
  ⟨3943931,4199924⟩,
  ⟨3943859,4199856⟩,
  ⟨3943786,4199787⟩,
  ⟨3943713,4199718⟩,
  ⟨3943640,4199650⟩,
  ⟨3943568,4199581⟩,
  ⟨3943495,4199512⟩,
  ⟨3943422,4199444⟩,
  ⟨3943349,4199375⟩,
  ⟨3943277,4199307⟩,
  ⟨3943204,4199238⟩,
  ⟨3943131,4199170⟩,
  ⟨3943059,4199101⟩,
  ⟨3942986,4199033⟩,
  ⟨3942914,4198964⟩,
  ⟨3942841,4198896⟩,
  ⟨3942768,4198827⟩,
  ⟨3942696,4198759⟩,
  ⟨3942623,4198690⟩,
  ⟨3942551,4198622⟩,
  ⟨3942478,4198553⟩,
  ⟨3942405,4198485⟩,
  ⟨3942333,4198416⟩,
  ⟨3942260,4198348⟩,
  ⟨3942188,4198279⟩,
  ⟨3942115,4198211⟩,
  ⟨3942043,4198143⟩
]

theorem screenA537900Block06592_06624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06592 screenA537900Boundary06624 screenA537900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6592 screenA537900Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06624_06656 : List CellEndpoint := [
  ⟨3941970,4198074⟩,
  ⟨3941898,4198006⟩,
  ⟨3941825,4197937⟩,
  ⟨3941753,4197869⟩,
  ⟨3941680,4197801⟩,
  ⟨3941608,4197732⟩,
  ⟨3941535,4197664⟩,
  ⟨3941463,4197596⟩,
  ⟨3941390,4197527⟩,
  ⟨3941318,4197459⟩,
  ⟨3941245,4197391⟩,
  ⟨3941173,4197322⟩,
  ⟨3941101,4197254⟩,
  ⟨3941028,4197186⟩,
  ⟨3940956,4197118⟩,
  ⟨3940884,4197049⟩,
  ⟨3940811,4196981⟩,
  ⟨3940739,4196913⟩,
  ⟨3940666,4196845⟩,
  ⟨3940594,4196776⟩,
  ⟨3940522,4196708⟩,
  ⟨3940450,4196640⟩,
  ⟨3940377,4196572⟩,
  ⟨3940305,4196504⟩,
  ⟨3940233,4196435⟩,
  ⟨3940160,4196367⟩,
  ⟨3940088,4196299⟩,
  ⟨3940016,4196231⟩,
  ⟨3939944,4196163⟩,
  ⟨3939871,4196095⟩,
  ⟨3939799,4196027⟩,
  ⟨3939727,4195959⟩
]

theorem screenA537900Block06624_06656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06624 screenA537900Boundary06656 screenA537900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6624 screenA537900Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06144_06208 : List CellEndpoint := screenA537900Rows06144_06176++screenA537900Rows06176_06208
theorem screenA537900Block06144_06208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary06208 screenA537900Rows06144_06208 :=
  screenA537900Block06144_06176.append screenA537900Block06176_06208

def screenA537900Rows06208_06272 : List CellEndpoint := screenA537900Rows06208_06240++screenA537900Rows06240_06272
theorem screenA537900Block06208_06272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06208 screenA537900Boundary06272 screenA537900Rows06208_06272 :=
  screenA537900Block06208_06240.append screenA537900Block06240_06272

def screenA537900Rows06144_06272 : List CellEndpoint := screenA537900Rows06144_06208++screenA537900Rows06208_06272
theorem screenA537900Block06144_06272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary06272 screenA537900Rows06144_06272 :=
  screenA537900Block06144_06208.append screenA537900Block06208_06272

def screenA537900Rows06272_06336 : List CellEndpoint := screenA537900Rows06272_06304++screenA537900Rows06304_06336
theorem screenA537900Block06272_06336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06272 screenA537900Boundary06336 screenA537900Rows06272_06336 :=
  screenA537900Block06272_06304.append screenA537900Block06304_06336

def screenA537900Rows06336_06400 : List CellEndpoint := screenA537900Rows06336_06368++screenA537900Rows06368_06400
theorem screenA537900Block06336_06400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06336 screenA537900Boundary06400 screenA537900Rows06336_06400 :=
  screenA537900Block06336_06368.append screenA537900Block06368_06400

def screenA537900Rows06272_06400 : List CellEndpoint := screenA537900Rows06272_06336++screenA537900Rows06336_06400
theorem screenA537900Block06272_06400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06272 screenA537900Boundary06400 screenA537900Rows06272_06400 :=
  screenA537900Block06272_06336.append screenA537900Block06336_06400

def screenA537900Rows06144_06400 : List CellEndpoint := screenA537900Rows06144_06272++screenA537900Rows06272_06400
theorem screenA537900Block06144_06400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary06400 screenA537900Rows06144_06400 :=
  screenA537900Block06144_06272.append screenA537900Block06272_06400

def screenA537900Rows06400_06464 : List CellEndpoint := screenA537900Rows06400_06432++screenA537900Rows06432_06464
theorem screenA537900Block06400_06464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06400 screenA537900Boundary06464 screenA537900Rows06400_06464 :=
  screenA537900Block06400_06432.append screenA537900Block06432_06464

def screenA537900Rows06464_06528 : List CellEndpoint := screenA537900Rows06464_06496++screenA537900Rows06496_06528
theorem screenA537900Block06464_06528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06464 screenA537900Boundary06528 screenA537900Rows06464_06528 :=
  screenA537900Block06464_06496.append screenA537900Block06496_06528

def screenA537900Rows06400_06528 : List CellEndpoint := screenA537900Rows06400_06464++screenA537900Rows06464_06528
theorem screenA537900Block06400_06528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06400 screenA537900Boundary06528 screenA537900Rows06400_06528 :=
  screenA537900Block06400_06464.append screenA537900Block06464_06528

def screenA537900Rows06528_06592 : List CellEndpoint := screenA537900Rows06528_06560++screenA537900Rows06560_06592
theorem screenA537900Block06528_06592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06528 screenA537900Boundary06592 screenA537900Rows06528_06592 :=
  screenA537900Block06528_06560.append screenA537900Block06560_06592

def screenA537900Rows06592_06656 : List CellEndpoint := screenA537900Rows06592_06624++screenA537900Rows06624_06656
theorem screenA537900Block06592_06656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06592 screenA537900Boundary06656 screenA537900Rows06592_06656 :=
  screenA537900Block06592_06624.append screenA537900Block06624_06656

def screenA537900Rows06528_06656 : List CellEndpoint := screenA537900Rows06528_06592++screenA537900Rows06592_06656
theorem screenA537900Block06528_06656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06528 screenA537900Boundary06656 screenA537900Rows06528_06656 :=
  screenA537900Block06528_06592.append screenA537900Block06592_06656

def screenA537900Rows06400_06656 : List CellEndpoint := screenA537900Rows06400_06528++screenA537900Rows06528_06656
theorem screenA537900Block06400_06656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06400 screenA537900Boundary06656 screenA537900Rows06400_06656 :=
  screenA537900Block06400_06528.append screenA537900Block06528_06656

def screenA537900Rows06144_06656 : List CellEndpoint := screenA537900Rows06144_06400++screenA537900Rows06400_06656
theorem screenA537900Block06144_06656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary06656 screenA537900Rows06144_06656 :=
  screenA537900Block06144_06400.append screenA537900Block06400_06656

end V8.RealModel.ScreenGrid
