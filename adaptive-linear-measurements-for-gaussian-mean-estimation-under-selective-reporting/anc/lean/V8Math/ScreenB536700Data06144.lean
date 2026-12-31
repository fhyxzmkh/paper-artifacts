import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows06144_06176 : List CellEndpoint := [
  ⟨3977395,4231516⟩,
  ⟨3977317,4231442⟩,
  ⟨3977240,4231369⟩,
  ⟨3977162,4231296⟩,
  ⟨3977085,4231223⟩,
  ⟨3977008,4231150⟩,
  ⟨3976930,4231077⟩,
  ⟨3976853,4231003⟩,
  ⟨3976775,4230930⟩,
  ⟨3976698,4230857⟩,
  ⟨3976621,4230784⟩,
  ⟨3976543,4230711⟩,
  ⟨3976466,4230638⟩,
  ⟨3976389,4230565⟩,
  ⟨3976311,4230492⟩,
  ⟨3976234,4230419⟩,
  ⟨3976157,4230346⟩,
  ⟨3976079,4230273⟩,
  ⟨3976002,4230200⟩,
  ⟨3975925,4230127⟩,
  ⟨3975847,4230054⟩,
  ⟨3975770,4229981⟩,
  ⟨3975693,4229908⟩,
  ⟨3975616,4229835⟩,
  ⟨3975538,4229762⟩,
  ⟨3975461,4229689⟩,
  ⟨3975384,4229616⟩,
  ⟨3975307,4229543⟩,
  ⟨3975230,4229470⟩,
  ⟨3975152,4229397⟩,
  ⟨3975075,4229324⟩,
  ⟨3974998,4229251⟩
]

theorem screenB536700Block06144_06176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary06176 screenB536700Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6144 screenB536700Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06176_06208 : List CellEndpoint := [
  ⟨3974921,4229179⟩,
  ⟨3974844,4229106⟩,
  ⟨3974767,4229033⟩,
  ⟨3974690,4228960⟩,
  ⟨3974613,4228887⟩,
  ⟨3974536,4228814⟩,
  ⟨3974458,4228742⟩,
  ⟨3974381,4228669⟩,
  ⟨3974304,4228596⟩,
  ⟨3974227,4228523⟩,
  ⟨3974150,4228451⟩,
  ⟨3974073,4228378⟩,
  ⟨3973996,4228305⟩,
  ⟨3973919,4228232⟩,
  ⟨3973842,4228160⟩,
  ⟨3973765,4228087⟩,
  ⟨3973688,4228014⟩,
  ⟨3973611,4227942⟩,
  ⟨3973534,4227869⟩,
  ⟨3973457,4227796⟩,
  ⟨3973381,4227724⟩,
  ⟨3973304,4227651⟩,
  ⟨3973227,4227578⟩,
  ⟨3973150,4227506⟩,
  ⟨3973073,4227433⟩,
  ⟨3972996,4227360⟩,
  ⟨3972919,4227288⟩,
  ⟨3972842,4227215⟩,
  ⟨3972766,4227143⟩,
  ⟨3972689,4227070⟩,
  ⟨3972612,4226998⟩,
  ⟨3972535,4226925⟩
]

theorem screenB536700Block06176_06208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06176 screenB536700Boundary06208 screenB536700Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6176 screenB536700Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06208_06240 : List CellEndpoint := [
  ⟨3972458,4226852⟩,
  ⟨3972382,4226780⟩,
  ⟨3972305,4226707⟩,
  ⟨3972228,4226635⟩,
  ⟨3972151,4226562⟩,
  ⟨3972075,4226490⟩,
  ⟨3971998,4226418⟩,
  ⟨3971921,4226345⟩,
  ⟨3971844,4226273⟩,
  ⟨3971768,4226200⟩,
  ⟨3971691,4226128⟩,
  ⟨3971614,4226055⟩,
  ⟨3971538,4225983⟩,
  ⟨3971461,4225911⟩,
  ⟨3971385,4225838⟩,
  ⟨3971308,4225766⟩,
  ⟨3971231,4225693⟩,
  ⟨3971155,4225621⟩,
  ⟨3971078,4225549⟩,
  ⟨3971002,4225476⟩,
  ⟨3970925,4225404⟩,
  ⟨3970848,4225332⟩,
  ⟨3970772,4225260⟩,
  ⟨3970695,4225187⟩,
  ⟨3970619,4225115⟩,
  ⟨3970542,4225043⟩,
  ⟨3970466,4224970⟩,
  ⟨3970389,4224898⟩,
  ⟨3970313,4224826⟩,
  ⟨3970236,4224754⟩,
  ⟨3970160,4224682⟩,
  ⟨3970083,4224609⟩
]

theorem screenB536700Block06208_06240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06208 screenB536700Boundary06240 screenB536700Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6208 screenB536700Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06240_06272 : List CellEndpoint := [
  ⟨3970007,4224537⟩,
  ⟨3969931,4224465⟩,
  ⟨3969854,4224393⟩,
  ⟨3969778,4224321⟩,
  ⟨3969701,4224249⟩,
  ⟨3969625,4224176⟩,
  ⟨3969549,4224104⟩,
  ⟨3969472,4224032⟩,
  ⟨3969396,4223960⟩,
  ⟨3969320,4223888⟩,
  ⟨3969243,4223816⟩,
  ⟨3969167,4223744⟩,
  ⟨3969091,4223672⟩,
  ⟨3969014,4223600⟩,
  ⟨3968938,4223528⟩,
  ⟨3968862,4223456⟩,
  ⟨3968785,4223384⟩,
  ⟨3968709,4223312⟩,
  ⟨3968633,4223240⟩,
  ⟨3968557,4223168⟩,
  ⟨3968480,4223096⟩,
  ⟨3968404,4223024⟩,
  ⟨3968328,4222952⟩,
  ⟨3968252,4222880⟩,
  ⟨3968176,4222808⟩,
  ⟨3968100,4222736⟩,
  ⟨3968023,4222664⟩,
  ⟨3967947,4222592⟩,
  ⟨3967871,4222520⟩,
  ⟨3967795,4222448⟩,
  ⟨3967719,4222376⟩,
  ⟨3967643,4222304⟩
]

theorem screenB536700Block06240_06272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06240 screenB536700Boundary06272 screenB536700Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6240 screenB536700Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06272_06304 : List CellEndpoint := [
  ⟨3967567,4222233⟩,
  ⟨3967491,4222161⟩,
  ⟨3967415,4222089⟩,
  ⟨3967338,4222017⟩,
  ⟨3967262,4221945⟩,
  ⟨3967186,4221873⟩,
  ⟨3967110,4221802⟩,
  ⟨3967034,4221730⟩,
  ⟨3966958,4221658⟩,
  ⟨3966882,4221586⟩,
  ⟨3966806,4221515⟩,
  ⟨3966730,4221443⟩,
  ⟨3966654,4221371⟩,
  ⟨3966578,4221299⟩,
  ⟨3966503,4221228⟩,
  ⟨3966427,4221156⟩,
  ⟨3966351,4221084⟩,
  ⟨3966275,4221013⟩,
  ⟨3966199,4220941⟩,
  ⟨3966123,4220869⟩,
  ⟨3966047,4220798⟩,
  ⟨3965971,4220726⟩,
  ⟨3965895,4220654⟩,
  ⟨3965819,4220583⟩,
  ⟨3965744,4220511⟩,
  ⟨3965668,4220439⟩,
  ⟨3965592,4220368⟩,
  ⟨3965516,4220296⟩,
  ⟨3965440,4220225⟩,
  ⟨3965365,4220153⟩,
  ⟨3965289,4220082⟩,
  ⟨3965213,4220010⟩
]

theorem screenB536700Block06272_06304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06272 screenB536700Boundary06304 screenB536700Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6272 screenB536700Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06304_06336 : List CellEndpoint := [
  ⟨3965137,4219939⟩,
  ⟨3965062,4219867⟩,
  ⟨3964986,4219795⟩,
  ⟨3964910,4219724⟩,
  ⟨3964834,4219653⟩,
  ⟨3964759,4219581⟩,
  ⟨3964683,4219510⟩,
  ⟨3964607,4219438⟩,
  ⟨3964532,4219367⟩,
  ⟨3964456,4219295⟩,
  ⟨3964380,4219224⟩,
  ⟨3964305,4219152⟩,
  ⟨3964229,4219081⟩,
  ⟨3964153,4219010⟩,
  ⟨3964078,4218938⟩,
  ⟨3964002,4218867⟩,
  ⟨3963927,4218795⟩,
  ⟨3963851,4218724⟩,
  ⟨3963776,4218653⟩,
  ⟨3963700,4218581⟩,
  ⟨3963624,4218510⟩,
  ⟨3963549,4218439⟩,
  ⟨3963473,4218367⟩,
  ⟨3963398,4218296⟩,
  ⟨3963322,4218225⟩,
  ⟨3963247,4218154⟩,
  ⟨3963171,4218082⟩,
  ⟨3963096,4218011⟩,
  ⟨3963020,4217940⟩,
  ⟨3962945,4217869⟩,
  ⟨3962870,4217797⟩,
  ⟨3962794,4217726⟩
]

theorem screenB536700Block06304_06336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06304 screenB536700Boundary06336 screenB536700Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6304 screenB536700Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06336_06368 : List CellEndpoint := [
  ⟨3962719,4217655⟩,
  ⟨3962643,4217584⟩,
  ⟨3962568,4217513⟩,
  ⟨3962493,4217441⟩,
  ⟨3962417,4217370⟩,
  ⟨3962342,4217299⟩,
  ⟨3962267,4217228⟩,
  ⟨3962191,4217157⟩,
  ⟨3962116,4217086⟩,
  ⟨3962041,4217015⟩,
  ⟨3961965,4216943⟩,
  ⟨3961890,4216872⟩,
  ⟨3961815,4216801⟩,
  ⟨3961739,4216730⟩,
  ⟨3961664,4216659⟩,
  ⟨3961589,4216588⟩,
  ⟨3961514,4216517⟩,
  ⟨3961438,4216446⟩,
  ⟨3961363,4216375⟩,
  ⟨3961288,4216304⟩,
  ⟨3961213,4216233⟩,
  ⟨3961137,4216162⟩,
  ⟨3961062,4216091⟩,
  ⟨3960987,4216020⟩,
  ⟨3960912,4215949⟩,
  ⟨3960837,4215878⟩,
  ⟨3960762,4215807⟩,
  ⟨3960687,4215736⟩,
  ⟨3960611,4215665⟩,
  ⟨3960536,4215594⟩,
  ⟨3960461,4215524⟩,
  ⟨3960386,4215453⟩
]

theorem screenB536700Block06336_06368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06336 screenB536700Boundary06368 screenB536700Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6336 screenB536700Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06368_06400 : List CellEndpoint := [
  ⟨3960311,4215382⟩,
  ⟨3960236,4215311⟩,
  ⟨3960161,4215240⟩,
  ⟨3960086,4215169⟩,
  ⟨3960011,4215098⟩,
  ⟨3959936,4215028⟩,
  ⟨3959861,4214957⟩,
  ⟨3959786,4214886⟩,
  ⟨3959711,4214815⟩,
  ⟨3959636,4214744⟩,
  ⟨3959561,4214674⟩,
  ⟨3959486,4214603⟩,
  ⟨3959411,4214532⟩,
  ⟨3959336,4214461⟩,
  ⟨3959261,4214391⟩,
  ⟨3959186,4214320⟩,
  ⟨3959111,4214249⟩,
  ⟨3959036,4214178⟩,
  ⟨3958961,4214108⟩,
  ⟨3958887,4214037⟩,
  ⟨3958812,4213966⟩,
  ⟨3958737,4213896⟩,
  ⟨3958662,4213825⟩,
  ⟨3958587,4213754⟩,
  ⟨3958512,4213684⟩,
  ⟨3958437,4213613⟩,
  ⟨3958363,4213542⟩,
  ⟨3958288,4213472⟩,
  ⟨3958213,4213401⟩,
  ⟨3958138,4213331⟩,
  ⟨3958063,4213260⟩,
  ⟨3957989,4213190⟩
]

theorem screenB536700Block06368_06400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06368 screenB536700Boundary06400 screenB536700Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6368 screenB536700Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06400_06432 : List CellEndpoint := [
  ⟨3957914,4213119⟩,
  ⟨3957839,4213048⟩,
  ⟨3957764,4212978⟩,
  ⟨3957690,4212907⟩,
  ⟨3957615,4212837⟩,
  ⟨3957540,4212766⟩,
  ⟨3957466,4212696⟩,
  ⟨3957391,4212625⟩,
  ⟨3957316,4212555⟩,
  ⟨3957242,4212484⟩,
  ⟨3957167,4212414⟩,
  ⟨3957092,4212343⟩,
  ⟨3957018,4212273⟩,
  ⟨3956943,4212203⟩,
  ⟨3956868,4212132⟩,
  ⟨3956794,4212062⟩,
  ⟨3956719,4211991⟩,
  ⟨3956645,4211921⟩,
  ⟨3956570,4211851⟩,
  ⟨3956496,4211780⟩,
  ⟨3956421,4211710⟩,
  ⟨3956347,4211639⟩,
  ⟨3956272,4211569⟩,
  ⟨3956197,4211499⟩,
  ⟨3956123,4211428⟩,
  ⟨3956048,4211358⟩,
  ⟨3955974,4211288⟩,
  ⟨3955900,4211218⟩,
  ⟨3955825,4211147⟩,
  ⟨3955751,4211077⟩,
  ⟨3955676,4211007⟩,
  ⟨3955602,4210937⟩
]

theorem screenB536700Block06400_06432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06400 screenB536700Boundary06432 screenB536700Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6400 screenB536700Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06432_06464 : List CellEndpoint := [
  ⟨3955527,4210866⟩,
  ⟨3955453,4210796⟩,
  ⟨3955379,4210726⟩,
  ⟨3955304,4210656⟩,
  ⟨3955230,4210585⟩,
  ⟨3955155,4210515⟩,
  ⟨3955081,4210445⟩,
  ⟨3955007,4210375⟩,
  ⟨3954932,4210305⟩,
  ⟨3954858,4210235⟩,
  ⟨3954784,4210164⟩,
  ⟨3954709,4210094⟩,
  ⟨3954635,4210024⟩,
  ⟨3954561,4209954⟩,
  ⟨3954486,4209884⟩,
  ⟨3954412,4209814⟩,
  ⟨3954338,4209744⟩,
  ⟨3954264,4209674⟩,
  ⟨3954189,4209604⟩,
  ⟨3954115,4209534⟩,
  ⟨3954041,4209463⟩,
  ⟨3953967,4209393⟩,
  ⟨3953893,4209323⟩,
  ⟨3953818,4209253⟩,
  ⟨3953744,4209183⟩,
  ⟨3953670,4209113⟩,
  ⟨3953596,4209043⟩,
  ⟨3953522,4208973⟩,
  ⟨3953448,4208903⟩,
  ⟨3953374,4208833⟩,
  ⟨3953299,4208764⟩,
  ⟨3953225,4208694⟩
]

theorem screenB536700Block06432_06464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06432 screenB536700Boundary06464 screenB536700Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6432 screenB536700Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06464_06496 : List CellEndpoint := [
  ⟨3953151,4208624⟩,
  ⟨3953077,4208554⟩,
  ⟨3953003,4208484⟩,
  ⟨3952929,4208414⟩,
  ⟨3952855,4208344⟩,
  ⟨3952781,4208274⟩,
  ⟨3952707,4208204⟩,
  ⟨3952633,4208134⟩,
  ⟨3952559,4208065⟩,
  ⟨3952485,4207995⟩,
  ⟨3952411,4207925⟩,
  ⟨3952337,4207855⟩,
  ⟨3952263,4207785⟩,
  ⟨3952189,4207715⟩,
  ⟨3952115,4207646⟩,
  ⟨3952041,4207576⟩,
  ⟨3951967,4207506⟩,
  ⟨3951893,4207436⟩,
  ⟨3951819,4207367⟩,
  ⟨3951745,4207297⟩,
  ⟨3951671,4207227⟩,
  ⟨3951598,4207157⟩,
  ⟨3951524,4207088⟩,
  ⟨3951450,4207018⟩,
  ⟨3951376,4206948⟩,
  ⟨3951302,4206879⟩,
  ⟨3951228,4206809⟩,
  ⟨3951154,4206739⟩,
  ⟨3951081,4206670⟩,
  ⟨3951007,4206600⟩,
  ⟨3950933,4206530⟩,
  ⟨3950859,4206461⟩
]

theorem screenB536700Block06464_06496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06464 screenB536700Boundary06496 screenB536700Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6464 screenB536700Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06496_06528 : List CellEndpoint := [
  ⟨3950786,4206391⟩,
  ⟨3950712,4206321⟩,
  ⟨3950638,4206252⟩,
  ⟨3950564,4206182⟩,
  ⟨3950490,4206113⟩,
  ⟨3950417,4206043⟩,
  ⟨3950343,4205974⟩,
  ⟨3950269,4205904⟩,
  ⟨3950196,4205834⟩,
  ⟨3950122,4205765⟩,
  ⟨3950048,4205695⟩,
  ⟨3949975,4205626⟩,
  ⟨3949901,4205556⟩,
  ⟨3949827,4205487⟩,
  ⟨3949754,4205417⟩,
  ⟨3949680,4205348⟩,
  ⟨3949606,4205278⟩,
  ⟨3949533,4205209⟩,
  ⟨3949459,4205140⟩,
  ⟨3949386,4205070⟩,
  ⟨3949312,4205001⟩,
  ⟨3949238,4204931⟩,
  ⟨3949165,4204862⟩,
  ⟨3949091,4204793⟩,
  ⟨3949018,4204723⟩,
  ⟨3948944,4204654⟩,
  ⟨3948871,4204584⟩,
  ⟨3948797,4204515⟩,
  ⟨3948724,4204446⟩,
  ⟨3948650,4204376⟩,
  ⟨3948577,4204307⟩,
  ⟨3948503,4204238⟩
]

theorem screenB536700Block06496_06528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06496 screenB536700Boundary06528 screenB536700Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6496 screenB536700Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06528_06560 : List CellEndpoint := [
  ⟨3948430,4204168⟩,
  ⟨3948356,4204099⟩,
  ⟨3948283,4204030⟩,
  ⟨3948210,4203961⟩,
  ⟨3948136,4203891⟩,
  ⟨3948063,4203822⟩,
  ⟨3947989,4203753⟩,
  ⟨3947916,4203683⟩,
  ⟨3947843,4203614⟩,
  ⟨3947769,4203545⟩,
  ⟨3947696,4203476⟩,
  ⟨3947622,4203407⟩,
  ⟨3947549,4203337⟩,
  ⟨3947476,4203268⟩,
  ⟨3947402,4203199⟩,
  ⟨3947329,4203130⟩,
  ⟨3947256,4203061⟩,
  ⟨3947183,4202992⟩,
  ⟨3947109,4202922⟩,
  ⟨3947036,4202853⟩,
  ⟨3946963,4202784⟩,
  ⟨3946889,4202715⟩,
  ⟨3946816,4202646⟩,
  ⟨3946743,4202577⟩,
  ⟨3946670,4202508⟩,
  ⟨3946597,4202439⟩,
  ⟨3946523,4202370⟩,
  ⟨3946450,4202301⟩,
  ⟨3946377,4202232⟩,
  ⟨3946304,4202163⟩,
  ⟨3946231,4202094⟩,
  ⟨3946158,4202024⟩
]

theorem screenB536700Block06528_06560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06528 screenB536700Boundary06560 screenB536700Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6528 screenB536700Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06560_06592 : List CellEndpoint := [
  ⟨3946084,4201955⟩,
  ⟨3946011,4201886⟩,
  ⟨3945938,4201818⟩,
  ⟨3945865,4201749⟩,
  ⟨3945792,4201680⟩,
  ⟨3945719,4201611⟩,
  ⟨3945646,4201542⟩,
  ⟨3945573,4201473⟩,
  ⟨3945500,4201404⟩,
  ⟨3945427,4201335⟩,
  ⟨3945354,4201266⟩,
  ⟨3945280,4201197⟩,
  ⟨3945207,4201128⟩,
  ⟨3945134,4201059⟩,
  ⟨3945061,4200990⟩,
  ⟨3944988,4200922⟩,
  ⟨3944915,4200853⟩,
  ⟨3944842,4200784⟩,
  ⟨3944770,4200715⟩,
  ⟨3944697,4200646⟩,
  ⟨3944624,4200577⟩,
  ⟨3944551,4200509⟩,
  ⟨3944478,4200440⟩,
  ⟨3944405,4200371⟩,
  ⟨3944332,4200302⟩,
  ⟨3944259,4200233⟩,
  ⟨3944186,4200165⟩,
  ⟨3944113,4200096⟩,
  ⟨3944040,4200027⟩,
  ⟨3943968,4199958⟩,
  ⟨3943895,4199890⟩,
  ⟨3943822,4199821⟩
]

theorem screenB536700Block06560_06592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06560 screenB536700Boundary06592 screenB536700Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6560 screenB536700Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06592_06624 : List CellEndpoint := [
  ⟨3943749,4199752⟩,
  ⟨3943676,4199684⟩,
  ⟨3943603,4199615⟩,
  ⟨3943531,4199546⟩,
  ⟨3943458,4199478⟩,
  ⟨3943385,4199409⟩,
  ⟨3943312,4199340⟩,
  ⟨3943240,4199272⟩,
  ⟨3943167,4199203⟩,
  ⟨3943094,4199134⟩,
  ⟨3943021,4199066⟩,
  ⟨3942949,4198997⟩,
  ⟨3942876,4198929⟩,
  ⟨3942803,4198860⟩,
  ⟨3942730,4198791⟩,
  ⟨3942658,4198723⟩,
  ⟨3942585,4198654⟩,
  ⟨3942512,4198586⟩,
  ⟨3942440,4198517⟩,
  ⟨3942367,4198449⟩,
  ⟨3942295,4198380⟩,
  ⟨3942222,4198312⟩,
  ⟨3942149,4198243⟩,
  ⟨3942077,4198175⟩,
  ⟨3942004,4198106⟩,
  ⟨3941931,4198038⟩,
  ⟨3941859,4197969⟩,
  ⟨3941786,4197901⟩,
  ⟨3941714,4197832⟩,
  ⟨3941641,4197764⟩,
  ⟨3941569,4197696⟩,
  ⟨3941496,4197627⟩
]

theorem screenB536700Block06592_06624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06592 screenB536700Boundary06624 screenB536700Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6592 screenB536700Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06624_06656 : List CellEndpoint := [
  ⟨3941424,4197559⟩,
  ⟨3941351,4197490⟩,
  ⟨3941279,4197422⟩,
  ⟨3941206,4197354⟩,
  ⟨3941134,4197285⟩,
  ⟨3941061,4197217⟩,
  ⟨3940989,4197149⟩,
  ⟨3940916,4197080⟩,
  ⟨3940844,4197012⟩,
  ⟨3940771,4196944⟩,
  ⟨3940699,4196875⟩,
  ⟨3940626,4196807⟩,
  ⟨3940554,4196739⟩,
  ⟨3940482,4196670⟩,
  ⟨3940409,4196602⟩,
  ⟨3940337,4196534⟩,
  ⟨3940264,4196466⟩,
  ⟨3940192,4196397⟩,
  ⟨3940120,4196329⟩,
  ⟨3940047,4196261⟩,
  ⟨3939975,4196193⟩,
  ⟨3939903,4196124⟩,
  ⟨3939830,4196056⟩,
  ⟨3939758,4195988⟩,
  ⟨3939686,4195920⟩,
  ⟨3939614,4195852⟩,
  ⟨3939541,4195784⟩,
  ⟨3939469,4195715⟩,
  ⟨3939397,4195647⟩,
  ⟨3939325,4195579⟩,
  ⟨3939252,4195511⟩,
  ⟨3939180,4195443⟩
]

theorem screenB536700Block06624_06656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06624 screenB536700Boundary06656 screenB536700Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6624 screenB536700Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06656_06688 : List CellEndpoint := [
  ⟨3939108,4195375⟩,
  ⟨3939036,4195307⟩,
  ⟨3938963,4195239⟩,
  ⟨3938891,4195170⟩,
  ⟨3938819,4195102⟩,
  ⟨3938747,4195034⟩,
  ⟨3938675,4194966⟩,
  ⟨3938603,4194898⟩,
  ⟨3938530,4194830⟩,
  ⟨3938458,4194762⟩,
  ⟨3938386,4194694⟩,
  ⟨3938314,4194626⟩,
  ⟨3938242,4194558⟩,
  ⟨3938170,4194490⟩,
  ⟨3938098,4194422⟩,
  ⟨3938026,4194354⟩,
  ⟨3937954,4194286⟩,
  ⟨3937882,4194218⟩,
  ⟨3937810,4194150⟩,
  ⟨3937738,4194082⟩,
  ⟨3937666,4194015⟩,
  ⟨3937594,4193947⟩,
  ⟨3937522,4193879⟩,
  ⟨3937450,4193811⟩,
  ⟨3937378,4193743⟩,
  ⟨3937306,4193675⟩,
  ⟨3937234,4193607⟩,
  ⟨3937162,4193539⟩,
  ⟨3937090,4193471⟩,
  ⟨3937018,4193404⟩,
  ⟨3936946,4193336⟩,
  ⟨3936874,4193268⟩
]

theorem screenB536700Block06656_06688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06656 screenB536700Boundary06688 screenB536700Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6656 screenB536700Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06688_06720 : List CellEndpoint := [
  ⟨3936802,4193200⟩,
  ⟨3936730,4193132⟩,
  ⟨3936658,4193065⟩,
  ⟨3936586,4192997⟩,
  ⟨3936515,4192929⟩,
  ⟨3936443,4192861⟩,
  ⟨3936371,4192793⟩,
  ⟨3936299,4192726⟩,
  ⟨3936227,4192658⟩,
  ⟨3936155,4192590⟩,
  ⟨3936083,4192523⟩,
  ⟨3936012,4192455⟩,
  ⟨3935940,4192387⟩,
  ⟨3935868,4192319⟩,
  ⟨3935796,4192252⟩,
  ⟨3935725,4192184⟩,
  ⟨3935653,4192116⟩,
  ⟨3935581,4192049⟩,
  ⟨3935509,4191981⟩,
  ⟨3935438,4191913⟩,
  ⟨3935366,4191846⟩,
  ⟨3935294,4191778⟩,
  ⟨3935222,4191711⟩,
  ⟨3935151,4191643⟩,
  ⟨3935079,4191575⟩,
  ⟨3935007,4191508⟩,
  ⟨3934936,4191440⟩,
  ⟨3934864,4191373⟩,
  ⟨3934792,4191305⟩,
  ⟨3934721,4191238⟩,
  ⟨3934649,4191170⟩,
  ⟨3934578,4191102⟩
]

theorem screenB536700Block06688_06720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06688 screenB536700Boundary06720 screenB536700Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6688 screenB536700Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06720_06752 : List CellEndpoint := [
  ⟨3934506,4191035⟩,
  ⟨3934434,4190967⟩,
  ⟨3934363,4190900⟩,
  ⟨3934291,4190832⟩,
  ⟨3934220,4190765⟩,
  ⟨3934148,4190697⟩,
  ⟨3934076,4190630⟩,
  ⟨3934005,4190563⟩,
  ⟨3933933,4190495⟩,
  ⟨3933862,4190428⟩,
  ⟨3933790,4190360⟩,
  ⟨3933719,4190293⟩,
  ⟨3933647,4190225⟩,
  ⟨3933576,4190158⟩,
  ⟨3933504,4190091⟩,
  ⟨3933433,4190023⟩,
  ⟨3933361,4189956⟩,
  ⟨3933290,4189888⟩,
  ⟨3933218,4189821⟩,
  ⟨3933147,4189754⟩,
  ⟨3933076,4189686⟩,
  ⟨3933004,4189619⟩,
  ⟨3932933,4189552⟩,
  ⟨3932861,4189484⟩,
  ⟨3932790,4189417⟩,
  ⟨3932719,4189350⟩,
  ⟨3932647,4189283⟩,
  ⟨3932576,4189215⟩,
  ⟨3932504,4189148⟩,
  ⟨3932433,4189081⟩,
  ⟨3932362,4189014⟩,
  ⟨3932290,4188946⟩
]

theorem screenB536700Block06720_06752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06720 screenB536700Boundary06752 screenB536700Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6720 screenB536700Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06752_06784 : List CellEndpoint := [
  ⟨3932219,4188879⟩,
  ⟨3932148,4188812⟩,
  ⟨3932077,4188745⟩,
  ⟨3932005,4188677⟩,
  ⟨3931934,4188610⟩,
  ⟨3931863,4188543⟩,
  ⟨3931791,4188476⟩,
  ⟨3931720,4188409⟩,
  ⟨3931649,4188341⟩,
  ⟨3931578,4188274⟩,
  ⟨3931507,4188207⟩,
  ⟨3931435,4188140⟩,
  ⟨3931364,4188073⟩,
  ⟨3931293,4188006⟩,
  ⟨3931222,4187939⟩,
  ⟨3931151,4187872⟩,
  ⟨3931079,4187805⟩,
  ⟨3931008,4187737⟩,
  ⟨3930937,4187670⟩,
  ⟨3930866,4187603⟩,
  ⟨3930795,4187536⟩,
  ⟨3930724,4187469⟩,
  ⟨3930653,4187402⟩,
  ⟨3930581,4187335⟩,
  ⟨3930510,4187268⟩,
  ⟨3930439,4187201⟩,
  ⟨3930368,4187134⟩,
  ⟨3930297,4187067⟩,
  ⟨3930226,4187000⟩,
  ⟨3930155,4186933⟩,
  ⟨3930084,4186866⟩,
  ⟨3930013,4186799⟩
]

theorem screenB536700Block06752_06784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06752 screenB536700Boundary06784 screenB536700Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6752 screenB536700Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06784_06816 : List CellEndpoint := [
  ⟨3929942,4186732⟩,
  ⟨3929871,4186665⟩,
  ⟨3929800,4186598⟩,
  ⟨3929729,4186532⟩,
  ⟨3929658,4186465⟩,
  ⟨3929587,4186398⟩,
  ⟨3929516,4186331⟩,
  ⟨3929445,4186264⟩,
  ⟨3929374,4186197⟩,
  ⟨3929303,4186130⟩,
  ⟨3929232,4186063⟩,
  ⟨3929161,4185996⟩,
  ⟨3929090,4185930⟩,
  ⟨3929020,4185863⟩,
  ⟨3928949,4185796⟩,
  ⟨3928878,4185729⟩,
  ⟨3928807,4185662⟩,
  ⟨3928736,4185596⟩,
  ⟨3928665,4185529⟩,
  ⟨3928594,4185462⟩,
  ⟨3928524,4185395⟩,
  ⟨3928453,4185328⟩,
  ⟨3928382,4185262⟩,
  ⟨3928311,4185195⟩,
  ⟨3928240,4185128⟩,
  ⟨3928170,4185062⟩,
  ⟨3928099,4184995⟩,
  ⟨3928028,4184928⟩,
  ⟨3927957,4184861⟩,
  ⟨3927886,4184795⟩,
  ⟨3927816,4184728⟩,
  ⟨3927745,4184661⟩
]

theorem screenB536700Block06784_06816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06784 screenB536700Boundary06816 screenB536700Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6784 screenB536700Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06816_06848 : List CellEndpoint := [
  ⟨3927674,4184595⟩,
  ⟨3927604,4184528⟩,
  ⟨3927533,4184461⟩,
  ⟨3927462,4184395⟩,
  ⟨3927391,4184328⟩,
  ⟨3927321,4184261⟩,
  ⟨3927250,4184195⟩,
  ⟨3927179,4184128⟩,
  ⟨3927109,4184062⟩,
  ⟨3927038,4183995⟩,
  ⟨3926968,4183929⟩,
  ⟨3926897,4183862⟩,
  ⟨3926826,4183795⟩,
  ⟨3926756,4183729⟩,
  ⟨3926685,4183662⟩,
  ⟨3926614,4183596⟩,
  ⟨3926544,4183529⟩,
  ⟨3926473,4183463⟩,
  ⟨3926403,4183396⟩,
  ⟨3926332,4183330⟩,
  ⟨3926262,4183263⟩,
  ⟨3926191,4183197⟩,
  ⟨3926121,4183130⟩,
  ⟨3926050,4183064⟩,
  ⟨3925980,4182997⟩,
  ⟨3925909,4182931⟩,
  ⟨3925839,4182864⟩,
  ⟨3925768,4182798⟩,
  ⟨3925698,4182732⟩,
  ⟨3925627,4182665⟩,
  ⟨3925557,4182599⟩,
  ⟨3925486,4182532⟩
]

theorem screenB536700Block06816_06848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06816 screenB536700Boundary06848 screenB536700Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6816 screenB536700Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06848_06880 : List CellEndpoint := [
  ⟨3925416,4182466⟩,
  ⟨3925345,4182400⟩,
  ⟨3925275,4182333⟩,
  ⟨3925204,4182267⟩,
  ⟨3925134,4182201⟩,
  ⟨3925064,4182134⟩,
  ⟨3924993,4182068⟩,
  ⟨3924923,4182002⟩,
  ⟨3924853,4181935⟩,
  ⟨3924782,4181869⟩,
  ⟨3924712,4181803⟩,
  ⟨3924641,4181736⟩,
  ⟨3924571,4181670⟩,
  ⟨3924501,4181604⟩,
  ⟨3924430,4181538⟩,
  ⟨3924360,4181471⟩,
  ⟨3924290,4181405⟩,
  ⟨3924220,4181339⟩,
  ⟨3924149,4181273⟩,
  ⟨3924079,4181206⟩,
  ⟨3924009,4181140⟩,
  ⟨3923939,4181074⟩,
  ⟨3923868,4181008⟩,
  ⟨3923798,4180942⟩,
  ⟨3923728,4180875⟩,
  ⟨3923658,4180809⟩,
  ⟨3923587,4180743⟩,
  ⟨3923517,4180677⟩,
  ⟨3923447,4180611⟩,
  ⟨3923377,4180545⟩,
  ⟨3923307,4180479⟩,
  ⟨3923237,4180413⟩
]

theorem screenB536700Block06848_06880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06848 screenB536700Boundary06880 screenB536700Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6848 screenB536700Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06880_06912 : List CellEndpoint := [
  ⟨3923166,4180346⟩,
  ⟨3923096,4180280⟩,
  ⟨3923026,4180214⟩,
  ⟨3922956,4180148⟩,
  ⟨3922886,4180082⟩,
  ⟨3922816,4180016⟩,
  ⟨3922746,4179950⟩,
  ⟨3922676,4179884⟩,
  ⟨3922606,4179818⟩,
  ⟨3922535,4179752⟩,
  ⟨3922465,4179686⟩,
  ⟨3922395,4179620⟩,
  ⟨3922325,4179554⟩,
  ⟨3922255,4179488⟩,
  ⟨3922185,4179422⟩,
  ⟨3922115,4179356⟩,
  ⟨3922045,4179290⟩,
  ⟨3921975,4179224⟩,
  ⟨3921905,4179158⟩,
  ⟨3921835,4179092⟩,
  ⟨3921765,4179026⟩,
  ⟨3921695,4178960⟩,
  ⟨3921625,4178894⟩,
  ⟨3921555,4178828⟩,
  ⟨3921485,4178762⟩,
  ⟨3921416,4178697⟩,
  ⟨3921346,4178631⟩,
  ⟨3921276,4178565⟩,
  ⟨3921206,4178499⟩,
  ⟨3921136,4178433⟩,
  ⟨3921066,4178367⟩,
  ⟨3920996,4178301⟩
]

theorem screenB536700Block06880_06912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06880 screenB536700Boundary06912 screenB536700Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6880 screenB536700Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06912_06944 : List CellEndpoint := [
  ⟨3920926,4178236⟩,
  ⟨3920856,4178170⟩,
  ⟨3920787,4178104⟩,
  ⟨3920717,4178038⟩,
  ⟨3920647,4177972⟩,
  ⟨3920577,4177907⟩,
  ⟨3920507,4177841⟩,
  ⟨3920438,4177775⟩,
  ⟨3920368,4177709⟩,
  ⟨3920298,4177644⟩,
  ⟨3920228,4177578⟩,
  ⟨3920158,4177512⟩,
  ⟨3920089,4177446⟩,
  ⟨3920019,4177381⟩,
  ⟨3919949,4177315⟩,
  ⟨3919879,4177249⟩,
  ⟨3919810,4177184⟩,
  ⟨3919740,4177118⟩,
  ⟨3919670,4177052⟩,
  ⟨3919601,4176986⟩,
  ⟨3919531,4176921⟩,
  ⟨3919461,4176855⟩,
  ⟨3919391,4176790⟩,
  ⟨3919322,4176724⟩,
  ⟨3919252,4176658⟩,
  ⟨3919182,4176593⟩,
  ⟨3919113,4176527⟩,
  ⟨3919043,4176461⟩,
  ⟨3918974,4176396⟩,
  ⟨3918904,4176330⟩,
  ⟨3918834,4176265⟩,
  ⟨3918765,4176199⟩
]

theorem screenB536700Block06912_06944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06912 screenB536700Boundary06944 screenB536700Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6912 screenB536700Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06944_06976 : List CellEndpoint := [
  ⟨3918695,4176134⟩,
  ⟨3918626,4176068⟩,
  ⟨3918556,4176003⟩,
  ⟨3918487,4175937⟩,
  ⟨3918417,4175871⟩,
  ⟨3918347,4175806⟩,
  ⟨3918278,4175740⟩,
  ⟨3918208,4175675⟩,
  ⟨3918139,4175609⟩,
  ⟨3918069,4175544⟩,
  ⟨3918000,4175479⟩,
  ⟨3917930,4175413⟩,
  ⟨3917861,4175348⟩,
  ⟨3917791,4175282⟩,
  ⟨3917722,4175217⟩,
  ⟨3917652,4175151⟩,
  ⟨3917583,4175086⟩,
  ⟨3917514,4175020⟩,
  ⟨3917444,4174955⟩,
  ⟨3917375,4174890⟩,
  ⟨3917305,4174824⟩,
  ⟨3917236,4174759⟩,
  ⟨3917166,4174694⟩,
  ⟨3917097,4174628⟩,
  ⟨3917028,4174563⟩,
  ⟨3916958,4174497⟩,
  ⟨3916889,4174432⟩,
  ⟨3916820,4174367⟩,
  ⟨3916750,4174301⟩,
  ⟨3916681,4174236⟩,
  ⟨3916612,4174171⟩,
  ⟨3916542,4174106⟩
]

theorem screenB536700Block06944_06976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06944 screenB536700Boundary06976 screenB536700Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6944 screenB536700Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06976_07008 : List CellEndpoint := [
  ⟨3916473,4174040⟩,
  ⟨3916404,4173975⟩,
  ⟨3916334,4173910⟩,
  ⟨3916265,4173844⟩,
  ⟨3916196,4173779⟩,
  ⟨3916127,4173714⟩,
  ⟨3916057,4173649⟩,
  ⟨3915988,4173584⟩,
  ⟨3915919,4173518⟩,
  ⟨3915850,4173453⟩,
  ⟨3915780,4173388⟩,
  ⟨3915711,4173323⟩,
  ⟨3915642,4173258⟩,
  ⟨3915573,4173192⟩,
  ⟨3915504,4173127⟩,
  ⟨3915434,4173062⟩,
  ⟨3915365,4172997⟩,
  ⟨3915296,4172932⟩,
  ⟨3915227,4172867⟩,
  ⟨3915158,4172801⟩,
  ⟨3915089,4172736⟩,
  ⟨3915019,4172671⟩,
  ⟨3914950,4172606⟩,
  ⟨3914881,4172541⟩,
  ⟨3914812,4172476⟩,
  ⟨3914743,4172411⟩,
  ⟨3914674,4172346⟩,
  ⟨3914605,4172281⟩,
  ⟨3914536,4172216⟩,
  ⟨3914467,4172151⟩,
  ⟨3914398,4172086⟩,
  ⟨3914329,4172021⟩
]

theorem screenB536700Block06976_07008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06976 screenB536700Boundary07008 screenB536700Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 6976 screenB536700Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07008_07040 : List CellEndpoint := [
  ⟨3914260,4171956⟩,
  ⟨3914191,4171891⟩,
  ⟨3914122,4171826⟩,
  ⟨3914053,4171761⟩,
  ⟨3913984,4171696⟩,
  ⟨3913915,4171631⟩,
  ⟨3913846,4171566⟩,
  ⟨3913777,4171501⟩,
  ⟨3913708,4171436⟩,
  ⟨3913639,4171371⟩,
  ⟨3913570,4171306⟩,
  ⟨3913501,4171241⟩,
  ⟨3913432,4171176⟩,
  ⟨3913363,4171111⟩,
  ⟨3913294,4171046⟩,
  ⟨3913225,4170981⟩,
  ⟨3913156,4170917⟩,
  ⟨3913088,4170852⟩,
  ⟨3913019,4170787⟩,
  ⟨3912950,4170722⟩,
  ⟨3912881,4170657⟩,
  ⟨3912812,4170592⟩,
  ⟨3912743,4170527⟩,
  ⟨3912674,4170463⟩,
  ⟨3912606,4170398⟩,
  ⟨3912537,4170333⟩,
  ⟨3912468,4170268⟩,
  ⟨3912399,4170203⟩,
  ⟨3912330,4170139⟩,
  ⟨3912262,4170074⟩,
  ⟨3912193,4170009⟩,
  ⟨3912124,4169944⟩
]

theorem screenB536700Block07008_07040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07008 screenB536700Boundary07040 screenB536700Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7008 screenB536700Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07040_07072 : List CellEndpoint := [
  ⟨3912055,4169880⟩,
  ⟨3911986,4169815⟩,
  ⟨3911918,4169750⟩,
  ⟨3911849,4169685⟩,
  ⟨3911780,4169621⟩,
  ⟨3911712,4169556⟩,
  ⟨3911643,4169491⟩,
  ⟨3911574,4169427⟩,
  ⟨3911505,4169362⟩,
  ⟨3911437,4169297⟩,
  ⟨3911368,4169232⟩,
  ⟨3911299,4169168⟩,
  ⟨3911231,4169103⟩,
  ⟨3911162,4169039⟩,
  ⟨3911094,4168974⟩,
  ⟨3911025,4168909⟩,
  ⟨3910956,4168845⟩,
  ⟨3910888,4168780⟩,
  ⟨3910819,4168715⟩,
  ⟨3910750,4168651⟩,
  ⟨3910682,4168586⟩,
  ⟨3910613,4168522⟩,
  ⟨3910545,4168457⟩,
  ⟨3910476,4168393⟩,
  ⟨3910408,4168328⟩,
  ⟨3910339,4168263⟩,
  ⟨3910271,4168199⟩,
  ⟨3910202,4168134⟩,
  ⟨3910133,4168070⟩,
  ⟨3910065,4168005⟩,
  ⟨3909996,4167941⟩,
  ⟨3909928,4167876⟩
]

theorem screenB536700Block07040_07072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07040 screenB536700Boundary07072 screenB536700Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7040 screenB536700Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07072_07104 : List CellEndpoint := [
  ⟨3909859,4167812⟩,
  ⟨3909791,4167747⟩,
  ⟨3909723,4167683⟩,
  ⟨3909654,4167618⟩,
  ⟨3909586,4167554⟩,
  ⟨3909517,4167490⟩,
  ⟨3909449,4167425⟩,
  ⟨3909380,4167361⟩,
  ⟨3909312,4167296⟩,
  ⟨3909243,4167232⟩,
  ⟨3909175,4167167⟩,
  ⟨3909107,4167103⟩,
  ⟨3909038,4167039⟩,
  ⟨3908970,4166974⟩,
  ⟨3908902,4166910⟩,
  ⟨3908833,4166846⟩,
  ⟨3908765,4166781⟩,
  ⟨3908696,4166717⟩,
  ⟨3908628,4166653⟩,
  ⟨3908560,4166588⟩,
  ⟨3908491,4166524⟩,
  ⟨3908423,4166460⟩,
  ⟨3908355,4166395⟩,
  ⟨3908287,4166331⟩,
  ⟨3908218,4166267⟩,
  ⟨3908150,4166202⟩,
  ⟨3908082,4166138⟩,
  ⟨3908013,4166074⟩,
  ⟨3907945,4166010⟩,
  ⟨3907877,4165945⟩,
  ⟨3907809,4165881⟩,
  ⟨3907740,4165817⟩
]

theorem screenB536700Block07072_07104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07072 screenB536700Boundary07104 screenB536700Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7072 screenB536700Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07104_07136 : List CellEndpoint := [
  ⟨3907672,4165753⟩,
  ⟨3907604,4165688⟩,
  ⟨3907536,4165624⟩,
  ⟨3907468,4165560⟩,
  ⟨3907399,4165496⟩,
  ⟨3907331,4165432⟩,
  ⟨3907263,4165367⟩,
  ⟨3907195,4165303⟩,
  ⟨3907127,4165239⟩,
  ⟨3907059,4165175⟩,
  ⟨3906991,4165111⟩,
  ⟨3906922,4165047⟩,
  ⟨3906854,4164983⟩,
  ⟨3906786,4164918⟩,
  ⟨3906718,4164854⟩,
  ⟨3906650,4164790⟩,
  ⟨3906582,4164726⟩,
  ⟨3906514,4164662⟩,
  ⟨3906446,4164598⟩,
  ⟨3906378,4164534⟩,
  ⟨3906310,4164470⟩,
  ⟨3906242,4164406⟩,
  ⟨3906174,4164342⟩,
  ⟨3906106,4164278⟩,
  ⟨3906038,4164214⟩,
  ⟨3905970,4164150⟩,
  ⟨3905902,4164086⟩,
  ⟨3905834,4164022⟩,
  ⟨3905766,4163958⟩,
  ⟨3905698,4163894⟩,
  ⟨3905630,4163830⟩,
  ⟨3905562,4163766⟩
]

theorem screenB536700Block07104_07136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07104 screenB536700Boundary07136 screenB536700Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7104 screenB536700Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows07136_07168 : List CellEndpoint := [
  ⟨3905494,4163702⟩,
  ⟨3905426,4163638⟩,
  ⟨3905358,4163574⟩,
  ⟨3905290,4163510⟩,
  ⟨3905222,4163446⟩,
  ⟨3905154,4163382⟩,
  ⟨3905086,4163318⟩,
  ⟨3905018,4163254⟩,
  ⟨3904950,4163190⟩,
  ⟨3904882,4163126⟩,
  ⟨3904815,4163063⟩,
  ⟨3904747,4162999⟩,
  ⟨3904679,4162935⟩,
  ⟨3904611,4162871⟩,
  ⟨3904543,4162807⟩,
  ⟨3904475,4162743⟩,
  ⟨3904408,4162679⟩,
  ⟨3904340,4162616⟩,
  ⟨3904272,4162552⟩,
  ⟨3904204,4162488⟩,
  ⟨3904136,4162424⟩,
  ⟨3904069,4162360⟩,
  ⟨3904001,4162297⟩,
  ⟨3903933,4162233⟩,
  ⟨3903865,4162169⟩,
  ⟨3903798,4162105⟩,
  ⟨3903730,4162042⟩,
  ⟨3903662,4161978⟩,
  ⟨3903594,4161914⟩,
  ⟨3903527,4161850⟩,
  ⟨3903459,4161787⟩,
  ⟨3903391,4161723⟩
]

theorem screenB536700Block07136_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07136 screenB536700Boundary07168 screenB536700Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 7136 screenB536700Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows06144_06208 : List CellEndpoint := screenB536700Rows06144_06176++screenB536700Rows06176_06208
theorem screenB536700Block06144_06208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary06208 screenB536700Rows06144_06208 :=
  screenB536700Block06144_06176.append screenB536700Block06176_06208

def screenB536700Rows06208_06272 : List CellEndpoint := screenB536700Rows06208_06240++screenB536700Rows06240_06272
theorem screenB536700Block06208_06272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06208 screenB536700Boundary06272 screenB536700Rows06208_06272 :=
  screenB536700Block06208_06240.append screenB536700Block06240_06272

def screenB536700Rows06144_06272 : List CellEndpoint := screenB536700Rows06144_06208++screenB536700Rows06208_06272
theorem screenB536700Block06144_06272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary06272 screenB536700Rows06144_06272 :=
  screenB536700Block06144_06208.append screenB536700Block06208_06272

def screenB536700Rows06272_06336 : List CellEndpoint := screenB536700Rows06272_06304++screenB536700Rows06304_06336
theorem screenB536700Block06272_06336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06272 screenB536700Boundary06336 screenB536700Rows06272_06336 :=
  screenB536700Block06272_06304.append screenB536700Block06304_06336

def screenB536700Rows06336_06400 : List CellEndpoint := screenB536700Rows06336_06368++screenB536700Rows06368_06400
theorem screenB536700Block06336_06400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06336 screenB536700Boundary06400 screenB536700Rows06336_06400 :=
  screenB536700Block06336_06368.append screenB536700Block06368_06400

def screenB536700Rows06272_06400 : List CellEndpoint := screenB536700Rows06272_06336++screenB536700Rows06336_06400
theorem screenB536700Block06272_06400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06272 screenB536700Boundary06400 screenB536700Rows06272_06400 :=
  screenB536700Block06272_06336.append screenB536700Block06336_06400

def screenB536700Rows06144_06400 : List CellEndpoint := screenB536700Rows06144_06272++screenB536700Rows06272_06400
theorem screenB536700Block06144_06400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary06400 screenB536700Rows06144_06400 :=
  screenB536700Block06144_06272.append screenB536700Block06272_06400

def screenB536700Rows06400_06464 : List CellEndpoint := screenB536700Rows06400_06432++screenB536700Rows06432_06464
theorem screenB536700Block06400_06464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06400 screenB536700Boundary06464 screenB536700Rows06400_06464 :=
  screenB536700Block06400_06432.append screenB536700Block06432_06464

def screenB536700Rows06464_06528 : List CellEndpoint := screenB536700Rows06464_06496++screenB536700Rows06496_06528
theorem screenB536700Block06464_06528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06464 screenB536700Boundary06528 screenB536700Rows06464_06528 :=
  screenB536700Block06464_06496.append screenB536700Block06496_06528

def screenB536700Rows06400_06528 : List CellEndpoint := screenB536700Rows06400_06464++screenB536700Rows06464_06528
theorem screenB536700Block06400_06528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06400 screenB536700Boundary06528 screenB536700Rows06400_06528 :=
  screenB536700Block06400_06464.append screenB536700Block06464_06528

def screenB536700Rows06528_06592 : List CellEndpoint := screenB536700Rows06528_06560++screenB536700Rows06560_06592
theorem screenB536700Block06528_06592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06528 screenB536700Boundary06592 screenB536700Rows06528_06592 :=
  screenB536700Block06528_06560.append screenB536700Block06560_06592

def screenB536700Rows06592_06656 : List CellEndpoint := screenB536700Rows06592_06624++screenB536700Rows06624_06656
theorem screenB536700Block06592_06656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06592 screenB536700Boundary06656 screenB536700Rows06592_06656 :=
  screenB536700Block06592_06624.append screenB536700Block06624_06656

def screenB536700Rows06528_06656 : List CellEndpoint := screenB536700Rows06528_06592++screenB536700Rows06592_06656
theorem screenB536700Block06528_06656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06528 screenB536700Boundary06656 screenB536700Rows06528_06656 :=
  screenB536700Block06528_06592.append screenB536700Block06592_06656

def screenB536700Rows06400_06656 : List CellEndpoint := screenB536700Rows06400_06528++screenB536700Rows06528_06656
theorem screenB536700Block06400_06656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06400 screenB536700Boundary06656 screenB536700Rows06400_06656 :=
  screenB536700Block06400_06528.append screenB536700Block06528_06656

def screenB536700Rows06144_06656 : List CellEndpoint := screenB536700Rows06144_06400++screenB536700Rows06400_06656
theorem screenB536700Block06144_06656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary06656 screenB536700Rows06144_06656 :=
  screenB536700Block06144_06400.append screenB536700Block06400_06656

def screenB536700Rows06656_06720 : List CellEndpoint := screenB536700Rows06656_06688++screenB536700Rows06688_06720
theorem screenB536700Block06656_06720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06656 screenB536700Boundary06720 screenB536700Rows06656_06720 :=
  screenB536700Block06656_06688.append screenB536700Block06688_06720

def screenB536700Rows06720_06784 : List CellEndpoint := screenB536700Rows06720_06752++screenB536700Rows06752_06784
theorem screenB536700Block06720_06784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06720 screenB536700Boundary06784 screenB536700Rows06720_06784 :=
  screenB536700Block06720_06752.append screenB536700Block06752_06784

def screenB536700Rows06656_06784 : List CellEndpoint := screenB536700Rows06656_06720++screenB536700Rows06720_06784
theorem screenB536700Block06656_06784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06656 screenB536700Boundary06784 screenB536700Rows06656_06784 :=
  screenB536700Block06656_06720.append screenB536700Block06720_06784

def screenB536700Rows06784_06848 : List CellEndpoint := screenB536700Rows06784_06816++screenB536700Rows06816_06848
theorem screenB536700Block06784_06848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06784 screenB536700Boundary06848 screenB536700Rows06784_06848 :=
  screenB536700Block06784_06816.append screenB536700Block06816_06848

def screenB536700Rows06848_06912 : List CellEndpoint := screenB536700Rows06848_06880++screenB536700Rows06880_06912
theorem screenB536700Block06848_06912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06848 screenB536700Boundary06912 screenB536700Rows06848_06912 :=
  screenB536700Block06848_06880.append screenB536700Block06880_06912

def screenB536700Rows06784_06912 : List CellEndpoint := screenB536700Rows06784_06848++screenB536700Rows06848_06912
theorem screenB536700Block06784_06912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06784 screenB536700Boundary06912 screenB536700Rows06784_06912 :=
  screenB536700Block06784_06848.append screenB536700Block06848_06912

def screenB536700Rows06656_06912 : List CellEndpoint := screenB536700Rows06656_06784++screenB536700Rows06784_06912
theorem screenB536700Block06656_06912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06656 screenB536700Boundary06912 screenB536700Rows06656_06912 :=
  screenB536700Block06656_06784.append screenB536700Block06784_06912

def screenB536700Rows06912_06976 : List CellEndpoint := screenB536700Rows06912_06944++screenB536700Rows06944_06976
theorem screenB536700Block06912_06976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06912 screenB536700Boundary06976 screenB536700Rows06912_06976 :=
  screenB536700Block06912_06944.append screenB536700Block06944_06976

def screenB536700Rows06976_07040 : List CellEndpoint := screenB536700Rows06976_07008++screenB536700Rows07008_07040
theorem screenB536700Block06976_07040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06976 screenB536700Boundary07040 screenB536700Rows06976_07040 :=
  screenB536700Block06976_07008.append screenB536700Block07008_07040

def screenB536700Rows06912_07040 : List CellEndpoint := screenB536700Rows06912_06976++screenB536700Rows06976_07040
theorem screenB536700Block06912_07040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06912 screenB536700Boundary07040 screenB536700Rows06912_07040 :=
  screenB536700Block06912_06976.append screenB536700Block06976_07040

def screenB536700Rows07040_07104 : List CellEndpoint := screenB536700Rows07040_07072++screenB536700Rows07072_07104
theorem screenB536700Block07040_07104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07040 screenB536700Boundary07104 screenB536700Rows07040_07104 :=
  screenB536700Block07040_07072.append screenB536700Block07072_07104

def screenB536700Rows07104_07168 : List CellEndpoint := screenB536700Rows07104_07136++screenB536700Rows07136_07168
theorem screenB536700Block07104_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07104 screenB536700Boundary07168 screenB536700Rows07104_07168 :=
  screenB536700Block07104_07136.append screenB536700Block07136_07168

def screenB536700Rows07040_07168 : List CellEndpoint := screenB536700Rows07040_07104++screenB536700Rows07104_07168
theorem screenB536700Block07040_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary07040 screenB536700Boundary07168 screenB536700Rows07040_07168 :=
  screenB536700Block07040_07104.append screenB536700Block07104_07168

def screenB536700Rows06912_07168 : List CellEndpoint := screenB536700Rows06912_07040++screenB536700Rows07040_07168
theorem screenB536700Block06912_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06912 screenB536700Boundary07168 screenB536700Rows06912_07168 :=
  screenB536700Block06912_07040.append screenB536700Block07040_07168

def screenB536700Rows06656_07168 : List CellEndpoint := screenB536700Rows06656_06912++screenB536700Rows06912_07168
theorem screenB536700Block06656_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06656 screenB536700Boundary07168 screenB536700Rows06656_07168 :=
  screenB536700Block06656_06912.append screenB536700Block06912_07168

def screenB536700Rows06144_07168 : List CellEndpoint := screenB536700Rows06144_06656++screenB536700Rows06656_07168
theorem screenB536700Block06144_07168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary07168 screenB536700Rows06144_07168 :=
  screenB536700Block06144_06656.append screenB536700Block06656_07168

end V8.RealModel.ScreenGrid
