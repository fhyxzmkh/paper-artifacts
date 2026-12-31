import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows06144_06176 : List CellEndpoint := [
  ⟨3979554,4233555⟩,
  ⟨3979476,4233482⟩,
  ⟨3979399,4233409⟩,
  ⟨3979322,4233335⟩,
  ⟨3979244,4233262⟩,
  ⟨3979167,4233189⟩,
  ⟨3979089,4233116⟩,
  ⟨3979012,4233043⟩,
  ⟨3978935,4232970⟩,
  ⟨3978857,4232897⟩,
  ⟨3978780,4232824⟩,
  ⟨3978703,4232751⟩,
  ⟨3978625,4232678⟩,
  ⟨3978548,4232605⟩,
  ⟨3978471,4232532⟩,
  ⟨3978393,4232459⟩,
  ⟨3978316,4232386⟩,
  ⟨3978239,4232313⟩,
  ⟨3978162,4232240⟩,
  ⟨3978084,4232167⟩,
  ⟨3978007,4232094⟩,
  ⟨3977930,4232021⟩,
  ⟨3977853,4231948⟩,
  ⟨3977775,4231875⟩,
  ⟨3977698,4231802⟩,
  ⟨3977621,4231729⟩,
  ⟨3977544,4231656⟩,
  ⟨3977467,4231583⟩,
  ⟨3977390,4231510⟩,
  ⟨3977313,4231437⟩,
  ⟨3977235,4231365⟩,
  ⟨3977158,4231292⟩
]

theorem screenB541500Block06144_06176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary06176 screenB541500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6144 screenB541500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06176_06208 : List CellEndpoint := [
  ⟨3977081,4231219⟩,
  ⟨3977004,4231146⟩,
  ⟨3976927,4231073⟩,
  ⟨3976850,4231001⟩,
  ⟨3976773,4230928⟩,
  ⟨3976696,4230855⟩,
  ⟨3976619,4230782⟩,
  ⟨3976542,4230709⟩,
  ⟨3976465,4230637⟩,
  ⟨3976388,4230564⟩,
  ⟨3976311,4230491⟩,
  ⟨3976234,4230418⟩,
  ⟨3976157,4230346⟩,
  ⟨3976080,4230273⟩,
  ⟨3976003,4230200⟩,
  ⟨3975926,4230128⟩,
  ⟨3975849,4230055⟩,
  ⟨3975772,4229982⟩,
  ⟨3975695,4229910⟩,
  ⟨3975618,4229837⟩,
  ⟨3975542,4229764⟩,
  ⟨3975465,4229692⟩,
  ⟨3975388,4229619⟩,
  ⟨3975311,4229547⟩,
  ⟨3975234,4229474⟩,
  ⟨3975157,4229402⟩,
  ⟨3975081,4229329⟩,
  ⟨3975004,4229256⟩,
  ⟨3974927,4229184⟩,
  ⟨3974850,4229111⟩,
  ⟨3974773,4229039⟩,
  ⟨3974697,4228966⟩
]

theorem screenB541500Block06176_06208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06176 screenB541500Boundary06208 screenB541500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6176 screenB541500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06208_06240 : List CellEndpoint := [
  ⟨3974620,4228894⟩,
  ⟨3974543,4228821⟩,
  ⟨3974466,4228749⟩,
  ⟨3974390,4228676⟩,
  ⟨3974313,4228604⟩,
  ⟨3974236,4228532⟩,
  ⟨3974160,4228459⟩,
  ⟨3974083,4228387⟩,
  ⟨3974006,4228314⟩,
  ⟨3973930,4228242⟩,
  ⟨3973853,4228169⟩,
  ⟨3973776,4228097⟩,
  ⟨3973700,4228025⟩,
  ⟨3973623,4227952⟩,
  ⟨3973547,4227880⟩,
  ⟨3973470,4227808⟩,
  ⟨3973393,4227735⟩,
  ⟨3973317,4227663⟩,
  ⟨3973240,4227591⟩,
  ⟨3973164,4227518⟩,
  ⟨3973087,4227446⟩,
  ⟨3973011,4227374⟩,
  ⟨3972934,4227302⟩,
  ⟨3972858,4227229⟩,
  ⟨3972781,4227157⟩,
  ⟨3972705,4227085⟩,
  ⟨3972628,4227013⟩,
  ⟨3972552,4226940⟩,
  ⟨3972475,4226868⟩,
  ⟨3972399,4226796⟩,
  ⟨3972323,4226724⟩,
  ⟨3972246,4226652⟩
]

theorem screenB541500Block06208_06240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06208 screenB541500Boundary06240 screenB541500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6208 screenB541500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06240_06272 : List CellEndpoint := [
  ⟨3972170,4226580⟩,
  ⟨3972093,4226507⟩,
  ⟨3972017,4226435⟩,
  ⟨3971941,4226363⟩,
  ⟨3971864,4226291⟩,
  ⟨3971788,4226219⟩,
  ⟨3971712,4226147⟩,
  ⟨3971635,4226075⟩,
  ⟨3971559,4226003⟩,
  ⟨3971483,4225931⟩,
  ⟨3971406,4225859⟩,
  ⟨3971330,4225786⟩,
  ⟨3971254,4225714⟩,
  ⟨3971178,4225642⟩,
  ⟨3971101,4225570⟩,
  ⟨3971025,4225498⟩,
  ⟨3970949,4225426⟩,
  ⟨3970873,4225354⟩,
  ⟨3970796,4225282⟩,
  ⟨3970720,4225210⟩,
  ⟨3970644,4225139⟩,
  ⟨3970568,4225067⟩,
  ⟨3970492,4224995⟩,
  ⟨3970416,4224923⟩,
  ⟨3970339,4224851⟩,
  ⟨3970263,4224779⟩,
  ⟨3970187,4224707⟩,
  ⟨3970111,4224635⟩,
  ⟨3970035,4224563⟩,
  ⟨3969959,4224491⟩,
  ⟨3969883,4224420⟩,
  ⟨3969807,4224348⟩
]

theorem screenB541500Block06240_06272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06240 screenB541500Boundary06272 screenB541500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6240 screenB541500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06272_06304 : List CellEndpoint := [
  ⟨3969731,4224276⟩,
  ⟨3969655,4224204⟩,
  ⟨3969579,4224132⟩,
  ⟨3969503,4224061⟩,
  ⟨3969427,4223989⟩,
  ⟨3969351,4223917⟩,
  ⟨3969275,4223845⟩,
  ⟨3969199,4223773⟩,
  ⟨3969123,4223702⟩,
  ⟨3969047,4223630⟩,
  ⟨3968971,4223558⟩,
  ⟨3968895,4223487⟩,
  ⟨3968819,4223415⟩,
  ⟨3968743,4223343⟩,
  ⟨3968667,4223271⟩,
  ⟨3968591,4223200⟩,
  ⟨3968515,4223128⟩,
  ⟨3968439,4223056⟩,
  ⟨3968364,4222985⟩,
  ⟨3968288,4222913⟩,
  ⟨3968212,4222842⟩,
  ⟨3968136,4222770⟩,
  ⟨3968060,4222698⟩,
  ⟨3967984,4222627⟩,
  ⟨3967909,4222555⟩,
  ⟨3967833,4222484⟩,
  ⟨3967757,4222412⟩,
  ⟨3967681,4222341⟩,
  ⟨3967606,4222269⟩,
  ⟨3967530,4222197⟩,
  ⟨3967454,4222126⟩,
  ⟨3967378,4222054⟩
]

theorem screenB541500Block06272_06304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06272 screenB541500Boundary06304 screenB541500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6272 screenB541500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06304_06336 : List CellEndpoint := [
  ⟨3967303,4221983⟩,
  ⟨3967227,4221911⟩,
  ⟨3967151,4221840⟩,
  ⟨3967076,4221768⟩,
  ⟨3967000,4221697⟩,
  ⟨3966924,4221626⟩,
  ⟨3966849,4221554⟩,
  ⟨3966773,4221483⟩,
  ⟨3966697,4221411⟩,
  ⟨3966622,4221340⟩,
  ⟨3966546,4221269⟩,
  ⟨3966471,4221197⟩,
  ⟨3966395,4221126⟩,
  ⟨3966319,4221054⟩,
  ⟨3966244,4220983⟩,
  ⟨3966168,4220912⟩,
  ⟨3966093,4220840⟩,
  ⟨3966017,4220769⟩,
  ⟨3965942,4220698⟩,
  ⟨3965866,4220626⟩,
  ⟨3965791,4220555⟩,
  ⟨3965715,4220484⟩,
  ⟨3965640,4220413⟩,
  ⟨3965564,4220341⟩,
  ⟨3965489,4220270⟩,
  ⟨3965413,4220199⟩,
  ⟨3965338,4220128⟩,
  ⟨3965262,4220056⟩,
  ⟨3965187,4219985⟩,
  ⟨3965112,4219914⟩,
  ⟨3965036,4219843⟩,
  ⟨3964961,4219772⟩
]

theorem screenB541500Block06304_06336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06304 screenB541500Boundary06336 screenB541500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6304 screenB541500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06336_06368 : List CellEndpoint := [
  ⟨3964885,4219700⟩,
  ⟨3964810,4219629⟩,
  ⟨3964735,4219558⟩,
  ⟨3964659,4219487⟩,
  ⟨3964584,4219416⟩,
  ⟨3964509,4219345⟩,
  ⟨3964433,4219274⟩,
  ⟨3964358,4219202⟩,
  ⟨3964283,4219131⟩,
  ⟨3964208,4219060⟩,
  ⟨3964132,4218989⟩,
  ⟨3964057,4218918⟩,
  ⟨3963982,4218847⟩,
  ⟨3963907,4218776⟩,
  ⟨3963831,4218705⟩,
  ⟨3963756,4218634⟩,
  ⟨3963681,4218563⟩,
  ⟨3963606,4218492⟩,
  ⟨3963530,4218421⟩,
  ⟨3963455,4218350⟩,
  ⟨3963380,4218279⟩,
  ⟨3963305,4218208⟩,
  ⟨3963230,4218137⟩,
  ⟨3963155,4218066⟩,
  ⟨3963080,4217995⟩,
  ⟨3963004,4217924⟩,
  ⟨3962929,4217853⟩,
  ⟨3962854,4217783⟩,
  ⟨3962779,4217712⟩,
  ⟨3962704,4217641⟩,
  ⟨3962629,4217570⟩,
  ⟨3962554,4217499⟩
]

theorem screenB541500Block06336_06368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06336 screenB541500Boundary06368 screenB541500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6336 screenB541500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06368_06400 : List CellEndpoint := [
  ⟨3962479,4217428⟩,
  ⟨3962404,4217357⟩,
  ⟨3962329,4217287⟩,
  ⟨3962254,4217216⟩,
  ⟨3962179,4217145⟩,
  ⟨3962104,4217074⟩,
  ⟨3962029,4217003⟩,
  ⟨3961954,4216933⟩,
  ⟨3961879,4216862⟩,
  ⟨3961804,4216791⟩,
  ⟨3961729,4216720⟩,
  ⟨3961654,4216650⟩,
  ⟨3961579,4216579⟩,
  ⟨3961504,4216508⟩,
  ⟨3961429,4216437⟩,
  ⟨3961355,4216367⟩,
  ⟨3961280,4216296⟩,
  ⟨3961205,4216225⟩,
  ⟨3961130,4216155⟩,
  ⟨3961055,4216084⟩,
  ⟨3960980,4216013⟩,
  ⟨3960906,4215943⟩,
  ⟨3960831,4215872⟩,
  ⟨3960756,4215801⟩,
  ⟨3960681,4215731⟩,
  ⟨3960606,4215660⟩,
  ⟨3960532,4215590⟩,
  ⟨3960457,4215519⟩,
  ⟨3960382,4215449⟩,
  ⟨3960307,4215378⟩,
  ⟨3960233,4215307⟩,
  ⟨3960158,4215237⟩
]

theorem screenB541500Block06368_06400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06368 screenB541500Boundary06400 screenB541500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6368 screenB541500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06400_06432 : List CellEndpoint := [
  ⟨3960083,4215166⟩,
  ⟨3960008,4215096⟩,
  ⟨3959934,4215025⟩,
  ⟨3959859,4214955⟩,
  ⟨3959784,4214884⟩,
  ⟨3959710,4214814⟩,
  ⟨3959635,4214743⟩,
  ⟨3959561,4214673⟩,
  ⟨3959486,4214602⟩,
  ⟨3959411,4214532⟩,
  ⟨3959337,4214462⟩,
  ⟨3959262,4214391⟩,
  ⟨3959187,4214321⟩,
  ⟨3959113,4214250⟩,
  ⟨3959038,4214180⟩,
  ⟨3958964,4214110⟩,
  ⟨3958889,4214039⟩,
  ⟨3958815,4213969⟩,
  ⟨3958740,4213899⟩,
  ⟨3958666,4213828⟩,
  ⟨3958591,4213758⟩,
  ⟨3958517,4213688⟩,
  ⟨3958442,4213617⟩,
  ⟨3958368,4213547⟩,
  ⟨3958293,4213477⟩,
  ⟨3958219,4213406⟩,
  ⟨3958144,4213336⟩,
  ⟨3958070,4213266⟩,
  ⟨3957995,4213196⟩,
  ⟨3957921,4213125⟩,
  ⟨3957847,4213055⟩,
  ⟨3957772,4212985⟩
]

theorem screenB541500Block06400_06432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06400 screenB541500Boundary06432 screenB541500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6400 screenB541500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06432_06464 : List CellEndpoint := [
  ⟨3957698,4212915⟩,
  ⟨3957624,4212844⟩,
  ⟨3957549,4212774⟩,
  ⟨3957475,4212704⟩,
  ⟨3957400,4212634⟩,
  ⟨3957326,4212564⟩,
  ⟨3957252,4212494⟩,
  ⟨3957177,4212423⟩,
  ⟨3957103,4212353⟩,
  ⟨3957029,4212283⟩,
  ⟨3956955,4212213⟩,
  ⟨3956880,4212143⟩,
  ⟨3956806,4212073⟩,
  ⟨3956732,4212003⟩,
  ⟨3956658,4211933⟩,
  ⟨3956583,4211863⟩,
  ⟨3956509,4211793⟩,
  ⟨3956435,4211723⟩,
  ⟨3956361,4211653⟩,
  ⟨3956287,4211583⟩,
  ⟨3956212,4211512⟩,
  ⟨3956138,4211442⟩,
  ⟨3956064,4211372⟩,
  ⟨3955990,4211303⟩,
  ⟨3955916,4211233⟩,
  ⟨3955842,4211163⟩,
  ⟨3955767,4211093⟩,
  ⟨3955693,4211023⟩,
  ⟨3955619,4210953⟩,
  ⟨3955545,4210883⟩,
  ⟨3955471,4210813⟩,
  ⟨3955397,4210743⟩
]

theorem screenB541500Block06432_06464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06432 screenB541500Boundary06464 screenB541500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6432 screenB541500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06464_06496 : List CellEndpoint := [
  ⟨3955323,4210673⟩,
  ⟨3955249,4210603⟩,
  ⟨3955175,4210533⟩,
  ⟨3955101,4210463⟩,
  ⟨3955027,4210394⟩,
  ⟨3954953,4210324⟩,
  ⟨3954879,4210254⟩,
  ⟨3954805,4210184⟩,
  ⟨3954731,4210114⟩,
  ⟨3954657,4210044⟩,
  ⟨3954583,4209975⟩,
  ⟨3954509,4209905⟩,
  ⟨3954435,4209835⟩,
  ⟨3954361,4209765⟩,
  ⟨3954287,4209696⟩,
  ⟨3954213,4209626⟩,
  ⟨3954139,4209556⟩,
  ⟨3954066,4209486⟩,
  ⟨3953992,4209417⟩,
  ⟨3953918,4209347⟩,
  ⟨3953844,4209277⟩,
  ⟨3953770,4209207⟩,
  ⟨3953696,4209138⟩,
  ⟨3953622,4209068⟩,
  ⟨3953549,4208998⟩,
  ⟨3953475,4208929⟩,
  ⟨3953401,4208859⟩,
  ⟨3953327,4208790⟩,
  ⟨3953253,4208720⟩,
  ⟨3953180,4208650⟩,
  ⟨3953106,4208581⟩,
  ⟨3953032,4208511⟩
]

theorem screenB541500Block06464_06496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06464 screenB541500Boundary06496 screenB541500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6464 screenB541500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06496_06528 : List CellEndpoint := [
  ⟨3952959,4208441⟩,
  ⟨3952885,4208372⟩,
  ⟨3952811,4208302⟩,
  ⟨3952737,4208233⟩,
  ⟨3952664,4208163⟩,
  ⟨3952590,4208094⟩,
  ⟨3952516,4208024⟩,
  ⟨3952443,4207955⟩,
  ⟨3952369,4207885⟩,
  ⟨3952295,4207816⟩,
  ⟨3952222,4207746⟩,
  ⟨3952148,4207677⟩,
  ⟨3952074,4207607⟩,
  ⟨3952001,4207538⟩,
  ⟨3951927,4207468⟩,
  ⟨3951854,4207399⟩,
  ⟨3951780,4207329⟩,
  ⟨3951707,4207260⟩,
  ⟨3951633,4207191⟩,
  ⟨3951559,4207121⟩,
  ⟨3951486,4207052⟩,
  ⟨3951412,4206982⟩,
  ⟨3951339,4206913⟩,
  ⟨3951265,4206844⟩,
  ⟨3951192,4206774⟩,
  ⟨3951118,4206705⟩,
  ⟨3951045,4206636⟩,
  ⟨3950971,4206566⟩,
  ⟨3950898,4206497⟩,
  ⟨3950825,4206428⟩,
  ⟨3950751,4206358⟩,
  ⟨3950678,4206289⟩
]

theorem screenB541500Block06496_06528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06496 screenB541500Boundary06528 screenB541500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6496 screenB541500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06528_06560 : List CellEndpoint := [
  ⟨3950604,4206220⟩,
  ⟨3950531,4206150⟩,
  ⟨3950457,4206081⟩,
  ⟨3950384,4206012⟩,
  ⟨3950311,4205943⟩,
  ⟨3950237,4205874⟩,
  ⟨3950164,4205804⟩,
  ⟨3950091,4205735⟩,
  ⟨3950017,4205666⟩,
  ⟨3949944,4205597⟩,
  ⟨3949871,4205527⟩,
  ⟨3949797,4205458⟩,
  ⟨3949724,4205389⟩,
  ⟨3949651,4205320⟩,
  ⟨3949577,4205251⟩,
  ⟨3949504,4205182⟩,
  ⟨3949431,4205113⟩,
  ⟨3949358,4205043⟩,
  ⟨3949284,4204974⟩,
  ⟨3949211,4204905⟩,
  ⟨3949138,4204836⟩,
  ⟨3949065,4204767⟩,
  ⟨3948992,4204698⟩,
  ⟨3948918,4204629⟩,
  ⟨3948845,4204560⟩,
  ⟨3948772,4204491⟩,
  ⟨3948699,4204422⟩,
  ⟨3948626,4204353⟩,
  ⟨3948552,4204284⟩,
  ⟨3948479,4204215⟩,
  ⟨3948406,4204146⟩,
  ⟨3948333,4204077⟩
]

theorem screenB541500Block06528_06560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06528 screenB541500Boundary06560 screenB541500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6528 screenB541500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06560_06592 : List CellEndpoint := [
  ⟨3948260,4204008⟩,
  ⟨3948187,4203939⟩,
  ⟨3948114,4203870⟩,
  ⟨3948041,4203801⟩,
  ⟨3947968,4203732⟩,
  ⟨3947895,4203663⟩,
  ⟨3947822,4203594⟩,
  ⟨3947749,4203525⟩,
  ⟨3947676,4203456⟩,
  ⟨3947603,4203388⟩,
  ⟨3947530,4203319⟩,
  ⟨3947457,4203250⟩,
  ⟨3947384,4203181⟩,
  ⟨3947311,4203112⟩,
  ⟨3947238,4203043⟩,
  ⟨3947165,4202974⟩,
  ⟨3947092,4202906⟩,
  ⟨3947019,4202837⟩,
  ⟨3946946,4202768⟩,
  ⟨3946873,4202699⟩,
  ⟨3946800,4202630⟩,
  ⟨3946727,4202562⟩,
  ⟨3946654,4202493⟩,
  ⟨3946581,4202424⟩,
  ⟨3946508,4202355⟩,
  ⟨3946436,4202287⟩,
  ⟨3946363,4202218⟩,
  ⟨3946290,4202149⟩,
  ⟨3946217,4202080⟩,
  ⟨3946144,4202012⟩,
  ⟨3946071,4201943⟩,
  ⟨3945999,4201874⟩
]

theorem screenB541500Block06560_06592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06560 screenB541500Boundary06592 screenB541500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6560 screenB541500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06592_06624 : List CellEndpoint := [
  ⟨3945926,4201806⟩,
  ⟨3945853,4201737⟩,
  ⟨3945780,4201668⟩,
  ⟨3945708,4201600⟩,
  ⟨3945635,4201531⟩,
  ⟨3945562,4201462⟩,
  ⟨3945489,4201394⟩,
  ⟨3945417,4201325⟩,
  ⟨3945344,4201257⟩,
  ⟨3945271,4201188⟩,
  ⟨3945199,4201119⟩,
  ⟨3945126,4201051⟩,
  ⟨3945053,4200982⟩,
  ⟨3944981,4200914⟩,
  ⟨3944908,4200845⟩,
  ⟨3944835,4200777⟩,
  ⟨3944763,4200708⟩,
  ⟨3944690,4200640⟩,
  ⟨3944617,4200571⟩,
  ⟨3944545,4200503⟩,
  ⟨3944472,4200434⟩,
  ⟨3944400,4200366⟩,
  ⟨3944327,4200297⟩,
  ⟨3944254,4200229⟩,
  ⟨3944182,4200160⟩,
  ⟨3944109,4200092⟩,
  ⟨3944037,4200023⟩,
  ⟨3943964,4199955⟩,
  ⟨3943892,4199887⟩,
  ⟨3943819,4199818⟩,
  ⟨3943747,4199750⟩,
  ⟨3943674,4199681⟩
]

theorem screenB541500Block06592_06624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06592 screenB541500Boundary06624 screenB541500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6592 screenB541500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06624_06656 : List CellEndpoint := [
  ⟨3943602,4199613⟩,
  ⟨3943529,4199545⟩,
  ⟨3943457,4199476⟩,
  ⟨3943384,4199408⟩,
  ⟨3943312,4199340⟩,
  ⟨3943240,4199271⟩,
  ⟨3943167,4199203⟩,
  ⟨3943095,4199135⟩,
  ⟨3943022,4199066⟩,
  ⟨3942950,4198998⟩,
  ⟨3942878,4198930⟩,
  ⟨3942805,4198862⟩,
  ⟨3942733,4198793⟩,
  ⟨3942660,4198725⟩,
  ⟨3942588,4198657⟩,
  ⟨3942516,4198589⟩,
  ⟨3942443,4198520⟩,
  ⟨3942371,4198452⟩,
  ⟨3942299,4198384⟩,
  ⟨3942226,4198316⟩,
  ⟨3942154,4198248⟩,
  ⟨3942082,4198179⟩,
  ⟨3942010,4198111⟩,
  ⟨3941937,4198043⟩,
  ⟨3941865,4197975⟩,
  ⟨3941793,4197907⟩,
  ⟨3941721,4197839⟩,
  ⟨3941648,4197771⟩,
  ⟨3941576,4197702⟩,
  ⟨3941504,4197634⟩,
  ⟨3941432,4197566⟩,
  ⟨3941360,4197498⟩
]

theorem screenB541500Block06624_06656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06624 screenB541500Boundary06656 screenB541500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6624 screenB541500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06656_06688 : List CellEndpoint := [
  ⟨3941287,4197430⟩,
  ⟨3941215,4197362⟩,
  ⟨3941143,4197294⟩,
  ⟨3941071,4197226⟩,
  ⟨3940999,4197158⟩,
  ⟨3940927,4197090⟩,
  ⟨3940855,4197022⟩,
  ⟨3940782,4196954⟩,
  ⟨3940710,4196886⟩,
  ⟨3940638,4196818⟩,
  ⟨3940566,4196750⟩,
  ⟨3940494,4196682⟩,
  ⟨3940422,4196614⟩,
  ⟨3940350,4196546⟩,
  ⟨3940278,4196478⟩,
  ⟨3940206,4196410⟩,
  ⟨3940134,4196342⟩,
  ⟨3940062,4196274⟩,
  ⟨3939990,4196206⟩,
  ⟨3939918,4196138⟩,
  ⟨3939846,4196070⟩,
  ⟨3939774,4196003⟩,
  ⟨3939702,4195935⟩,
  ⟨3939630,4195867⟩,
  ⟨3939558,4195799⟩,
  ⟨3939486,4195731⟩,
  ⟨3939414,4195663⟩,
  ⟨3939342,4195595⟩,
  ⟨3939270,4195528⟩,
  ⟨3939198,4195460⟩,
  ⟨3939127,4195392⟩,
  ⟨3939055,4195324⟩
]

theorem screenB541500Block06656_06688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06656 screenB541500Boundary06688 screenB541500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6656 screenB541500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06688_06720 : List CellEndpoint := [
  ⟨3938983,4195256⟩,
  ⟨3938911,4195189⟩,
  ⟨3938839,4195121⟩,
  ⟨3938767,4195053⟩,
  ⟨3938695,4194985⟩,
  ⟨3938624,4194918⟩,
  ⟨3938552,4194850⟩,
  ⟨3938480,4194782⟩,
  ⟨3938408,4194715⟩,
  ⟨3938336,4194647⟩,
  ⟨3938265,4194579⟩,
  ⟨3938193,4194511⟩,
  ⟨3938121,4194444⟩,
  ⟨3938049,4194376⟩,
  ⟨3937978,4194308⟩,
  ⟨3937906,4194241⟩,
  ⟨3937834,4194173⟩,
  ⟨3937762,4194106⟩,
  ⟨3937691,4194038⟩,
  ⟨3937619,4193970⟩,
  ⟨3937547,4193903⟩,
  ⟨3937476,4193835⟩,
  ⟨3937404,4193768⟩,
  ⟨3937332,4193700⟩,
  ⟨3937261,4193632⟩,
  ⟨3937189,4193565⟩,
  ⟨3937117,4193497⟩,
  ⟨3937046,4193430⟩,
  ⟨3936974,4193362⟩,
  ⟨3936903,4193295⟩,
  ⟨3936831,4193227⟩,
  ⟨3936759,4193160⟩
]

theorem screenB541500Block06688_06720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06688 screenB541500Boundary06720 screenB541500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6688 screenB541500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06720_06752 : List CellEndpoint := [
  ⟨3936688,4193092⟩,
  ⟨3936616,4193025⟩,
  ⟨3936545,4192957⟩,
  ⟨3936473,4192890⟩,
  ⟨3936402,4192822⟩,
  ⟨3936330,4192755⟩,
  ⟨3936259,4192687⟩,
  ⟨3936187,4192620⟩,
  ⟨3936116,4192553⟩,
  ⟨3936044,4192485⟩,
  ⟨3935973,4192418⟩,
  ⟨3935901,4192350⟩,
  ⟨3935830,4192283⟩,
  ⟨3935758,4192216⟩,
  ⟨3935687,4192148⟩,
  ⟨3935615,4192081⟩,
  ⟨3935544,4192014⟩,
  ⟨3935473,4191946⟩,
  ⟨3935401,4191879⟩,
  ⟨3935330,4191812⟩,
  ⟨3935258,4191744⟩,
  ⟨3935187,4191677⟩,
  ⟨3935116,4191610⟩,
  ⟨3935044,4191542⟩,
  ⟨3934973,4191475⟩,
  ⟨3934902,4191408⟩,
  ⟨3934830,4191341⟩,
  ⟨3934759,4191273⟩,
  ⟨3934688,4191206⟩,
  ⟨3934616,4191139⟩,
  ⟨3934545,4191072⟩,
  ⟨3934474,4191004⟩
]

theorem screenB541500Block06720_06752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06720 screenB541500Boundary06752 screenB541500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6720 screenB541500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06752_06784 : List CellEndpoint := [
  ⟨3934403,4190937⟩,
  ⟨3934331,4190870⟩,
  ⟨3934260,4190803⟩,
  ⟨3934189,4190736⟩,
  ⟨3934118,4190669⟩,
  ⟨3934046,4190601⟩,
  ⟨3933975,4190534⟩,
  ⟨3933904,4190467⟩,
  ⟨3933833,4190400⟩,
  ⟨3933761,4190333⟩,
  ⟨3933690,4190266⟩,
  ⟨3933619,4190199⟩,
  ⟨3933548,4190131⟩,
  ⟨3933477,4190064⟩,
  ⟨3933406,4189997⟩,
  ⟨3933335,4189930⟩,
  ⟨3933263,4189863⟩,
  ⟨3933192,4189796⟩,
  ⟨3933121,4189729⟩,
  ⟨3933050,4189662⟩,
  ⟨3932979,4189595⟩,
  ⟨3932908,4189528⟩,
  ⟨3932837,4189461⟩,
  ⟨3932766,4189394⟩,
  ⟨3932695,4189327⟩,
  ⟨3932624,4189260⟩,
  ⟨3932553,4189193⟩,
  ⟨3932482,4189126⟩,
  ⟨3932411,4189059⟩,
  ⟨3932340,4188992⟩,
  ⟨3932269,4188925⟩,
  ⟨3932198,4188858⟩
]

theorem screenB541500Block06752_06784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06752 screenB541500Boundary06784 screenB541500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6752 screenB541500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06784_06816 : List CellEndpoint := [
  ⟨3932127,4188791⟩,
  ⟨3932056,4188725⟩,
  ⟨3931985,4188658⟩,
  ⟨3931914,4188591⟩,
  ⟨3931843,4188524⟩,
  ⟨3931772,4188457⟩,
  ⟨3931701,4188390⟩,
  ⟨3931630,4188323⟩,
  ⟨3931559,4188256⟩,
  ⟨3931488,4188190⟩,
  ⟨3931417,4188123⟩,
  ⟨3931346,4188056⟩,
  ⟨3931276,4187989⟩,
  ⟨3931205,4187922⟩,
  ⟨3931134,4187856⟩,
  ⟨3931063,4187789⟩,
  ⟨3930992,4187722⟩,
  ⟨3930921,4187655⟩,
  ⟨3930850,4187588⟩,
  ⟨3930780,4187522⟩,
  ⟨3930709,4187455⟩,
  ⟨3930638,4187388⟩,
  ⟨3930567,4187322⟩,
  ⟨3930497,4187255⟩,
  ⟨3930426,4187188⟩,
  ⟨3930355,4187121⟩,
  ⟨3930284,4187055⟩,
  ⟨3930214,4186988⟩,
  ⟨3930143,4186921⟩,
  ⟨3930072,4186855⟩,
  ⟨3930001,4186788⟩,
  ⟨3929931,4186721⟩
]

theorem screenB541500Block06784_06816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06784 screenB541500Boundary06816 screenB541500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6784 screenB541500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06816_06848 : List CellEndpoint := [
  ⟨3929860,4186655⟩,
  ⟨3929789,4186588⟩,
  ⟨3929719,4186522⟩,
  ⟨3929648,4186455⟩,
  ⟨3929577,4186388⟩,
  ⟨3929507,4186322⟩,
  ⟨3929436,4186255⟩,
  ⟨3929366,4186189⟩,
  ⟨3929295,4186122⟩,
  ⟨3929224,4186055⟩,
  ⟨3929154,4185989⟩,
  ⟨3929083,4185922⟩,
  ⟨3929013,4185856⟩,
  ⟨3928942,4185789⟩,
  ⟨3928871,4185723⟩,
  ⟨3928801,4185656⟩,
  ⟨3928730,4185590⟩,
  ⟨3928660,4185523⟩,
  ⟨3928589,4185457⟩,
  ⟨3928519,4185390⟩,
  ⟨3928448,4185324⟩,
  ⟨3928378,4185257⟩,
  ⟨3928307,4185191⟩,
  ⟨3928237,4185125⟩,
  ⟨3928166,4185058⟩,
  ⟨3928096,4184992⟩,
  ⟨3928025,4184925⟩,
  ⟨3927955,4184859⟩,
  ⟨3927885,4184793⟩,
  ⟨3927814,4184726⟩,
  ⟨3927744,4184660⟩,
  ⟨3927673,4184593⟩
]

theorem screenB541500Block06816_06848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06816 screenB541500Boundary06848 screenB541500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6816 screenB541500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06848_06880 : List CellEndpoint := [
  ⟨3927603,4184527⟩,
  ⟨3927533,4184461⟩,
  ⟨3927462,4184394⟩,
  ⟨3927392,4184328⟩,
  ⟨3927321,4184262⟩,
  ⟨3927251,4184195⟩,
  ⟨3927181,4184129⟩,
  ⟨3927110,4184063⟩,
  ⟨3927040,4183997⟩,
  ⟨3926970,4183930⟩,
  ⟨3926899,4183864⟩,
  ⟨3926829,4183798⟩,
  ⟨3926759,4183732⟩,
  ⟨3926689,4183665⟩,
  ⟨3926618,4183599⟩,
  ⟨3926548,4183533⟩,
  ⟨3926478,4183467⟩,
  ⟨3926408,4183400⟩,
  ⟨3926337,4183334⟩,
  ⟨3926267,4183268⟩,
  ⟨3926197,4183202⟩,
  ⟨3926127,4183136⟩,
  ⟨3926056,4183070⟩,
  ⟨3925986,4183003⟩,
  ⟨3925916,4182937⟩,
  ⟨3925846,4182871⟩,
  ⟨3925776,4182805⟩,
  ⟨3925706,4182739⟩,
  ⟨3925635,4182673⟩,
  ⟨3925565,4182607⟩,
  ⟨3925495,4182541⟩,
  ⟨3925425,4182474⟩
]

theorem screenB541500Block06848_06880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06848 screenB541500Boundary06880 screenB541500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6848 screenB541500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06880_06912 : List CellEndpoint := [
  ⟨3925355,4182408⟩,
  ⟨3925285,4182342⟩,
  ⟨3925215,4182276⟩,
  ⟨3925145,4182210⟩,
  ⟨3925074,4182144⟩,
  ⟨3925004,4182078⟩,
  ⟨3924934,4182012⟩,
  ⟨3924864,4181946⟩,
  ⟨3924794,4181880⟩,
  ⟨3924724,4181814⟩,
  ⟨3924654,4181748⟩,
  ⟨3924584,4181682⟩,
  ⟨3924514,4181616⟩,
  ⟨3924444,4181550⟩,
  ⟨3924374,4181484⟩,
  ⟨3924304,4181418⟩,
  ⟨3924234,4181352⟩,
  ⟨3924164,4181286⟩,
  ⟨3924094,4181221⟩,
  ⟨3924024,4181155⟩,
  ⟨3923954,4181089⟩,
  ⟨3923885,4181023⟩,
  ⟨3923815,4180957⟩,
  ⟨3923745,4180891⟩,
  ⟨3923675,4180825⟩,
  ⟨3923605,4180759⟩,
  ⟨3923535,4180693⟩,
  ⟨3923465,4180628⟩,
  ⟨3923395,4180562⟩,
  ⟨3923325,4180496⟩,
  ⟨3923256,4180430⟩,
  ⟨3923186,4180364⟩
]

theorem screenB541500Block06880_06912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06880 screenB541500Boundary06912 screenB541500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6880 screenB541500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06912_06944 : List CellEndpoint := [
  ⟨3923116,4180299⟩,
  ⟨3923046,4180233⟩,
  ⟨3922976,4180167⟩,
  ⟨3922907,4180101⟩,
  ⟨3922837,4180035⟩,
  ⟨3922767,4179970⟩,
  ⟨3922697,4179904⟩,
  ⟨3922627,4179838⟩,
  ⟨3922558,4179772⟩,
  ⟨3922488,4179707⟩,
  ⟨3922418,4179641⟩,
  ⟨3922348,4179575⟩,
  ⟨3922279,4179510⟩,
  ⟨3922209,4179444⟩,
  ⟨3922139,4179378⟩,
  ⟨3922070,4179313⟩,
  ⟨3922000,4179247⟩,
  ⟨3921930,4179181⟩,
  ⟨3921861,4179116⟩,
  ⟨3921791,4179050⟩,
  ⟨3921721,4178984⟩,
  ⟨3921652,4178919⟩,
  ⟨3921582,4178853⟩,
  ⟨3921512,4178788⟩,
  ⟨3921443,4178722⟩,
  ⟨3921373,4178656⟩,
  ⟨3921304,4178591⟩,
  ⟨3921234,4178525⟩,
  ⟨3921164,4178460⟩,
  ⟨3921095,4178394⟩,
  ⟨3921025,4178329⟩,
  ⟨3920956,4178263⟩
]

theorem screenB541500Block06912_06944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06912 screenB541500Boundary06944 screenB541500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6912 screenB541500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06944_06976 : List CellEndpoint := [
  ⟨3920886,4178197⟩,
  ⟨3920817,4178132⟩,
  ⟨3920747,4178066⟩,
  ⟨3920678,4178001⟩,
  ⟨3920608,4177935⟩,
  ⟨3920539,4177870⟩,
  ⟨3920469,4177805⟩,
  ⟨3920400,4177739⟩,
  ⟨3920330,4177674⟩,
  ⟨3920261,4177608⟩,
  ⟨3920191,4177543⟩,
  ⟨3920122,4177477⟩,
  ⟨3920052,4177412⟩,
  ⟨3919983,4177346⟩,
  ⟨3919913,4177281⟩,
  ⟨3919844,4177216⟩,
  ⟨3919775,4177150⟩,
  ⟨3919705,4177085⟩,
  ⟨3919636,4177019⟩,
  ⟨3919566,4176954⟩,
  ⟨3919497,4176889⟩,
  ⟨3919428,4176823⟩,
  ⟨3919358,4176758⟩,
  ⟨3919289,4176693⟩,
  ⟨3919220,4176627⟩,
  ⟨3919150,4176562⟩,
  ⟨3919081,4176497⟩,
  ⟨3919012,4176431⟩,
  ⟨3918942,4176366⟩,
  ⟨3918873,4176301⟩,
  ⟨3918804,4176236⟩,
  ⟨3918735,4176170⟩
]

theorem screenB541500Block06944_06976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06944 screenB541500Boundary06976 screenB541500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6944 screenB541500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06976_07008 : List CellEndpoint := [
  ⟨3918665,4176105⟩,
  ⟨3918596,4176040⟩,
  ⟨3918527,4175975⟩,
  ⟨3918458,4175909⟩,
  ⟨3918388,4175844⟩,
  ⟨3918319,4175779⟩,
  ⟨3918250,4175714⟩,
  ⟨3918181,4175649⟩,
  ⟨3918111,4175583⟩,
  ⟨3918042,4175518⟩,
  ⟨3917973,4175453⟩,
  ⟨3917904,4175388⟩,
  ⟨3917835,4175323⟩,
  ⟨3917766,4175258⟩,
  ⟨3917696,4175192⟩,
  ⟨3917627,4175127⟩,
  ⟨3917558,4175062⟩,
  ⟨3917489,4174997⟩,
  ⟨3917420,4174932⟩,
  ⟨3917351,4174867⟩,
  ⟨3917282,4174802⟩,
  ⟨3917213,4174737⟩,
  ⟨3917144,4174672⟩,
  ⟨3917074,4174607⟩,
  ⟨3917005,4174542⟩,
  ⟨3916936,4174476⟩,
  ⟨3916867,4174411⟩,
  ⟨3916798,4174346⟩,
  ⟨3916729,4174281⟩,
  ⟨3916660,4174216⟩,
  ⟨3916591,4174151⟩,
  ⟨3916522,4174086⟩
]

theorem screenB541500Block06976_07008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06976 screenB541500Boundary07008 screenB541500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6976 screenB541500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07008_07040 : List CellEndpoint := [
  ⟨3916453,4174021⟩,
  ⟨3916384,4173956⟩,
  ⟨3916315,4173891⟩,
  ⟨3916246,4173826⟩,
  ⟨3916177,4173762⟩,
  ⟨3916108,4173697⟩,
  ⟨3916039,4173632⟩,
  ⟨3915971,4173567⟩,
  ⟨3915902,4173502⟩,
  ⟨3915833,4173437⟩,
  ⟨3915764,4173372⟩,
  ⟨3915695,4173307⟩,
  ⟨3915626,4173242⟩,
  ⟨3915557,4173177⟩,
  ⟨3915488,4173112⟩,
  ⟨3915419,4173048⟩,
  ⟨3915351,4172983⟩,
  ⟨3915282,4172918⟩,
  ⟨3915213,4172853⟩,
  ⟨3915144,4172788⟩,
  ⟨3915075,4172723⟩,
  ⟨3915006,4172659⟩,
  ⟨3914938,4172594⟩,
  ⟨3914869,4172529⟩,
  ⟨3914800,4172464⟩,
  ⟨3914731,4172399⟩,
  ⟨3914662,4172335⟩,
  ⟨3914594,4172270⟩,
  ⟨3914525,4172205⟩,
  ⟨3914456,4172140⟩,
  ⟨3914387,4172076⟩,
  ⟨3914319,4172011⟩
]

theorem screenB541500Block07008_07040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07008 screenB541500Boundary07040 screenB541500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7008 screenB541500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07040_07072 : List CellEndpoint := [
  ⟨3914250,4171946⟩,
  ⟨3914181,4171882⟩,
  ⟨3914113,4171817⟩,
  ⟨3914044,4171752⟩,
  ⟨3913975,4171687⟩,
  ⟨3913907,4171623⟩,
  ⟨3913838,4171558⟩,
  ⟨3913769,4171493⟩,
  ⟨3913701,4171429⟩,
  ⟨3913632,4171364⟩,
  ⟨3913563,4171299⟩,
  ⟨3913495,4171235⟩,
  ⟨3913426,4171170⟩,
  ⟨3913358,4171106⟩,
  ⟨3913289,4171041⟩,
  ⟨3913220,4170976⟩,
  ⟨3913152,4170912⟩,
  ⟨3913083,4170847⟩,
  ⟨3913015,4170783⟩,
  ⟨3912946,4170718⟩,
  ⟨3912877,4170654⟩,
  ⟨3912809,4170589⟩,
  ⟨3912740,4170524⟩,
  ⟨3912672,4170460⟩,
  ⟨3912603,4170395⟩,
  ⟨3912535,4170331⟩,
  ⟨3912466,4170266⟩,
  ⟨3912398,4170202⟩,
  ⟨3912329,4170137⟩,
  ⟨3912261,4170073⟩,
  ⟨3912192,4170008⟩,
  ⟨3912124,4169944⟩
]

theorem screenB541500Block07040_07072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07040 screenB541500Boundary07072 screenB541500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7040 screenB541500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07072_07104 : List CellEndpoint := [
  ⟨3912056,4169880⟩,
  ⟨3911987,4169815⟩,
  ⟨3911919,4169751⟩,
  ⟨3911850,4169686⟩,
  ⟨3911782,4169622⟩,
  ⟨3911713,4169557⟩,
  ⟨3911645,4169493⟩,
  ⟨3911577,4169429⟩,
  ⟨3911508,4169364⟩,
  ⟨3911440,4169300⟩,
  ⟨3911372,4169235⟩,
  ⟨3911303,4169171⟩,
  ⟨3911235,4169107⟩,
  ⟨3911167,4169042⟩,
  ⟨3911098,4168978⟩,
  ⟨3911030,4168914⟩,
  ⟨3910962,4168849⟩,
  ⟨3910893,4168785⟩,
  ⟨3910825,4168721⟩,
  ⟨3910757,4168656⟩,
  ⟨3910688,4168592⟩,
  ⟨3910620,4168528⟩,
  ⟨3910552,4168464⟩,
  ⟨3910484,4168399⟩,
  ⟨3910415,4168335⟩,
  ⟨3910347,4168271⟩,
  ⟨3910279,4168207⟩,
  ⟨3910211,4168142⟩,
  ⟨3910142,4168078⟩,
  ⟨3910074,4168014⟩,
  ⟨3910006,4167950⟩,
  ⟨3909938,4167885⟩
]

theorem screenB541500Block07072_07104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07072 screenB541500Boundary07104 screenB541500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7072 screenB541500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07104_07136 : List CellEndpoint := [
  ⟨3909870,4167821⟩,
  ⟨3909802,4167757⟩,
  ⟨3909733,4167693⟩,
  ⟨3909665,4167629⟩,
  ⟨3909597,4167565⟩,
  ⟨3909529,4167500⟩,
  ⟨3909461,4167436⟩,
  ⟨3909393,4167372⟩,
  ⟨3909325,4167308⟩,
  ⟨3909256,4167244⟩,
  ⟨3909188,4167180⟩,
  ⟨3909120,4167116⟩,
  ⟨3909052,4167052⟩,
  ⟨3908984,4166987⟩,
  ⟨3908916,4166923⟩,
  ⟨3908848,4166859⟩,
  ⟨3908780,4166795⟩,
  ⟨3908712,4166731⟩,
  ⟨3908644,4166667⟩,
  ⟨3908576,4166603⟩,
  ⟨3908508,4166539⟩,
  ⟨3908440,4166475⟩,
  ⟨3908372,4166411⟩,
  ⟨3908304,4166347⟩,
  ⟨3908236,4166283⟩,
  ⟨3908168,4166219⟩,
  ⟨3908100,4166155⟩,
  ⟨3908032,4166091⟩,
  ⟨3907964,4166027⟩,
  ⟨3907896,4165963⟩,
  ⟨3907828,4165899⟩,
  ⟨3907760,4165835⟩
]

theorem screenB541500Block07104_07136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07104 screenB541500Boundary07136 screenB541500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7104 screenB541500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows07136_07168 : List CellEndpoint := [
  ⟨3907692,4165771⟩,
  ⟨3907624,4165707⟩,
  ⟨3907557,4165643⟩,
  ⟨3907489,4165580⟩,
  ⟨3907421,4165516⟩,
  ⟨3907353,4165452⟩,
  ⟨3907285,4165388⟩,
  ⟨3907217,4165324⟩,
  ⟨3907149,4165260⟩,
  ⟨3907082,4165196⟩,
  ⟨3907014,4165132⟩,
  ⟨3906946,4165069⟩,
  ⟨3906878,4165005⟩,
  ⟨3906810,4164941⟩,
  ⟨3906742,4164877⟩,
  ⟨3906675,4164813⟩,
  ⟨3906607,4164749⟩,
  ⟨3906539,4164686⟩,
  ⟨3906471,4164622⟩,
  ⟨3906404,4164558⟩,
  ⟨3906336,4164494⟩,
  ⟨3906268,4164430⟩,
  ⟨3906200,4164367⟩,
  ⟨3906133,4164303⟩,
  ⟨3906065,4164239⟩,
  ⟨3905997,4164176⟩,
  ⟨3905930,4164112⟩,
  ⟨3905862,4164048⟩,
  ⟨3905794,4163984⟩,
  ⟨3905727,4163921⟩,
  ⟨3905659,4163857⟩,
  ⟨3905591,4163793⟩
]

theorem screenB541500Block07136_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07136 screenB541500Boundary07168 screenB541500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 7136 screenB541500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06144_06208 : List CellEndpoint := screenB541500Rows06144_06176++screenB541500Rows06176_06208
theorem screenB541500Block06144_06208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary06208 screenB541500Rows06144_06208 :=
  screenB541500Block06144_06176.append screenB541500Block06176_06208

def screenB541500Rows06208_06272 : List CellEndpoint := screenB541500Rows06208_06240++screenB541500Rows06240_06272
theorem screenB541500Block06208_06272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06208 screenB541500Boundary06272 screenB541500Rows06208_06272 :=
  screenB541500Block06208_06240.append screenB541500Block06240_06272

def screenB541500Rows06144_06272 : List CellEndpoint := screenB541500Rows06144_06208++screenB541500Rows06208_06272
theorem screenB541500Block06144_06272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary06272 screenB541500Rows06144_06272 :=
  screenB541500Block06144_06208.append screenB541500Block06208_06272

def screenB541500Rows06272_06336 : List CellEndpoint := screenB541500Rows06272_06304++screenB541500Rows06304_06336
theorem screenB541500Block06272_06336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06272 screenB541500Boundary06336 screenB541500Rows06272_06336 :=
  screenB541500Block06272_06304.append screenB541500Block06304_06336

def screenB541500Rows06336_06400 : List CellEndpoint := screenB541500Rows06336_06368++screenB541500Rows06368_06400
theorem screenB541500Block06336_06400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06336 screenB541500Boundary06400 screenB541500Rows06336_06400 :=
  screenB541500Block06336_06368.append screenB541500Block06368_06400

def screenB541500Rows06272_06400 : List CellEndpoint := screenB541500Rows06272_06336++screenB541500Rows06336_06400
theorem screenB541500Block06272_06400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06272 screenB541500Boundary06400 screenB541500Rows06272_06400 :=
  screenB541500Block06272_06336.append screenB541500Block06336_06400

def screenB541500Rows06144_06400 : List CellEndpoint := screenB541500Rows06144_06272++screenB541500Rows06272_06400
theorem screenB541500Block06144_06400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary06400 screenB541500Rows06144_06400 :=
  screenB541500Block06144_06272.append screenB541500Block06272_06400

def screenB541500Rows06400_06464 : List CellEndpoint := screenB541500Rows06400_06432++screenB541500Rows06432_06464
theorem screenB541500Block06400_06464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06400 screenB541500Boundary06464 screenB541500Rows06400_06464 :=
  screenB541500Block06400_06432.append screenB541500Block06432_06464

def screenB541500Rows06464_06528 : List CellEndpoint := screenB541500Rows06464_06496++screenB541500Rows06496_06528
theorem screenB541500Block06464_06528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06464 screenB541500Boundary06528 screenB541500Rows06464_06528 :=
  screenB541500Block06464_06496.append screenB541500Block06496_06528

def screenB541500Rows06400_06528 : List CellEndpoint := screenB541500Rows06400_06464++screenB541500Rows06464_06528
theorem screenB541500Block06400_06528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06400 screenB541500Boundary06528 screenB541500Rows06400_06528 :=
  screenB541500Block06400_06464.append screenB541500Block06464_06528

def screenB541500Rows06528_06592 : List CellEndpoint := screenB541500Rows06528_06560++screenB541500Rows06560_06592
theorem screenB541500Block06528_06592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06528 screenB541500Boundary06592 screenB541500Rows06528_06592 :=
  screenB541500Block06528_06560.append screenB541500Block06560_06592

def screenB541500Rows06592_06656 : List CellEndpoint := screenB541500Rows06592_06624++screenB541500Rows06624_06656
theorem screenB541500Block06592_06656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06592 screenB541500Boundary06656 screenB541500Rows06592_06656 :=
  screenB541500Block06592_06624.append screenB541500Block06624_06656

def screenB541500Rows06528_06656 : List CellEndpoint := screenB541500Rows06528_06592++screenB541500Rows06592_06656
theorem screenB541500Block06528_06656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06528 screenB541500Boundary06656 screenB541500Rows06528_06656 :=
  screenB541500Block06528_06592.append screenB541500Block06592_06656

def screenB541500Rows06400_06656 : List CellEndpoint := screenB541500Rows06400_06528++screenB541500Rows06528_06656
theorem screenB541500Block06400_06656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06400 screenB541500Boundary06656 screenB541500Rows06400_06656 :=
  screenB541500Block06400_06528.append screenB541500Block06528_06656

def screenB541500Rows06144_06656 : List CellEndpoint := screenB541500Rows06144_06400++screenB541500Rows06400_06656
theorem screenB541500Block06144_06656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary06656 screenB541500Rows06144_06656 :=
  screenB541500Block06144_06400.append screenB541500Block06400_06656

def screenB541500Rows06656_06720 : List CellEndpoint := screenB541500Rows06656_06688++screenB541500Rows06688_06720
theorem screenB541500Block06656_06720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06656 screenB541500Boundary06720 screenB541500Rows06656_06720 :=
  screenB541500Block06656_06688.append screenB541500Block06688_06720

def screenB541500Rows06720_06784 : List CellEndpoint := screenB541500Rows06720_06752++screenB541500Rows06752_06784
theorem screenB541500Block06720_06784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06720 screenB541500Boundary06784 screenB541500Rows06720_06784 :=
  screenB541500Block06720_06752.append screenB541500Block06752_06784

def screenB541500Rows06656_06784 : List CellEndpoint := screenB541500Rows06656_06720++screenB541500Rows06720_06784
theorem screenB541500Block06656_06784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06656 screenB541500Boundary06784 screenB541500Rows06656_06784 :=
  screenB541500Block06656_06720.append screenB541500Block06720_06784

def screenB541500Rows06784_06848 : List CellEndpoint := screenB541500Rows06784_06816++screenB541500Rows06816_06848
theorem screenB541500Block06784_06848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06784 screenB541500Boundary06848 screenB541500Rows06784_06848 :=
  screenB541500Block06784_06816.append screenB541500Block06816_06848

def screenB541500Rows06848_06912 : List CellEndpoint := screenB541500Rows06848_06880++screenB541500Rows06880_06912
theorem screenB541500Block06848_06912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06848 screenB541500Boundary06912 screenB541500Rows06848_06912 :=
  screenB541500Block06848_06880.append screenB541500Block06880_06912

def screenB541500Rows06784_06912 : List CellEndpoint := screenB541500Rows06784_06848++screenB541500Rows06848_06912
theorem screenB541500Block06784_06912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06784 screenB541500Boundary06912 screenB541500Rows06784_06912 :=
  screenB541500Block06784_06848.append screenB541500Block06848_06912

def screenB541500Rows06656_06912 : List CellEndpoint := screenB541500Rows06656_06784++screenB541500Rows06784_06912
theorem screenB541500Block06656_06912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06656 screenB541500Boundary06912 screenB541500Rows06656_06912 :=
  screenB541500Block06656_06784.append screenB541500Block06784_06912

def screenB541500Rows06912_06976 : List CellEndpoint := screenB541500Rows06912_06944++screenB541500Rows06944_06976
theorem screenB541500Block06912_06976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06912 screenB541500Boundary06976 screenB541500Rows06912_06976 :=
  screenB541500Block06912_06944.append screenB541500Block06944_06976

def screenB541500Rows06976_07040 : List CellEndpoint := screenB541500Rows06976_07008++screenB541500Rows07008_07040
theorem screenB541500Block06976_07040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06976 screenB541500Boundary07040 screenB541500Rows06976_07040 :=
  screenB541500Block06976_07008.append screenB541500Block07008_07040

def screenB541500Rows06912_07040 : List CellEndpoint := screenB541500Rows06912_06976++screenB541500Rows06976_07040
theorem screenB541500Block06912_07040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06912 screenB541500Boundary07040 screenB541500Rows06912_07040 :=
  screenB541500Block06912_06976.append screenB541500Block06976_07040

def screenB541500Rows07040_07104 : List CellEndpoint := screenB541500Rows07040_07072++screenB541500Rows07072_07104
theorem screenB541500Block07040_07104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07040 screenB541500Boundary07104 screenB541500Rows07040_07104 :=
  screenB541500Block07040_07072.append screenB541500Block07072_07104

def screenB541500Rows07104_07168 : List CellEndpoint := screenB541500Rows07104_07136++screenB541500Rows07136_07168
theorem screenB541500Block07104_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07104 screenB541500Boundary07168 screenB541500Rows07104_07168 :=
  screenB541500Block07104_07136.append screenB541500Block07136_07168

def screenB541500Rows07040_07168 : List CellEndpoint := screenB541500Rows07040_07104++screenB541500Rows07104_07168
theorem screenB541500Block07040_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary07040 screenB541500Boundary07168 screenB541500Rows07040_07168 :=
  screenB541500Block07040_07104.append screenB541500Block07104_07168

def screenB541500Rows06912_07168 : List CellEndpoint := screenB541500Rows06912_07040++screenB541500Rows07040_07168
theorem screenB541500Block06912_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06912 screenB541500Boundary07168 screenB541500Rows06912_07168 :=
  screenB541500Block06912_07040.append screenB541500Block07040_07168

def screenB541500Rows06656_07168 : List CellEndpoint := screenB541500Rows06656_06912++screenB541500Rows06912_07168
theorem screenB541500Block06656_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06656 screenB541500Boundary07168 screenB541500Rows06656_07168 :=
  screenB541500Block06656_06912.append screenB541500Block06912_07168

def screenB541500Rows06144_07168 : List CellEndpoint := screenB541500Rows06144_06656++screenB541500Rows06656_07168
theorem screenB541500Block06144_07168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary07168 screenB541500Rows06144_07168 :=
  screenB541500Block06144_06656.append screenB541500Block06656_07168

end V8.RealModel.ScreenGrid
