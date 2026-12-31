import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows05632_05664 : List CellEndpoint := [
  ⟨3911344,4169099⟩,
  ⟨3911258,4169018⟩,
  ⟨3911172,4168938⟩,
  ⟨3911087,4168857⟩,
  ⟨3911001,4168776⟩,
  ⟨3910915,4168695⟩,
  ⟨3910830,4168614⟩,
  ⟨3910744,4168533⟩,
  ⟨3910658,4168452⟩,
  ⟨3910573,4168371⟩,
  ⟨3910487,4168291⟩,
  ⟨3910401,4168210⟩,
  ⟨3910316,4168129⟩,
  ⟨3910230,4168048⟩,
  ⟨3910145,4167967⟩,
  ⟨3910059,4167887⟩,
  ⟨3909973,4167806⟩,
  ⟨3909888,4167725⟩,
  ⟨3909802,4167644⟩,
  ⟨3909717,4167564⟩,
  ⟨3909631,4167483⟩,
  ⟨3909546,4167402⟩,
  ⟨3909460,4167322⟩,
  ⟨3909375,4167241⟩,
  ⟨3909289,4167160⟩,
  ⟨3909204,4167080⟩,
  ⟨3909118,4166999⟩,
  ⟨3909033,4166919⟩,
  ⟨3908948,4166838⟩,
  ⟨3908862,4166757⟩,
  ⟨3908777,4166677⟩,
  ⟨3908692,4166596⟩
]

theorem screenA353500Block05632_05664 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05632 screenA353500Boundary05664 screenA353500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5632 screenA353500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05664_05696 : List CellEndpoint := [
  ⟨3908606,4166516⟩,
  ⟨3908521,4166435⟩,
  ⟨3908436,4166355⟩,
  ⟨3908350,4166274⟩,
  ⟨3908265,4166194⟩,
  ⟨3908180,4166113⟩,
  ⟨3908094,4166033⟩,
  ⟨3908009,4165952⟩,
  ⟨3907924,4165872⟩,
  ⟨3907839,4165791⟩,
  ⟨3907753,4165711⟩,
  ⟨3907668,4165631⟩,
  ⟨3907583,4165550⟩,
  ⟨3907498,4165470⟩,
  ⟨3907413,4165390⟩,
  ⟨3907328,4165309⟩,
  ⟨3907242,4165229⟩,
  ⟨3907157,4165149⟩,
  ⟨3907072,4165068⟩,
  ⟨3906987,4164988⟩,
  ⟨3906902,4164908⟩,
  ⟨3906817,4164827⟩,
  ⟨3906732,4164747⟩,
  ⟨3906647,4164667⟩,
  ⟨3906562,4164587⟩,
  ⟨3906477,4164506⟩,
  ⟨3906392,4164426⟩,
  ⟨3906307,4164346⟩,
  ⟨3906222,4164266⟩,
  ⟨3906137,4164186⟩,
  ⟨3906052,4164105⟩,
  ⟨3905967,4164025⟩
]

theorem screenA353500Block05664_05696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05664 screenA353500Boundary05696 screenA353500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5664 screenA353500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05696_05728 : List CellEndpoint := [
  ⟨3905882,4163945⟩,
  ⟨3905797,4163865⟩,
  ⟨3905712,4163785⟩,
  ⟨3905627,4163705⟩,
  ⟨3905543,4163625⟩,
  ⟨3905458,4163545⟩,
  ⟨3905373,4163465⟩,
  ⟨3905288,4163385⟩,
  ⟨3905203,4163305⟩,
  ⟨3905118,4163225⟩,
  ⟨3905034,4163145⟩,
  ⟨3904949,4163065⟩,
  ⟨3904864,4162985⟩,
  ⟨3904779,4162905⟩,
  ⟨3904695,4162825⟩,
  ⟨3904610,4162745⟩,
  ⟨3904525,4162665⟩,
  ⟨3904440,4162585⟩,
  ⟨3904356,4162505⟩,
  ⟨3904271,4162425⟩,
  ⟨3904186,4162345⟩,
  ⟨3904102,4162265⟩,
  ⟨3904017,4162185⟩,
  ⟨3903933,4162106⟩,
  ⟨3903848,4162026⟩,
  ⟨3903763,4161946⟩,
  ⟨3903679,4161866⟩,
  ⟨3903594,4161786⟩,
  ⟨3903510,4161707⟩,
  ⟨3903425,4161627⟩,
  ⟨3903341,4161547⟩,
  ⟨3903256,4161467⟩
]

theorem screenA353500Block05696_05728 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05696 screenA353500Boundary05728 screenA353500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5696 screenA353500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05728_05760 : List CellEndpoint := [
  ⟨3903172,4161388⟩,
  ⟨3903087,4161308⟩,
  ⟨3903003,4161228⟩,
  ⟨3902918,4161149⟩,
  ⟨3902834,4161069⟩,
  ⟨3902749,4160989⟩,
  ⟨3902665,4160910⟩,
  ⟨3902580,4160830⟩,
  ⟨3902496,4160750⟩,
  ⟨3902412,4160671⟩,
  ⟨3902327,4160591⟩,
  ⟨3902243,4160511⟩,
  ⟨3902159,4160432⟩,
  ⟨3902074,4160352⟩,
  ⟨3901990,4160273⟩,
  ⟨3901906,4160193⟩,
  ⟨3901821,4160114⟩,
  ⟨3901737,4160034⟩,
  ⟨3901653,4159955⟩,
  ⟨3901568,4159875⟩,
  ⟨3901484,4159796⟩,
  ⟨3901400,4159716⟩,
  ⟨3901316,4159637⟩,
  ⟨3901232,4159557⟩,
  ⟨3901147,4159478⟩,
  ⟨3901063,4159398⟩,
  ⟨3900979,4159319⟩,
  ⟨3900895,4159240⟩,
  ⟨3900811,4159160⟩,
  ⟨3900727,4159081⟩,
  ⟨3900643,4159002⟩,
  ⟨3900558,4158922⟩
]

theorem screenA353500Block05728_05760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05728 screenA353500Boundary05760 screenA353500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5728 screenA353500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05760_05792 : List CellEndpoint := [
  ⟨3900474,4158843⟩,
  ⟨3900390,4158764⟩,
  ⟨3900306,4158684⟩,
  ⟨3900222,4158605⟩,
  ⟨3900138,4158526⟩,
  ⟨3900054,4158446⟩,
  ⟨3899970,4158367⟩,
  ⟨3899886,4158288⟩,
  ⟨3899802,4158209⟩,
  ⟨3899718,4158129⟩,
  ⟨3899634,4158050⟩,
  ⟨3899550,4157971⟩,
  ⟨3899466,4157892⟩,
  ⟨3899382,4157813⟩,
  ⟨3899298,4157734⟩,
  ⟨3899215,4157654⟩,
  ⟨3899131,4157575⟩,
  ⟨3899047,4157496⟩,
  ⟨3898963,4157417⟩,
  ⟨3898879,4157338⟩,
  ⟨3898795,4157259⟩,
  ⟨3898711,4157180⟩,
  ⟨3898628,4157101⟩,
  ⟨3898544,4157022⟩,
  ⟨3898460,4156943⟩,
  ⟨3898376,4156864⟩,
  ⟨3898293,4156785⟩,
  ⟨3898209,4156706⟩,
  ⟨3898125,4156627⟩,
  ⟨3898041,4156548⟩,
  ⟨3897958,4156469⟩,
  ⟨3897874,4156390⟩
]

theorem screenA353500Block05760_05792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05760 screenA353500Boundary05792 screenA353500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5760 screenA353500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05792_05824 : List CellEndpoint := [
  ⟨3897790,4156311⟩,
  ⟨3897707,4156232⟩,
  ⟨3897623,4156153⟩,
  ⟨3897539,4156074⟩,
  ⟨3897456,4155995⟩,
  ⟨3897372,4155916⟩,
  ⟨3897288,4155837⟩,
  ⟨3897205,4155759⟩,
  ⟨3897121,4155680⟩,
  ⟨3897038,4155601⟩,
  ⟨3896954,4155522⟩,
  ⟨3896871,4155443⟩,
  ⟨3896787,4155365⟩,
  ⟨3896704,4155286⟩,
  ⟨3896620,4155207⟩,
  ⟨3896537,4155128⟩,
  ⟨3896453,4155050⟩,
  ⟨3896370,4154971⟩,
  ⟨3896286,4154892⟩,
  ⟨3896203,4154813⟩,
  ⟨3896119,4154735⟩,
  ⟨3896036,4154656⟩,
  ⟨3895953,4154577⟩,
  ⟨3895869,4154499⟩,
  ⟨3895786,4154420⟩,
  ⟨3895703,4154341⟩,
  ⟨3895619,4154263⟩,
  ⟨3895536,4154184⟩,
  ⟨3895453,4154106⟩,
  ⟨3895369,4154027⟩,
  ⟨3895286,4153948⟩,
  ⟨3895203,4153870⟩
]

theorem screenA353500Block05792_05824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05792 screenA353500Boundary05824 screenA353500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5792 screenA353500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05824_05856 : List CellEndpoint := [
  ⟨3895119,4153791⟩,
  ⟨3895036,4153713⟩,
  ⟨3894953,4153634⟩,
  ⟨3894870,4153556⟩,
  ⟨3894786,4153477⟩,
  ⟨3894703,4153399⟩,
  ⟨3894620,4153320⟩,
  ⟨3894537,4153242⟩,
  ⟨3894454,4153163⟩,
  ⟨3894371,4153085⟩,
  ⟨3894287,4153007⟩,
  ⟨3894204,4152928⟩,
  ⟨3894121,4152850⟩,
  ⟨3894038,4152771⟩,
  ⟨3893955,4152693⟩,
  ⟨3893872,4152615⟩,
  ⟨3893789,4152536⟩,
  ⟨3893706,4152458⟩,
  ⟨3893623,4152380⟩,
  ⟨3893540,4152301⟩,
  ⟨3893457,4152223⟩,
  ⟨3893374,4152145⟩,
  ⟨3893291,4152066⟩,
  ⟨3893208,4151988⟩,
  ⟨3893125,4151910⟩,
  ⟨3893042,4151832⟩,
  ⟨3892959,4151753⟩,
  ⟨3892876,4151675⟩,
  ⟨3892793,4151597⟩,
  ⟨3892710,4151519⟩,
  ⟨3892627,4151441⟩,
  ⟨3892544,4151362⟩
]

theorem screenA353500Block05824_05856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05824 screenA353500Boundary05856 screenA353500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5824 screenA353500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05856_05888 : List CellEndpoint := [
  ⟨3892461,4151284⟩,
  ⟨3892379,4151206⟩,
  ⟨3892296,4151128⟩,
  ⟨3892213,4151050⟩,
  ⟨3892130,4150972⟩,
  ⟨3892047,4150894⟩,
  ⟨3891964,4150816⟩,
  ⟨3891882,4150738⟩,
  ⟨3891799,4150659⟩,
  ⟨3891716,4150581⟩,
  ⟨3891633,4150503⟩,
  ⟨3891551,4150425⟩,
  ⟨3891468,4150347⟩,
  ⟨3891385,4150269⟩,
  ⟨3891303,4150191⟩,
  ⟨3891220,4150113⟩,
  ⟨3891137,4150035⟩,
  ⟨3891055,4149957⟩,
  ⟨3890972,4149879⟩,
  ⟨3890889,4149802⟩,
  ⟨3890807,4149724⟩,
  ⟨3890724,4149646⟩,
  ⟨3890642,4149568⟩,
  ⟨3890559,4149490⟩,
  ⟨3890476,4149412⟩,
  ⟨3890394,4149334⟩,
  ⟨3890311,4149256⟩,
  ⟨3890229,4149179⟩,
  ⟨3890146,4149101⟩,
  ⟨3890064,4149023⟩,
  ⟨3889981,4148945⟩,
  ⟨3889899,4148867⟩
]

theorem screenA353500Block05856_05888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05856 screenA353500Boundary05888 screenA353500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5856 screenA353500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05888_05920 : List CellEndpoint := [
  ⟨3889816,4148790⟩,
  ⟨3889734,4148712⟩,
  ⟨3889651,4148634⟩,
  ⟨3889569,4148556⟩,
  ⟨3889486,4148479⟩,
  ⟨3889404,4148401⟩,
  ⟨3889322,4148323⟩,
  ⟨3889239,4148245⟩,
  ⟨3889157,4148168⟩,
  ⟨3889075,4148090⟩,
  ⟨3888992,4148012⟩,
  ⟨3888910,4147935⟩,
  ⟨3888828,4147857⟩,
  ⟨3888745,4147779⟩,
  ⟨3888663,4147702⟩,
  ⟨3888581,4147624⟩,
  ⟨3888498,4147547⟩,
  ⟨3888416,4147469⟩,
  ⟨3888334,4147392⟩,
  ⟨3888252,4147314⟩,
  ⟨3888169,4147236⟩,
  ⟨3888087,4147159⟩,
  ⟨3888005,4147081⟩,
  ⟨3887923,4147004⟩,
  ⟨3887841,4146926⟩,
  ⟨3887758,4146849⟩,
  ⟨3887676,4146771⟩,
  ⟨3887594,4146694⟩,
  ⟨3887512,4146617⟩,
  ⟨3887430,4146539⟩,
  ⟨3887348,4146462⟩,
  ⟨3887266,4146384⟩
]

theorem screenA353500Block05888_05920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05888 screenA353500Boundary05920 screenA353500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5888 screenA353500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05920_05952 : List CellEndpoint := [
  ⟨3887184,4146307⟩,
  ⟨3887102,4146230⟩,
  ⟨3887020,4146152⟩,
  ⟨3886938,4146075⟩,
  ⟨3886856,4145997⟩,
  ⟨3886774,4145920⟩,
  ⟨3886692,4145843⟩,
  ⟨3886610,4145765⟩,
  ⟨3886528,4145688⟩,
  ⟨3886446,4145611⟩,
  ⟨3886364,4145534⟩,
  ⟨3886282,4145456⟩,
  ⟨3886200,4145379⟩,
  ⟨3886118,4145302⟩,
  ⟨3886036,4145225⟩,
  ⟨3885954,4145147⟩,
  ⟨3885872,4145070⟩,
  ⟨3885790,4144993⟩,
  ⟨3885708,4144916⟩,
  ⟨3885627,4144839⟩,
  ⟨3885545,4144761⟩,
  ⟨3885463,4144684⟩,
  ⟨3885381,4144607⟩,
  ⟨3885299,4144530⟩,
  ⟨3885218,4144453⟩,
  ⟨3885136,4144376⟩,
  ⟨3885054,4144299⟩,
  ⟨3884972,4144222⟩,
  ⟨3884891,4144145⟩,
  ⟨3884809,4144067⟩,
  ⟨3884727,4143990⟩,
  ⟨3884645,4143913⟩
]

theorem screenA353500Block05920_05952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05920 screenA353500Boundary05952 screenA353500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5920 screenA353500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05952_05984 : List CellEndpoint := [
  ⟨3884564,4143836⟩,
  ⟨3884482,4143759⟩,
  ⟨3884400,4143682⟩,
  ⟨3884319,4143605⟩,
  ⟨3884237,4143528⟩,
  ⟨3884156,4143451⟩,
  ⟨3884074,4143374⟩,
  ⟨3883992,4143298⟩,
  ⟨3883911,4143221⟩,
  ⟨3883829,4143144⟩,
  ⟨3883748,4143067⟩,
  ⟨3883666,4142990⟩,
  ⟨3883585,4142913⟩,
  ⟨3883503,4142836⟩,
  ⟨3883421,4142759⟩,
  ⟨3883340,4142682⟩,
  ⟨3883258,4142606⟩,
  ⟨3883177,4142529⟩,
  ⟨3883096,4142452⟩,
  ⟨3883014,4142375⟩,
  ⟨3882933,4142298⟩,
  ⟨3882851,4142222⟩,
  ⟨3882770,4142145⟩,
  ⟨3882688,4142068⟩,
  ⟨3882607,4141991⟩,
  ⟨3882526,4141915⟩,
  ⟨3882444,4141838⟩,
  ⟨3882363,4141761⟩,
  ⟨3882282,4141684⟩,
  ⟨3882200,4141608⟩,
  ⟨3882119,4141531⟩,
  ⟨3882038,4141454⟩
]

theorem screenA353500Block05952_05984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05952 screenA353500Boundary05984 screenA353500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5952 screenA353500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05984_06016 : List CellEndpoint := [
  ⟨3881956,4141378⟩,
  ⟨3881875,4141301⟩,
  ⟨3881794,4141224⟩,
  ⟨3881712,4141148⟩,
  ⟨3881631,4141071⟩,
  ⟨3881550,4140995⟩,
  ⟨3881469,4140918⟩,
  ⟨3881387,4140841⟩,
  ⟨3881306,4140765⟩,
  ⟨3881225,4140688⟩,
  ⟨3881144,4140612⟩,
  ⟨3881063,4140535⟩,
  ⟨3880982,4140459⟩,
  ⟨3880900,4140382⟩,
  ⟨3880819,4140306⟩,
  ⟨3880738,4140229⟩,
  ⟨3880657,4140153⟩,
  ⟨3880576,4140076⟩,
  ⟨3880495,4140000⟩,
  ⟨3880414,4139924⟩,
  ⟨3880333,4139847⟩,
  ⟨3880252,4139771⟩,
  ⟨3880171,4139694⟩,
  ⟨3880090,4139618⟩,
  ⟨3880009,4139542⟩,
  ⟨3879928,4139465⟩,
  ⟨3879847,4139389⟩,
  ⟨3879766,4139312⟩,
  ⟨3879685,4139236⟩,
  ⟨3879604,4139160⟩,
  ⟨3879523,4139083⟩,
  ⟨3879442,4139007⟩
]

theorem screenA353500Block05984_06016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05984 screenA353500Boundary06016 screenA353500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5984 screenA353500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06016_06048 : List CellEndpoint := [
  ⟨3879361,4138931⟩,
  ⟨3879280,4138855⟩,
  ⟨3879199,4138778⟩,
  ⟨3879118,4138702⟩,
  ⟨3879037,4138626⟩,
  ⟨3878957,4138550⟩,
  ⟨3878876,4138473⟩,
  ⟨3878795,4138397⟩,
  ⟨3878714,4138321⟩,
  ⟨3878633,4138245⟩,
  ⟨3878552,4138169⟩,
  ⟨3878472,4138093⟩,
  ⟨3878391,4138016⟩,
  ⟨3878310,4137940⟩,
  ⟨3878229,4137864⟩,
  ⟨3878149,4137788⟩,
  ⟨3878068,4137712⟩,
  ⟨3877987,4137636⟩,
  ⟨3877906,4137560⟩,
  ⟨3877826,4137484⟩,
  ⟨3877745,4137408⟩,
  ⟨3877664,4137332⟩,
  ⟨3877584,4137255⟩,
  ⟨3877503,4137179⟩,
  ⟨3877422,4137103⟩,
  ⟨3877342,4137027⟩,
  ⟨3877261,4136951⟩,
  ⟨3877181,4136875⟩,
  ⟨3877100,4136800⟩,
  ⟨3877019,4136724⟩,
  ⟨3876939,4136648⟩,
  ⟨3876858,4136572⟩
]

theorem screenA353500Block06016_06048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06016 screenA353500Boundary06048 screenA353500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6016 screenA353500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06048_06080 : List CellEndpoint := [
  ⟨3876778,4136496⟩,
  ⟨3876697,4136420⟩,
  ⟨3876617,4136344⟩,
  ⟨3876536,4136268⟩,
  ⟨3876456,4136192⟩,
  ⟨3876375,4136116⟩,
  ⟨3876295,4136040⟩,
  ⟨3876214,4135965⟩,
  ⟨3876134,4135889⟩,
  ⟨3876053,4135813⟩,
  ⟨3875973,4135737⟩,
  ⟨3875893,4135661⟩,
  ⟨3875812,4135586⟩,
  ⟨3875732,4135510⟩,
  ⟨3875651,4135434⟩,
  ⟨3875571,4135358⟩,
  ⟨3875491,4135283⟩,
  ⟨3875410,4135207⟩,
  ⟨3875330,4135131⟩,
  ⟨3875250,4135055⟩,
  ⟨3875169,4134980⟩,
  ⟨3875089,4134904⟩,
  ⟨3875009,4134828⟩,
  ⟨3874929,4134753⟩,
  ⟨3874848,4134677⟩,
  ⟨3874768,4134601⟩,
  ⟨3874688,4134526⟩,
  ⟨3874608,4134450⟩,
  ⟨3874527,4134374⟩,
  ⟨3874447,4134299⟩,
  ⟨3874367,4134223⟩,
  ⟨3874287,4134148⟩
]

theorem screenA353500Block06048_06080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06048 screenA353500Boundary06080 screenA353500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6048 screenA353500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06080_06112 : List CellEndpoint := [
  ⟨3874207,4134072⟩,
  ⟨3874127,4133997⟩,
  ⟨3874046,4133921⟩,
  ⟨3873966,4133846⟩,
  ⟨3873886,4133770⟩,
  ⟨3873806,4133695⟩,
  ⟨3873726,4133619⟩,
  ⟨3873646,4133544⟩,
  ⟨3873566,4133468⟩,
  ⟨3873486,4133393⟩,
  ⟨3873406,4133317⟩,
  ⟨3873326,4133242⟩,
  ⟨3873246,4133166⟩,
  ⟨3873166,4133091⟩,
  ⟨3873086,4133015⟩,
  ⟨3873006,4132940⟩,
  ⟨3872926,4132865⟩,
  ⟨3872846,4132789⟩,
  ⟨3872766,4132714⟩,
  ⟨3872686,4132639⟩,
  ⟨3872606,4132563⟩,
  ⟨3872526,4132488⟩,
  ⟨3872446,4132413⟩,
  ⟨3872366,4132337⟩,
  ⟨3872286,4132262⟩,
  ⟨3872206,4132187⟩,
  ⟨3872126,4132111⟩,
  ⟨3872047,4132036⟩,
  ⟨3871967,4131961⟩,
  ⟨3871887,4131886⟩,
  ⟨3871807,4131810⟩,
  ⟨3871727,4131735⟩
]

theorem screenA353500Block06080_06112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06080 screenA353500Boundary06112 screenA353500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6080 screenA353500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06112_06144 : List CellEndpoint := [
  ⟨3871648,4131660⟩,
  ⟨3871568,4131585⟩,
  ⟨3871488,4131510⟩,
  ⟨3871408,4131434⟩,
  ⟨3871328,4131359⟩,
  ⟨3871249,4131284⟩,
  ⟨3871169,4131209⟩,
  ⟨3871089,4131134⟩,
  ⟨3871010,4131059⟩,
  ⟨3870930,4130984⟩,
  ⟨3870850,4130909⟩,
  ⟨3870771,4130833⟩,
  ⟨3870691,4130758⟩,
  ⟨3870611,4130683⟩,
  ⟨3870532,4130608⟩,
  ⟨3870452,4130533⟩,
  ⟨3870372,4130458⟩,
  ⟨3870293,4130383⟩,
  ⟨3870213,4130308⟩,
  ⟨3870134,4130233⟩,
  ⟨3870054,4130158⟩,
  ⟨3869974,4130083⟩,
  ⟨3869895,4130008⟩,
  ⟨3869815,4129933⟩,
  ⟨3869736,4129858⟩,
  ⟨3869656,4129783⟩,
  ⟨3869577,4129708⟩,
  ⟨3869497,4129634⟩,
  ⟨3869418,4129559⟩,
  ⟨3869338,4129484⟩,
  ⟨3869259,4129409⟩,
  ⟨3869179,4129334⟩
]

theorem screenA353500Block06112_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06112 screenA353500Boundary06144 screenA353500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6112 screenA353500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05632_05696 : List CellEndpoint := screenA353500Rows05632_05664++screenA353500Rows05664_05696
theorem screenA353500Block05632_05696 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05632 screenA353500Boundary05696 screenA353500Rows05632_05696 :=
  screenA353500Block05632_05664.append screenA353500Block05664_05696

def screenA353500Rows05696_05760 : List CellEndpoint := screenA353500Rows05696_05728++screenA353500Rows05728_05760
theorem screenA353500Block05696_05760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05696 screenA353500Boundary05760 screenA353500Rows05696_05760 :=
  screenA353500Block05696_05728.append screenA353500Block05728_05760

def screenA353500Rows05632_05760 : List CellEndpoint := screenA353500Rows05632_05696++screenA353500Rows05696_05760
theorem screenA353500Block05632_05760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05632 screenA353500Boundary05760 screenA353500Rows05632_05760 :=
  screenA353500Block05632_05696.append screenA353500Block05696_05760

def screenA353500Rows05760_05824 : List CellEndpoint := screenA353500Rows05760_05792++screenA353500Rows05792_05824
theorem screenA353500Block05760_05824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05760 screenA353500Boundary05824 screenA353500Rows05760_05824 :=
  screenA353500Block05760_05792.append screenA353500Block05792_05824

def screenA353500Rows05824_05888 : List CellEndpoint := screenA353500Rows05824_05856++screenA353500Rows05856_05888
theorem screenA353500Block05824_05888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05824 screenA353500Boundary05888 screenA353500Rows05824_05888 :=
  screenA353500Block05824_05856.append screenA353500Block05856_05888

def screenA353500Rows05760_05888 : List CellEndpoint := screenA353500Rows05760_05824++screenA353500Rows05824_05888
theorem screenA353500Block05760_05888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05760 screenA353500Boundary05888 screenA353500Rows05760_05888 :=
  screenA353500Block05760_05824.append screenA353500Block05824_05888

def screenA353500Rows05632_05888 : List CellEndpoint := screenA353500Rows05632_05760++screenA353500Rows05760_05888
theorem screenA353500Block05632_05888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05632 screenA353500Boundary05888 screenA353500Rows05632_05888 :=
  screenA353500Block05632_05760.append screenA353500Block05760_05888

def screenA353500Rows05888_05952 : List CellEndpoint := screenA353500Rows05888_05920++screenA353500Rows05920_05952
theorem screenA353500Block05888_05952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05888 screenA353500Boundary05952 screenA353500Rows05888_05952 :=
  screenA353500Block05888_05920.append screenA353500Block05920_05952

def screenA353500Rows05952_06016 : List CellEndpoint := screenA353500Rows05952_05984++screenA353500Rows05984_06016
theorem screenA353500Block05952_06016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05952 screenA353500Boundary06016 screenA353500Rows05952_06016 :=
  screenA353500Block05952_05984.append screenA353500Block05984_06016

def screenA353500Rows05888_06016 : List CellEndpoint := screenA353500Rows05888_05952++screenA353500Rows05952_06016
theorem screenA353500Block05888_06016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05888 screenA353500Boundary06016 screenA353500Rows05888_06016 :=
  screenA353500Block05888_05952.append screenA353500Block05952_06016

def screenA353500Rows06016_06080 : List CellEndpoint := screenA353500Rows06016_06048++screenA353500Rows06048_06080
theorem screenA353500Block06016_06080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06016 screenA353500Boundary06080 screenA353500Rows06016_06080 :=
  screenA353500Block06016_06048.append screenA353500Block06048_06080

def screenA353500Rows06080_06144 : List CellEndpoint := screenA353500Rows06080_06112++screenA353500Rows06112_06144
theorem screenA353500Block06080_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06080 screenA353500Boundary06144 screenA353500Rows06080_06144 :=
  screenA353500Block06080_06112.append screenA353500Block06112_06144

def screenA353500Rows06016_06144 : List CellEndpoint := screenA353500Rows06016_06080++screenA353500Rows06080_06144
theorem screenA353500Block06016_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06016 screenA353500Boundary06144 screenA353500Rows06016_06144 :=
  screenA353500Block06016_06080.append screenA353500Block06080_06144

def screenA353500Rows05888_06144 : List CellEndpoint := screenA353500Rows05888_06016++screenA353500Rows06016_06144
theorem screenA353500Block05888_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05888 screenA353500Boundary06144 screenA353500Rows05888_06144 :=
  screenA353500Block05888_06016.append screenA353500Block06016_06144

def screenA353500Rows05632_06144 : List CellEndpoint := screenA353500Rows05632_05888++screenA353500Rows05888_06144
theorem screenA353500Block05632_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05632 screenA353500Boundary06144 screenA353500Rows05632_06144 :=
  screenA353500Block05632_05888.append screenA353500Block05888_06144

end V8.RealModel.ScreenGrid
