import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows09216_09248 : List CellEndpoint := [
  ⟨3347485,3642751⟩,
  ⟨3347424,3642695⟩,
  ⟨3347363,3642640⟩,
  ⟨3347302,3642584⟩,
  ⟨3347240,3642528⟩,
  ⟨3347179,3642472⟩,
  ⟨3347118,3642416⟩,
  ⟨3347057,3642360⟩,
  ⟨3346996,3642305⟩,
  ⟨3346935,3642249⟩,
  ⟨3346874,3642193⟩,
  ⟨3346813,3642137⟩,
  ⟨3346751,3642082⟩,
  ⟨3346690,3642026⟩,
  ⟨3346629,3641970⟩,
  ⟨3346568,3641914⟩,
  ⟨3346507,3641858⟩,
  ⟨3346446,3641803⟩,
  ⟨3346385,3641747⟩,
  ⟨3346324,3641691⟩,
  ⟨3346263,3641635⟩,
  ⟨3346202,3641580⟩,
  ⟨3346141,3641524⟩,
  ⟨3346080,3641468⟩,
  ⟨3346019,3641413⟩,
  ⟨3345958,3641357⟩,
  ⟨3345896,3641301⟩,
  ⟨3345835,3641245⟩,
  ⟨3345774,3641190⟩,
  ⟨3345713,3641134⟩,
  ⟨3345652,3641078⟩,
  ⟨3345591,3641023⟩
]

theorem screenA114500Block09216_09248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary09248 screenA114500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9216 screenA114500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09248_09280 : List CellEndpoint := [
  ⟨3345530,3640967⟩,
  ⟨3345469,3640911⟩,
  ⟨3345408,3640856⟩,
  ⟨3345347,3640800⟩,
  ⟨3345286,3640744⟩,
  ⟨3345225,3640689⟩,
  ⟨3345165,3640633⟩,
  ⟨3345104,3640577⟩,
  ⟨3345043,3640522⟩,
  ⟨3344982,3640466⟩,
  ⟨3344921,3640411⟩,
  ⟨3344860,3640355⟩,
  ⟨3344799,3640299⟩,
  ⟨3344738,3640244⟩,
  ⟨3344677,3640188⟩,
  ⟨3344616,3640133⟩,
  ⟨3344555,3640077⟩,
  ⟨3344494,3640021⟩,
  ⟨3344433,3639966⟩,
  ⟨3344372,3639910⟩,
  ⟨3344312,3639855⟩,
  ⟨3344251,3639799⟩,
  ⟨3344190,3639744⟩,
  ⟨3344129,3639688⟩,
  ⟨3344068,3639632⟩,
  ⟨3344007,3639577⟩,
  ⟨3343946,3639521⟩,
  ⟨3343885,3639466⟩,
  ⟨3343825,3639410⟩,
  ⟨3343764,3639355⟩,
  ⟨3343703,3639299⟩,
  ⟨3343642,3639244⟩
]

theorem screenA114500Block09248_09280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09248 screenA114500Boundary09280 screenA114500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9248 screenA114500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09280_09312 : List CellEndpoint := [
  ⟨3343581,3639188⟩,
  ⟨3343520,3639133⟩,
  ⟨3343460,3639077⟩,
  ⟨3343399,3639022⟩,
  ⟨3343338,3638966⟩,
  ⟨3343277,3638911⟩,
  ⟨3343216,3638855⟩,
  ⟨3343156,3638800⟩,
  ⟨3343095,3638744⟩,
  ⟨3343034,3638689⟩,
  ⟨3342973,3638633⟩,
  ⟨3342912,3638578⟩,
  ⟨3342852,3638523⟩,
  ⟨3342791,3638467⟩,
  ⟨3342730,3638412⟩,
  ⟨3342669,3638356⟩,
  ⟨3342609,3638301⟩,
  ⟨3342548,3638245⟩,
  ⟨3342487,3638190⟩,
  ⟨3342426,3638135⟩,
  ⟨3342366,3638079⟩,
  ⟨3342305,3638024⟩,
  ⟨3342244,3637968⟩,
  ⟨3342184,3637913⟩,
  ⟨3342123,3637858⟩,
  ⟨3342062,3637802⟩,
  ⟨3342001,3637747⟩,
  ⟨3341941,3637691⟩,
  ⟨3341880,3637636⟩,
  ⟨3341819,3637581⟩,
  ⟨3341759,3637525⟩,
  ⟨3341698,3637470⟩
]

theorem screenA114500Block09280_09312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09280 screenA114500Boundary09312 screenA114500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9280 screenA114500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09312_09344 : List CellEndpoint := [
  ⟨3341637,3637415⟩,
  ⟨3341577,3637359⟩,
  ⟨3341516,3637304⟩,
  ⟨3341455,3637249⟩,
  ⟨3341395,3637193⟩,
  ⟨3341334,3637138⟩,
  ⟨3341273,3637083⟩,
  ⟨3341213,3637027⟩,
  ⟨3341152,3636972⟩,
  ⟨3341092,3636917⟩,
  ⟨3341031,3636862⟩,
  ⟨3340970,3636806⟩,
  ⟨3340910,3636751⟩,
  ⟨3340849,3636696⟩,
  ⟨3340789,3636641⟩,
  ⟨3340728,3636585⟩,
  ⟨3340667,3636530⟩,
  ⟨3340607,3636475⟩,
  ⟨3340546,3636419⟩,
  ⟨3340486,3636364⟩,
  ⟨3340425,3636309⟩,
  ⟨3340364,3636254⟩,
  ⟨3340304,3636199⟩,
  ⟨3340243,3636143⟩,
  ⟨3340183,3636088⟩,
  ⟨3340122,3636033⟩,
  ⟨3340062,3635978⟩,
  ⟨3340001,3635923⟩,
  ⟨3339941,3635867⟩,
  ⟨3339880,3635812⟩,
  ⟨3339820,3635757⟩,
  ⟨3339759,3635702⟩
]

theorem screenA114500Block09312_09344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09312 screenA114500Boundary09344 screenA114500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9312 screenA114500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09344_09376 : List CellEndpoint := [
  ⟨3339699,3635647⟩,
  ⟨3339638,3635591⟩,
  ⟨3339578,3635536⟩,
  ⟨3339517,3635481⟩,
  ⟨3339457,3635426⟩,
  ⟨3339396,3635371⟩,
  ⟨3339336,3635316⟩,
  ⟨3339275,3635260⟩,
  ⟨3339215,3635205⟩,
  ⟨3339155,3635150⟩,
  ⟨3339094,3635095⟩,
  ⟨3339034,3635040⟩,
  ⟨3338973,3634985⟩,
  ⟨3338913,3634930⟩,
  ⟨3338852,3634875⟩,
  ⟨3338792,3634820⟩,
  ⟨3338731,3634764⟩,
  ⟨3338671,3634709⟩,
  ⟨3338611,3634654⟩,
  ⟨3338550,3634599⟩,
  ⟨3338490,3634544⟩,
  ⟨3338429,3634489⟩,
  ⟨3338369,3634434⟩,
  ⟨3338309,3634379⟩,
  ⟨3338248,3634324⟩,
  ⟨3338188,3634269⟩,
  ⟨3338128,3634214⟩,
  ⟨3338067,3634159⟩,
  ⟨3338007,3634104⟩,
  ⟨3337946,3634049⟩,
  ⟨3337886,3633994⟩,
  ⟨3337826,3633939⟩
]

theorem screenA114500Block09344_09376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09344 screenA114500Boundary09376 screenA114500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9344 screenA114500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09376_09408 : List CellEndpoint := [
  ⟨3337765,3633884⟩,
  ⟨3337705,3633829⟩,
  ⟨3337645,3633774⟩,
  ⟨3337584,3633719⟩,
  ⟨3337524,3633664⟩,
  ⟨3337464,3633609⟩,
  ⟨3337403,3633554⟩,
  ⟨3337343,3633499⟩,
  ⟨3337283,3633444⟩,
  ⟨3337223,3633389⟩,
  ⟨3337162,3633334⟩,
  ⟨3337102,3633279⟩,
  ⟨3337042,3633224⟩,
  ⟨3336981,3633169⟩,
  ⟨3336921,3633114⟩,
  ⟨3336861,3633059⟩,
  ⟨3336801,3633004⟩,
  ⟨3336740,3632949⟩,
  ⟨3336680,3632894⟩,
  ⟨3336620,3632839⟩,
  ⟨3336560,3632785⟩,
  ⟨3336499,3632730⟩,
  ⟨3336439,3632675⟩,
  ⟨3336379,3632620⟩,
  ⟨3336319,3632565⟩,
  ⟨3336259,3632510⟩,
  ⟨3336198,3632455⟩,
  ⟨3336138,3632400⟩,
  ⟨3336078,3632346⟩,
  ⟨3336018,3632291⟩,
  ⟨3335958,3632236⟩,
  ⟨3335897,3632181⟩
]

theorem screenA114500Block09376_09408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09376 screenA114500Boundary09408 screenA114500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9376 screenA114500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09408_09440 : List CellEndpoint := [
  ⟨3335837,3632126⟩,
  ⟨3335777,3632071⟩,
  ⟨3335717,3632016⟩,
  ⟨3335657,3631962⟩,
  ⟨3335596,3631907⟩,
  ⟨3335536,3631852⟩,
  ⟨3335476,3631797⟩,
  ⟨3335416,3631742⟩,
  ⟨3335356,3631688⟩,
  ⟨3335296,3631633⟩,
  ⟨3335236,3631578⟩,
  ⟨3335175,3631523⟩,
  ⟨3335115,3631468⟩,
  ⟨3335055,3631414⟩,
  ⟨3334995,3631359⟩,
  ⟨3334935,3631304⟩,
  ⟨3334875,3631249⟩,
  ⟨3334815,3631194⟩,
  ⟨3334755,3631140⟩,
  ⟨3334695,3631085⟩,
  ⟨3334635,3631030⟩,
  ⟨3334575,3630975⟩,
  ⟨3334514,3630921⟩,
  ⟨3334454,3630866⟩,
  ⟨3334394,3630811⟩,
  ⟨3334334,3630757⟩,
  ⟨3334274,3630702⟩,
  ⟨3334214,3630647⟩,
  ⟨3334154,3630592⟩,
  ⟨3334094,3630538⟩,
  ⟨3334034,3630483⟩,
  ⟨3333974,3630428⟩
]

theorem screenA114500Block09408_09440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09408 screenA114500Boundary09440 screenA114500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9408 screenA114500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09440_09472 : List CellEndpoint := [
  ⟨3333914,3630374⟩,
  ⟨3333854,3630319⟩,
  ⟨3333794,3630264⟩,
  ⟨3333734,3630210⟩,
  ⟨3333674,3630155⟩,
  ⟨3333614,3630100⟩,
  ⟨3333554,3630046⟩,
  ⟨3333494,3629991⟩,
  ⟨3333434,3629936⟩,
  ⟨3333374,3629882⟩,
  ⟨3333314,3629827⟩,
  ⟨3333254,3629773⟩,
  ⟨3333194,3629718⟩,
  ⟨3333134,3629663⟩,
  ⟨3333074,3629609⟩,
  ⟨3333015,3629554⟩,
  ⟨3332955,3629499⟩,
  ⟨3332895,3629445⟩,
  ⟨3332835,3629390⟩,
  ⟨3332775,3629336⟩,
  ⟨3332715,3629281⟩,
  ⟨3332655,3629227⟩,
  ⟨3332595,3629172⟩,
  ⟨3332535,3629117⟩,
  ⟨3332475,3629063⟩,
  ⟨3332415,3629008⟩,
  ⟨3332356,3628954⟩,
  ⟨3332296,3628899⟩,
  ⟨3332236,3628845⟩,
  ⟨3332176,3628790⟩,
  ⟨3332116,3628736⟩,
  ⟨3332056,3628681⟩
]

theorem screenA114500Block09440_09472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09440 screenA114500Boundary09472 screenA114500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9440 screenA114500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09472_09504 : List CellEndpoint := [
  ⟨3331996,3628626⟩,
  ⟨3331937,3628572⟩,
  ⟨3331877,3628517⟩,
  ⟨3331817,3628463⟩,
  ⟨3331757,3628408⟩,
  ⟨3331697,3628354⟩,
  ⟨3331637,3628299⟩,
  ⟨3331578,3628245⟩,
  ⟨3331518,3628190⟩,
  ⟨3331458,3628136⟩,
  ⟨3331398,3628082⟩,
  ⟨3331338,3628027⟩,
  ⟨3331278,3627973⟩,
  ⟨3331219,3627918⟩,
  ⟨3331159,3627864⟩,
  ⟨3331099,3627809⟩,
  ⟨3331039,3627755⟩,
  ⟨3330980,3627700⟩,
  ⟨3330920,3627646⟩,
  ⟨3330860,3627592⟩,
  ⟨3330800,3627537⟩,
  ⟨3330741,3627483⟩,
  ⟨3330681,3627428⟩,
  ⟨3330621,3627374⟩,
  ⟨3330561,3627319⟩,
  ⟨3330502,3627265⟩,
  ⟨3330442,3627211⟩,
  ⟨3330382,3627156⟩,
  ⟨3330322,3627102⟩,
  ⟨3330263,3627048⟩,
  ⟨3330203,3626993⟩,
  ⟨3330143,3626939⟩
]

theorem screenA114500Block09472_09504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09472 screenA114500Boundary09504 screenA114500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9472 screenA114500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09504_09536 : List CellEndpoint := [
  ⟨3330084,3626884⟩,
  ⟨3330024,3626830⟩,
  ⟨3329964,3626776⟩,
  ⟨3329904,3626721⟩,
  ⟨3329845,3626667⟩,
  ⟨3329785,3626613⟩,
  ⟨3329725,3626558⟩,
  ⟨3329666,3626504⟩,
  ⟨3329606,3626450⟩,
  ⟨3329546,3626395⟩,
  ⟨3329487,3626341⟩,
  ⟨3329427,3626287⟩,
  ⟨3329368,3626232⟩,
  ⟨3329308,3626178⟩,
  ⟨3329248,3626124⟩,
  ⟨3329189,3626070⟩,
  ⟨3329129,3626015⟩,
  ⟨3329069,3625961⟩,
  ⟨3329010,3625907⟩,
  ⟨3328950,3625852⟩,
  ⟨3328891,3625798⟩,
  ⟨3328831,3625744⟩,
  ⟨3328771,3625690⟩,
  ⟨3328712,3625635⟩,
  ⟨3328652,3625581⟩,
  ⟨3328593,3625527⟩,
  ⟨3328533,3625473⟩,
  ⟨3328474,3625419⟩,
  ⟨3328414,3625364⟩,
  ⟨3328354,3625310⟩,
  ⟨3328295,3625256⟩,
  ⟨3328235,3625202⟩
]

theorem screenA114500Block09504_09536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09504 screenA114500Boundary09536 screenA114500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9504 screenA114500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09536_09568 : List CellEndpoint := [
  ⟨3328176,3625147⟩,
  ⟨3328116,3625093⟩,
  ⟨3328057,3625039⟩,
  ⟨3327997,3624985⟩,
  ⟨3327938,3624931⟩,
  ⟨3327878,3624877⟩,
  ⟨3327819,3624822⟩,
  ⟨3327759,3624768⟩,
  ⟨3327700,3624714⟩,
  ⟨3327640,3624660⟩,
  ⟨3327581,3624606⟩,
  ⟨3327521,3624552⟩,
  ⟨3327462,3624497⟩,
  ⟨3327402,3624443⟩,
  ⟨3327343,3624389⟩,
  ⟨3327283,3624335⟩,
  ⟨3327224,3624281⟩,
  ⟨3327164,3624227⟩,
  ⟨3327105,3624173⟩,
  ⟨3327045,3624119⟩,
  ⟨3326986,3624064⟩,
  ⟨3326927,3624010⟩,
  ⟨3326867,3623956⟩,
  ⟨3326808,3623902⟩,
  ⟨3326748,3623848⟩,
  ⟨3326689,3623794⟩,
  ⟨3326629,3623740⟩,
  ⟨3326570,3623686⟩,
  ⟨3326511,3623632⟩,
  ⟨3326451,3623578⟩,
  ⟨3326392,3623524⟩,
  ⟨3326333,3623470⟩
]

theorem screenA114500Block09536_09568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09536 screenA114500Boundary09568 screenA114500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9536 screenA114500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09568_09600 : List CellEndpoint := [
  ⟨3326273,3623416⟩,
  ⟨3326214,3623362⟩,
  ⟨3326154,3623308⟩,
  ⟨3326095,3623254⟩,
  ⟨3326036,3623199⟩,
  ⟨3325976,3623145⟩,
  ⟨3325917,3623091⟩,
  ⟨3325858,3623037⟩,
  ⟨3325798,3622983⟩,
  ⟨3325739,3622929⟩,
  ⟨3325680,3622875⟩,
  ⟨3325620,3622821⟩,
  ⟨3325561,3622767⟩,
  ⟨3325502,3622713⟩,
  ⟨3325442,3622660⟩,
  ⟨3325383,3622606⟩,
  ⟨3325324,3622552⟩,
  ⟨3325264,3622498⟩,
  ⟨3325205,3622444⟩,
  ⟨3325146,3622390⟩,
  ⟨3325087,3622336⟩,
  ⟨3325027,3622282⟩,
  ⟨3324968,3622228⟩,
  ⟨3324909,3622174⟩,
  ⟨3324849,3622120⟩,
  ⟨3324790,3622066⟩,
  ⟨3324731,3622012⟩,
  ⟨3324672,3621958⟩,
  ⟨3324612,3621904⟩,
  ⟨3324553,3621850⟩,
  ⟨3324494,3621797⟩,
  ⟨3324435,3621743⟩
]

theorem screenA114500Block09568_09600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09568 screenA114500Boundary09600 screenA114500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9568 screenA114500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09600_09632 : List CellEndpoint := [
  ⟨3324375,3621689⟩,
  ⟨3324316,3621635⟩,
  ⟨3324257,3621581⟩,
  ⟨3324198,3621527⟩,
  ⟨3324139,3621473⟩,
  ⟨3324079,3621419⟩,
  ⟨3324020,3621366⟩,
  ⟨3323961,3621312⟩,
  ⟨3323902,3621258⟩,
  ⟨3323843,3621204⟩,
  ⟨3323783,3621150⟩,
  ⟨3323724,3621096⟩,
  ⟨3323665,3621043⟩,
  ⟨3323606,3620989⟩,
  ⟨3323547,3620935⟩,
  ⟨3323488,3620881⟩,
  ⟨3323429,3620827⟩,
  ⟨3323369,3620773⟩,
  ⟨3323310,3620720⟩,
  ⟨3323251,3620666⟩,
  ⟨3323192,3620612⟩,
  ⟨3323133,3620558⟩,
  ⟨3323074,3620505⟩,
  ⟨3323015,3620451⟩,
  ⟨3322955,3620397⟩,
  ⟨3322896,3620343⟩,
  ⟨3322837,3620289⟩,
  ⟨3322778,3620236⟩,
  ⟨3322719,3620182⟩,
  ⟨3322660,3620128⟩,
  ⟨3322601,3620074⟩,
  ⟨3322542,3620021⟩
]

theorem screenA114500Block09600_09632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09600 screenA114500Boundary09632 screenA114500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9600 screenA114500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09632_09664 : List CellEndpoint := [
  ⟨3322483,3619967⟩,
  ⟨3322424,3619913⟩,
  ⟨3322365,3619860⟩,
  ⟨3322306,3619806⟩,
  ⟨3322246,3619752⟩,
  ⟨3322187,3619698⟩,
  ⟨3322128,3619645⟩,
  ⟨3322069,3619591⟩,
  ⟨3322010,3619537⟩,
  ⟨3321951,3619484⟩,
  ⟨3321892,3619430⟩,
  ⟨3321833,3619376⟩,
  ⟨3321774,3619323⟩,
  ⟨3321715,3619269⟩,
  ⟨3321656,3619215⟩,
  ⟨3321597,3619162⟩,
  ⟨3321538,3619108⟩,
  ⟨3321479,3619054⟩,
  ⟨3321420,3619001⟩,
  ⟨3321361,3618947⟩,
  ⟨3321302,3618893⟩,
  ⟨3321243,3618840⟩,
  ⟨3321184,3618786⟩,
  ⟨3321125,3618733⟩,
  ⟨3321066,3618679⟩,
  ⟨3321007,3618625⟩,
  ⟨3320948,3618572⟩,
  ⟨3320889,3618518⟩,
  ⟨3320831,3618465⟩,
  ⟨3320772,3618411⟩,
  ⟨3320713,3618357⟩,
  ⟨3320654,3618304⟩
]

theorem screenA114500Block09632_09664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09632 screenA114500Boundary09664 screenA114500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9632 screenA114500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09664_09696 : List CellEndpoint := [
  ⟨3320595,3618250⟩,
  ⟨3320536,3618197⟩,
  ⟨3320477,3618143⟩,
  ⟨3320418,3618090⟩,
  ⟨3320359,3618036⟩,
  ⟨3320300,3617982⟩,
  ⟨3320241,3617929⟩,
  ⟨3320183,3617875⟩,
  ⟨3320124,3617822⟩,
  ⟨3320065,3617768⟩,
  ⟨3320006,3617715⟩,
  ⟨3319947,3617661⟩,
  ⟨3319888,3617608⟩,
  ⟨3319829,3617554⟩,
  ⟨3319770,3617501⟩,
  ⟨3319712,3617447⟩,
  ⟨3319653,3617394⟩,
  ⟨3319594,3617340⟩,
  ⟨3319535,3617287⟩,
  ⟨3319476,3617233⟩,
  ⟨3319417,3617180⟩,
  ⟨3319359,3617126⟩,
  ⟨3319300,3617073⟩,
  ⟨3319241,3617019⟩,
  ⟨3319182,3616966⟩,
  ⟨3319123,3616912⟩,
  ⟨3319065,3616859⟩,
  ⟨3319006,3616806⟩,
  ⟨3318947,3616752⟩,
  ⟨3318888,3616699⟩,
  ⟨3318829,3616645⟩,
  ⟨3318771,3616592⟩
]

theorem screenA114500Block09664_09696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09664 screenA114500Boundary09696 screenA114500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9664 screenA114500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09696_09728 : List CellEndpoint := [
  ⟨3318712,3616538⟩,
  ⟨3318653,3616485⟩,
  ⟨3318594,3616432⟩,
  ⟨3318536,3616378⟩,
  ⟨3318477,3616325⟩,
  ⟨3318418,3616271⟩,
  ⟨3318359,3616218⟩,
  ⟨3318301,3616165⟩,
  ⟨3318242,3616111⟩,
  ⟨3318183,3616058⟩,
  ⟨3318125,3616004⟩,
  ⟨3318066,3615951⟩,
  ⟨3318007,3615898⟩,
  ⟨3317948,3615844⟩,
  ⟨3317890,3615791⟩,
  ⟨3317831,3615738⟩,
  ⟨3317772,3615684⟩,
  ⟨3317714,3615631⟩,
  ⟨3317655,3615578⟩,
  ⟨3317596,3615524⟩,
  ⟨3317538,3615471⟩,
  ⟨3317479,3615418⟩,
  ⟨3317420,3615364⟩,
  ⟨3317362,3615311⟩,
  ⟨3317303,3615258⟩,
  ⟨3317244,3615204⟩,
  ⟨3317186,3615151⟩,
  ⟨3317127,3615098⟩,
  ⟨3317068,3615045⟩,
  ⟨3317010,3614991⟩,
  ⟨3316951,3614938⟩,
  ⟨3316893,3614885⟩
]

theorem screenA114500Block09696_09728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09696 screenA114500Boundary09728 screenA114500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9696 screenA114500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09216_09280 : List CellEndpoint := screenA114500Rows09216_09248++screenA114500Rows09248_09280
theorem screenA114500Block09216_09280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary09280 screenA114500Rows09216_09280 :=
  screenA114500Block09216_09248.append screenA114500Block09248_09280

def screenA114500Rows09280_09344 : List CellEndpoint := screenA114500Rows09280_09312++screenA114500Rows09312_09344
theorem screenA114500Block09280_09344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09280 screenA114500Boundary09344 screenA114500Rows09280_09344 :=
  screenA114500Block09280_09312.append screenA114500Block09312_09344

def screenA114500Rows09216_09344 : List CellEndpoint := screenA114500Rows09216_09280++screenA114500Rows09280_09344
theorem screenA114500Block09216_09344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary09344 screenA114500Rows09216_09344 :=
  screenA114500Block09216_09280.append screenA114500Block09280_09344

def screenA114500Rows09344_09408 : List CellEndpoint := screenA114500Rows09344_09376++screenA114500Rows09376_09408
theorem screenA114500Block09344_09408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09344 screenA114500Boundary09408 screenA114500Rows09344_09408 :=
  screenA114500Block09344_09376.append screenA114500Block09376_09408

def screenA114500Rows09408_09472 : List CellEndpoint := screenA114500Rows09408_09440++screenA114500Rows09440_09472
theorem screenA114500Block09408_09472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09408 screenA114500Boundary09472 screenA114500Rows09408_09472 :=
  screenA114500Block09408_09440.append screenA114500Block09440_09472

def screenA114500Rows09344_09472 : List CellEndpoint := screenA114500Rows09344_09408++screenA114500Rows09408_09472
theorem screenA114500Block09344_09472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09344 screenA114500Boundary09472 screenA114500Rows09344_09472 :=
  screenA114500Block09344_09408.append screenA114500Block09408_09472

def screenA114500Rows09216_09472 : List CellEndpoint := screenA114500Rows09216_09344++screenA114500Rows09344_09472
theorem screenA114500Block09216_09472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary09472 screenA114500Rows09216_09472 :=
  screenA114500Block09216_09344.append screenA114500Block09344_09472

def screenA114500Rows09472_09536 : List CellEndpoint := screenA114500Rows09472_09504++screenA114500Rows09504_09536
theorem screenA114500Block09472_09536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09472 screenA114500Boundary09536 screenA114500Rows09472_09536 :=
  screenA114500Block09472_09504.append screenA114500Block09504_09536

def screenA114500Rows09536_09600 : List CellEndpoint := screenA114500Rows09536_09568++screenA114500Rows09568_09600
theorem screenA114500Block09536_09600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09536 screenA114500Boundary09600 screenA114500Rows09536_09600 :=
  screenA114500Block09536_09568.append screenA114500Block09568_09600

def screenA114500Rows09472_09600 : List CellEndpoint := screenA114500Rows09472_09536++screenA114500Rows09536_09600
theorem screenA114500Block09472_09600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09472 screenA114500Boundary09600 screenA114500Rows09472_09600 :=
  screenA114500Block09472_09536.append screenA114500Block09536_09600

def screenA114500Rows09600_09664 : List CellEndpoint := screenA114500Rows09600_09632++screenA114500Rows09632_09664
theorem screenA114500Block09600_09664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09600 screenA114500Boundary09664 screenA114500Rows09600_09664 :=
  screenA114500Block09600_09632.append screenA114500Block09632_09664

def screenA114500Rows09664_09728 : List CellEndpoint := screenA114500Rows09664_09696++screenA114500Rows09696_09728
theorem screenA114500Block09664_09728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09664 screenA114500Boundary09728 screenA114500Rows09664_09728 :=
  screenA114500Block09664_09696.append screenA114500Block09696_09728

def screenA114500Rows09600_09728 : List CellEndpoint := screenA114500Rows09600_09664++screenA114500Rows09664_09728
theorem screenA114500Block09600_09728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09600 screenA114500Boundary09728 screenA114500Rows09600_09728 :=
  screenA114500Block09600_09664.append screenA114500Block09664_09728

def screenA114500Rows09472_09728 : List CellEndpoint := screenA114500Rows09472_09600++screenA114500Rows09600_09728
theorem screenA114500Block09472_09728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09472 screenA114500Boundary09728 screenA114500Rows09472_09728 :=
  screenA114500Block09472_09600.append screenA114500Block09600_09728

def screenA114500Rows09216_09728 : List CellEndpoint := screenA114500Rows09216_09472++screenA114500Rows09472_09728
theorem screenA114500Block09216_09728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary09728 screenA114500Rows09216_09728 :=
  screenA114500Block09216_09472.append screenA114500Block09472_09728

end V8.RealModel.ScreenGrid
