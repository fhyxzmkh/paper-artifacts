import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows09216_09248 : List CellEndpoint := [
  ⟨3797906,4062869⟩,
  ⟨3797852,4062818⟩,
  ⟨3797797,4062768⟩,
  ⟨3797743,4062717⟩,
  ⟨3797689,4062666⟩,
  ⟨3797634,4062616⟩,
  ⟨3797580,4062565⟩,
  ⟨3797526,4062515⟩,
  ⟨3797472,4062464⟩,
  ⟨3797417,4062413⟩,
  ⟨3797363,4062363⟩,
  ⟨3797309,4062312⟩,
  ⟨3797254,4062262⟩,
  ⟨3797200,4062211⟩,
  ⟨3797146,4062161⟩,
  ⟨3797092,4062110⟩,
  ⟨3797037,4062059⟩,
  ⟨3796983,4062009⟩,
  ⟨3796929,4061958⟩,
  ⟨3796875,4061908⟩,
  ⟨3796820,4061857⟩,
  ⟨3796766,4061807⟩,
  ⟨3796712,4061756⟩,
  ⟨3796658,4061706⟩,
  ⟨3796604,4061655⟩,
  ⟨3796549,4061605⟩,
  ⟨3796495,4061554⟩,
  ⟨3796441,4061504⟩,
  ⟨3796387,4061453⟩,
  ⟨3796333,4061403⟩,
  ⟨3796278,4061352⟩,
  ⟨3796224,4061302⟩
]

theorem screenB577900Block09216_09248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary09248 screenB577900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9216 screenB577900Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09248_09280 : List CellEndpoint := [
  ⟨3796170,4061251⟩,
  ⟨3796116,4061201⟩,
  ⟨3796062,4061150⟩,
  ⟨3796008,4061100⟩,
  ⟨3795953,4061049⟩,
  ⟨3795899,4060999⟩,
  ⟨3795845,4060948⟩,
  ⟨3795791,4060898⟩,
  ⟨3795737,4060847⟩,
  ⟨3795683,4060797⟩,
  ⟨3795629,4060747⟩,
  ⟨3795575,4060696⟩,
  ⟨3795520,4060646⟩,
  ⟨3795466,4060595⟩,
  ⟨3795412,4060545⟩,
  ⟨3795358,4060494⟩,
  ⟨3795304,4060444⟩,
  ⟨3795250,4060394⟩,
  ⟨3795196,4060343⟩,
  ⟨3795142,4060293⟩,
  ⟨3795088,4060242⟩,
  ⟨3795034,4060192⟩,
  ⟨3794980,4060142⟩,
  ⟨3794926,4060091⟩,
  ⟨3794872,4060041⟩,
  ⟨3794817,4059991⟩,
  ⟨3794763,4059940⟩,
  ⟨3794709,4059890⟩,
  ⟨3794655,4059840⟩,
  ⟨3794601,4059789⟩,
  ⟨3794547,4059739⟩,
  ⟨3794493,4059689⟩
]

theorem screenB577900Block09248_09280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09248 screenB577900Boundary09280 screenB577900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9248 screenB577900Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09280_09312 : List CellEndpoint := [
  ⟨3794439,4059638⟩,
  ⟨3794385,4059588⟩,
  ⟨3794331,4059538⟩,
  ⟨3794277,4059487⟩,
  ⟨3794223,4059437⟩,
  ⟨3794169,4059387⟩,
  ⟨3794115,4059336⟩,
  ⟨3794061,4059286⟩,
  ⟨3794007,4059236⟩,
  ⟨3793953,4059185⟩,
  ⟨3793899,4059135⟩,
  ⟨3793845,4059085⟩,
  ⟨3793791,4059035⟩,
  ⟨3793737,4058984⟩,
  ⟨3793683,4058934⟩,
  ⟨3793629,4058884⟩,
  ⟨3793576,4058834⟩,
  ⟨3793522,4058783⟩,
  ⟨3793468,4058733⟩,
  ⟨3793414,4058683⟩,
  ⟨3793360,4058633⟩,
  ⟨3793306,4058582⟩,
  ⟨3793252,4058532⟩,
  ⟨3793198,4058482⟩,
  ⟨3793144,4058432⟩,
  ⟨3793090,4058382⟩,
  ⟨3793036,4058331⟩,
  ⟨3792983,4058281⟩,
  ⟨3792929,4058231⟩,
  ⟨3792875,4058181⟩,
  ⟨3792821,4058131⟩,
  ⟨3792767,4058080⟩
]

theorem screenB577900Block09280_09312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09280 screenB577900Boundary09312 screenB577900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9280 screenB577900Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09312_09344 : List CellEndpoint := [
  ⟨3792713,4058030⟩,
  ⟨3792659,4057980⟩,
  ⟨3792606,4057930⟩,
  ⟨3792552,4057880⟩,
  ⟨3792498,4057830⟩,
  ⟨3792444,4057779⟩,
  ⟨3792390,4057729⟩,
  ⟨3792336,4057679⟩,
  ⟨3792283,4057629⟩,
  ⟨3792229,4057579⟩,
  ⟨3792175,4057529⟩,
  ⟨3792121,4057479⟩,
  ⟨3792067,4057429⟩,
  ⟨3792013,4057378⟩,
  ⟨3791960,4057328⟩,
  ⟨3791906,4057278⟩,
  ⟨3791852,4057228⟩,
  ⟨3791798,4057178⟩,
  ⟨3791745,4057128⟩,
  ⟨3791691,4057078⟩,
  ⟨3791637,4057028⟩,
  ⟨3791583,4056978⟩,
  ⟨3791529,4056928⟩,
  ⟨3791476,4056878⟩,
  ⟨3791422,4056828⟩,
  ⟨3791368,4056778⟩,
  ⟨3791315,4056727⟩,
  ⟨3791261,4056677⟩,
  ⟨3791207,4056627⟩,
  ⟨3791153,4056577⟩,
  ⟨3791100,4056527⟩,
  ⟨3791046,4056477⟩
]

theorem screenB577900Block09312_09344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09312 screenB577900Boundary09344 screenB577900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9312 screenB577900Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09344_09376 : List CellEndpoint := [
  ⟨3790992,4056427⟩,
  ⟨3790938,4056377⟩,
  ⟨3790885,4056327⟩,
  ⟨3790831,4056277⟩,
  ⟨3790777,4056227⟩,
  ⟨3790724,4056177⟩,
  ⟨3790670,4056127⟩,
  ⟨3790616,4056077⟩,
  ⟨3790563,4056027⟩,
  ⟨3790509,4055977⟩,
  ⟨3790455,4055927⟩,
  ⟨3790402,4055877⟩,
  ⟨3790348,4055827⟩,
  ⟨3790294,4055777⟩,
  ⟨3790241,4055728⟩,
  ⟨3790187,4055678⟩,
  ⟨3790134,4055628⟩,
  ⟨3790080,4055578⟩,
  ⟨3790026,4055528⟩,
  ⟨3789973,4055478⟩,
  ⟨3789919,4055428⟩,
  ⟨3789865,4055378⟩,
  ⟨3789812,4055328⟩,
  ⟨3789758,4055278⟩,
  ⟨3789705,4055228⟩,
  ⟨3789651,4055178⟩,
  ⟨3789597,4055128⟩,
  ⟨3789544,4055079⟩,
  ⟨3789490,4055029⟩,
  ⟨3789437,4054979⟩,
  ⟨3789383,4054929⟩,
  ⟨3789330,4054879⟩
]

theorem screenB577900Block09344_09376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09344 screenB577900Boundary09376 screenB577900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9344 screenB577900Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09376_09408 : List CellEndpoint := [
  ⟨3789276,4054829⟩,
  ⟨3789223,4054779⟩,
  ⟨3789169,4054729⟩,
  ⟨3789115,4054680⟩,
  ⟨3789062,4054630⟩,
  ⟨3789008,4054580⟩,
  ⟨3788955,4054530⟩,
  ⟨3788901,4054480⟩,
  ⟨3788848,4054430⟩,
  ⟨3788794,4054381⟩,
  ⟨3788741,4054331⟩,
  ⟨3788687,4054281⟩,
  ⟨3788634,4054231⟩,
  ⟨3788580,4054181⟩,
  ⟨3788527,4054132⟩,
  ⟨3788473,4054082⟩,
  ⟨3788420,4054032⟩,
  ⟨3788366,4053982⟩,
  ⟨3788313,4053932⟩,
  ⟨3788259,4053883⟩,
  ⟨3788206,4053833⟩,
  ⟨3788153,4053783⟩,
  ⟨3788099,4053733⟩,
  ⟨3788046,4053684⟩,
  ⟨3787992,4053634⟩,
  ⟨3787939,4053584⟩,
  ⟨3787885,4053534⟩,
  ⟨3787832,4053485⟩,
  ⟨3787778,4053435⟩,
  ⟨3787725,4053385⟩,
  ⟨3787672,4053335⟩,
  ⟨3787618,4053286⟩
]

theorem screenB577900Block09376_09408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09376 screenB577900Boundary09408 screenB577900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9376 screenB577900Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09408_09440 : List CellEndpoint := [
  ⟨3787565,4053236⟩,
  ⟨3787511,4053186⟩,
  ⟨3787458,4053137⟩,
  ⟨3787405,4053087⟩,
  ⟨3787351,4053037⟩,
  ⟨3787298,4052988⟩,
  ⟨3787244,4052938⟩,
  ⟨3787191,4052888⟩,
  ⟨3787138,4052838⟩,
  ⟨3787084,4052789⟩,
  ⟨3787031,4052739⟩,
  ⟨3786978,4052689⟩,
  ⟨3786924,4052640⟩,
  ⟨3786871,4052590⟩,
  ⟨3786818,4052541⟩,
  ⟨3786764,4052491⟩,
  ⟨3786711,4052441⟩,
  ⟨3786658,4052392⟩,
  ⟨3786604,4052342⟩,
  ⟨3786551,4052292⟩,
  ⟨3786498,4052243⟩,
  ⟨3786444,4052193⟩,
  ⟨3786391,4052144⟩,
  ⟨3786338,4052094⟩,
  ⟨3786284,4052044⟩,
  ⟨3786231,4051995⟩,
  ⟨3786178,4051945⟩,
  ⟨3786125,4051896⟩,
  ⟨3786071,4051846⟩,
  ⟨3786018,4051796⟩,
  ⟨3785965,4051747⟩,
  ⟨3785912,4051697⟩
]

theorem screenB577900Block09408_09440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09408 screenB577900Boundary09440 screenB577900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9408 screenB577900Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09440_09472 : List CellEndpoint := [
  ⟨3785858,4051648⟩,
  ⟨3785805,4051598⟩,
  ⟨3785752,4051549⟩,
  ⟨3785699,4051499⟩,
  ⟨3785645,4051449⟩,
  ⟨3785592,4051400⟩,
  ⟨3785539,4051350⟩,
  ⟨3785486,4051301⟩,
  ⟨3785432,4051251⟩,
  ⟨3785379,4051202⟩,
  ⟨3785326,4051152⟩,
  ⟨3785273,4051103⟩,
  ⟨3785220,4051053⟩,
  ⟨3785166,4051004⟩,
  ⟨3785113,4050954⟩,
  ⟨3785060,4050905⟩,
  ⟨3785007,4050855⟩,
  ⟨3784954,4050806⟩,
  ⟨3784901,4050756⟩,
  ⟨3784847,4050707⟩,
  ⟨3784794,4050657⟩,
  ⟨3784741,4050608⟩,
  ⟨3784688,4050558⟩,
  ⟨3784635,4050509⟩,
  ⟨3784582,4050460⟩,
  ⟨3784529,4050410⟩,
  ⟨3784475,4050361⟩,
  ⟨3784422,4050311⟩,
  ⟨3784369,4050262⟩,
  ⟨3784316,4050212⟩,
  ⟨3784263,4050163⟩,
  ⟨3784210,4050114⟩
]

theorem screenB577900Block09440_09472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09440 screenB577900Boundary09472 screenB577900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9440 screenB577900Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09472_09504 : List CellEndpoint := [
  ⟨3784157,4050064⟩,
  ⟨3784104,4050015⟩,
  ⟨3784051,4049965⟩,
  ⟨3783997,4049916⟩,
  ⟨3783944,4049867⟩,
  ⟨3783891,4049817⟩,
  ⟨3783838,4049768⟩,
  ⟨3783785,4049718⟩,
  ⟨3783732,4049669⟩,
  ⟨3783679,4049620⟩,
  ⟨3783626,4049570⟩,
  ⟨3783573,4049521⟩,
  ⟨3783520,4049472⟩,
  ⟨3783467,4049422⟩,
  ⟨3783414,4049373⟩,
  ⟨3783361,4049323⟩,
  ⟨3783308,4049274⟩,
  ⟨3783255,4049225⟩,
  ⟨3783202,4049175⟩,
  ⟨3783149,4049126⟩,
  ⟨3783096,4049077⟩,
  ⟨3783043,4049028⟩,
  ⟨3782990,4048978⟩,
  ⟨3782937,4048929⟩,
  ⟨3782884,4048880⟩,
  ⟨3782831,4048830⟩,
  ⟨3782778,4048781⟩,
  ⟨3782725,4048732⟩,
  ⟨3782672,4048682⟩,
  ⟨3782619,4048633⟩,
  ⟨3782566,4048584⟩,
  ⟨3782513,4048535⟩
]

theorem screenB577900Block09472_09504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09472 screenB577900Boundary09504 screenB577900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9472 screenB577900Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09504_09536 : List CellEndpoint := [
  ⟨3782460,4048485⟩,
  ⟨3782407,4048436⟩,
  ⟨3782354,4048387⟩,
  ⟨3782301,4048338⟩,
  ⟨3782248,4048288⟩,
  ⟨3782195,4048239⟩,
  ⟨3782142,4048190⟩,
  ⟨3782089,4048141⟩,
  ⟨3782036,4048091⟩,
  ⟨3781983,4048042⟩,
  ⟨3781931,4047993⟩,
  ⟨3781878,4047944⟩,
  ⟨3781825,4047895⟩,
  ⟨3781772,4047845⟩,
  ⟨3781719,4047796⟩,
  ⟨3781666,4047747⟩,
  ⟨3781613,4047698⟩,
  ⟨3781560,4047649⟩,
  ⟨3781507,4047599⟩,
  ⟨3781455,4047550⟩,
  ⟨3781402,4047501⟩,
  ⟨3781349,4047452⟩,
  ⟨3781296,4047403⟩,
  ⟨3781243,4047354⟩,
  ⟨3781190,4047304⟩,
  ⟨3781137,4047255⟩,
  ⟨3781085,4047206⟩,
  ⟨3781032,4047157⟩,
  ⟨3780979,4047108⟩,
  ⟨3780926,4047059⟩,
  ⟨3780873,4047010⟩,
  ⟨3780821,4046960⟩
]

theorem screenB577900Block09504_09536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09504 screenB577900Boundary09536 screenB577900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9504 screenB577900Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09536_09568 : List CellEndpoint := [
  ⟨3780768,4046911⟩,
  ⟨3780715,4046862⟩,
  ⟨3780662,4046813⟩,
  ⟨3780609,4046764⟩,
  ⟨3780557,4046715⟩,
  ⟨3780504,4046666⟩,
  ⟨3780451,4046617⟩,
  ⟨3780398,4046568⟩,
  ⟨3780345,4046519⟩,
  ⟨3780293,4046470⟩,
  ⟨3780240,4046420⟩,
  ⟨3780187,4046371⟩,
  ⟨3780134,4046322⟩,
  ⟨3780082,4046273⟩,
  ⟨3780029,4046224⟩,
  ⟨3779976,4046175⟩,
  ⟨3779923,4046126⟩,
  ⟨3779871,4046077⟩,
  ⟨3779818,4046028⟩,
  ⟨3779765,4045979⟩,
  ⟨3779713,4045930⟩,
  ⟨3779660,4045881⟩,
  ⟨3779607,4045832⟩,
  ⟨3779554,4045783⟩,
  ⟨3779502,4045734⟩,
  ⟨3779449,4045685⟩,
  ⟨3779396,4045636⟩,
  ⟨3779344,4045587⟩,
  ⟨3779291,4045538⟩,
  ⟨3779238,4045489⟩,
  ⟨3779186,4045440⟩,
  ⟨3779133,4045391⟩
]

theorem screenB577900Block09536_09568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09536 screenB577900Boundary09568 screenB577900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9536 screenB577900Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09568_09600 : List CellEndpoint := [
  ⟨3779080,4045342⟩,
  ⟨3779028,4045293⟩,
  ⟨3778975,4045244⟩,
  ⟨3778922,4045195⟩,
  ⟨3778870,4045146⟩,
  ⟨3778817,4045097⟩,
  ⟨3778764,4045048⟩,
  ⟨3778712,4044999⟩,
  ⟨3778659,4044951⟩,
  ⟨3778606,4044902⟩,
  ⟨3778554,4044853⟩,
  ⟨3778501,4044804⟩,
  ⟨3778449,4044755⟩,
  ⟨3778396,4044706⟩,
  ⟨3778343,4044657⟩,
  ⟨3778291,4044608⟩,
  ⟨3778238,4044559⟩,
  ⟨3778186,4044510⟩,
  ⟨3778133,4044461⟩,
  ⟨3778081,4044413⟩,
  ⟨3778028,4044364⟩,
  ⟨3777975,4044315⟩,
  ⟨3777923,4044266⟩,
  ⟨3777870,4044217⟩,
  ⟨3777818,4044168⟩,
  ⟨3777765,4044119⟩,
  ⟨3777713,4044071⟩,
  ⟨3777660,4044022⟩,
  ⟨3777608,4043973⟩,
  ⟨3777555,4043924⟩,
  ⟨3777503,4043875⟩,
  ⟨3777450,4043826⟩
]

theorem screenB577900Block09568_09600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09568 screenB577900Boundary09600 screenB577900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9568 screenB577900Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09600_09632 : List CellEndpoint := [
  ⟨3777397,4043778⟩,
  ⟨3777345,4043729⟩,
  ⟨3777292,4043680⟩,
  ⟨3777240,4043631⟩,
  ⟨3777187,4043582⟩,
  ⟨3777135,4043533⟩,
  ⟨3777082,4043485⟩,
  ⟨3777030,4043436⟩,
  ⟨3776978,4043387⟩,
  ⟨3776925,4043338⟩,
  ⟨3776873,4043290⟩,
  ⟨3776820,4043241⟩,
  ⟨3776768,4043192⟩,
  ⟨3776715,4043143⟩,
  ⟨3776663,4043094⟩,
  ⟨3776610,4043046⟩,
  ⟨3776558,4042997⟩,
  ⟨3776505,4042948⟩,
  ⟨3776453,4042899⟩,
  ⟨3776401,4042851⟩,
  ⟨3776348,4042802⟩,
  ⟨3776296,4042753⟩,
  ⟨3776243,4042705⟩,
  ⟨3776191,4042656⟩,
  ⟨3776138,4042607⟩,
  ⟨3776086,4042558⟩,
  ⟨3776034,4042510⟩,
  ⟨3775981,4042461⟩,
  ⟨3775929,4042412⟩,
  ⟨3775877,4042364⟩,
  ⟨3775824,4042315⟩,
  ⟨3775772,4042266⟩
]

theorem screenB577900Block09600_09632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09600 screenB577900Boundary09632 screenB577900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9600 screenB577900Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09632_09664 : List CellEndpoint := [
  ⟨3775719,4042218⟩,
  ⟨3775667,4042169⟩,
  ⟨3775615,4042120⟩,
  ⟨3775562,4042072⟩,
  ⟨3775510,4042023⟩,
  ⟨3775458,4041974⟩,
  ⟨3775405,4041926⟩,
  ⟨3775353,4041877⟩,
  ⟨3775301,4041828⟩,
  ⟨3775248,4041780⟩,
  ⟨3775196,4041731⟩,
  ⟨3775144,4041682⟩,
  ⟨3775091,4041634⟩,
  ⟨3775039,4041585⟩,
  ⟨3774987,4041537⟩,
  ⟨3774934,4041488⟩,
  ⟨3774882,4041439⟩,
  ⟨3774830,4041391⟩,
  ⟨3774778,4041342⟩,
  ⟨3774725,4041294⟩,
  ⟨3774673,4041245⟩,
  ⟨3774621,4041196⟩,
  ⟨3774568,4041148⟩,
  ⟨3774516,4041099⟩,
  ⟨3774464,4041051⟩,
  ⟨3774412,4041002⟩,
  ⟨3774359,4040954⟩,
  ⟨3774307,4040905⟩,
  ⟨3774255,4040856⟩,
  ⟨3774203,4040808⟩,
  ⟨3774150,4040759⟩,
  ⟨3774098,4040711⟩
]

theorem screenB577900Block09632_09664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09632 screenB577900Boundary09664 screenB577900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9632 screenB577900Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09664_09696 : List CellEndpoint := [
  ⟨3774046,4040662⟩,
  ⟨3773994,4040614⟩,
  ⟨3773942,4040565⟩,
  ⟨3773889,4040517⟩,
  ⟨3773837,4040468⟩,
  ⟨3773785,4040420⟩,
  ⟨3773733,4040371⟩,
  ⟨3773680,4040323⟩,
  ⟨3773628,4040274⟩,
  ⟨3773576,4040226⟩,
  ⟨3773524,4040177⟩,
  ⟨3773472,4040129⟩,
  ⟨3773420,4040080⟩,
  ⟨3773367,4040032⟩,
  ⟨3773315,4039983⟩,
  ⟨3773263,4039935⟩,
  ⟨3773211,4039886⟩,
  ⟨3773159,4039838⟩,
  ⟨3773107,4039789⟩,
  ⟨3773054,4039741⟩,
  ⟨3773002,4039693⟩,
  ⟨3772950,4039644⟩,
  ⟨3772898,4039596⟩,
  ⟨3772846,4039547⟩,
  ⟨3772794,4039499⟩,
  ⟨3772742,4039450⟩,
  ⟨3772690,4039402⟩,
  ⟨3772637,4039354⟩,
  ⟨3772585,4039305⟩,
  ⟨3772533,4039257⟩,
  ⟨3772481,4039208⟩,
  ⟨3772429,4039160⟩
]

theorem screenB577900Block09664_09696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09664 screenB577900Boundary09696 screenB577900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9664 screenB577900Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09696_09728 : List CellEndpoint := [
  ⟨3772377,4039112⟩,
  ⟨3772325,4039063⟩,
  ⟨3772273,4039015⟩,
  ⟨3772221,4038966⟩,
  ⟨3772169,4038918⟩,
  ⟨3772117,4038870⟩,
  ⟨3772065,4038821⟩,
  ⟨3772012,4038773⟩,
  ⟨3771960,4038725⟩,
  ⟨3771908,4038676⟩,
  ⟨3771856,4038628⟩,
  ⟨3771804,4038580⟩,
  ⟨3771752,4038531⟩,
  ⟨3771700,4038483⟩,
  ⟨3771648,4038435⟩,
  ⟨3771596,4038386⟩,
  ⟨3771544,4038338⟩,
  ⟨3771492,4038290⟩,
  ⟨3771440,4038241⟩,
  ⟨3771388,4038193⟩,
  ⟨3771336,4038145⟩,
  ⟨3771284,4038096⟩,
  ⟨3771232,4038048⟩,
  ⟨3771180,4038000⟩,
  ⟨3771128,4037952⟩,
  ⟨3771076,4037903⟩,
  ⟨3771024,4037855⟩,
  ⟨3770972,4037807⟩,
  ⟨3770920,4037759⟩,
  ⟨3770868,4037710⟩,
  ⟨3770816,4037662⟩,
  ⟨3770764,4037614⟩
]

theorem screenB577900Block09696_09728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09696 screenB577900Boundary09728 screenB577900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9696 screenB577900Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09728_09760 : List CellEndpoint := [
  ⟨3770712,4037566⟩,
  ⟨3770661,4037517⟩,
  ⟨3770609,4037469⟩,
  ⟨3770557,4037421⟩,
  ⟨3770505,4037373⟩,
  ⟨3770453,4037324⟩,
  ⟨3770401,4037276⟩,
  ⟨3770349,4037228⟩,
  ⟨3770297,4037180⟩,
  ⟨3770245,4037131⟩,
  ⟨3770193,4037083⟩,
  ⟨3770141,4037035⟩,
  ⟨3770089,4036987⟩,
  ⟨3770038,4036939⟩,
  ⟨3769986,4036891⟩,
  ⟨3769934,4036842⟩,
  ⟨3769882,4036794⟩,
  ⟨3769830,4036746⟩,
  ⟨3769778,4036698⟩,
  ⟨3769726,4036650⟩,
  ⟨3769675,4036602⟩,
  ⟨3769623,4036553⟩,
  ⟨3769571,4036505⟩,
  ⟨3769519,4036457⟩,
  ⟨3769467,4036409⟩,
  ⟨3769415,4036361⟩,
  ⟨3769363,4036313⟩,
  ⟨3769312,4036265⟩,
  ⟨3769260,4036216⟩,
  ⟨3769208,4036168⟩,
  ⟨3769156,4036120⟩,
  ⟨3769104,4036072⟩
]

theorem screenB577900Block09728_09760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09728 screenB577900Boundary09760 screenB577900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9728 screenB577900Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09760_09792 : List CellEndpoint := [
  ⟨3769053,4036024⟩,
  ⟨3769001,4035976⟩,
  ⟨3768949,4035928⟩,
  ⟨3768897,4035880⟩,
  ⟨3768846,4035832⟩,
  ⟨3768794,4035783⟩,
  ⟨3768742,4035735⟩,
  ⟨3768690,4035687⟩,
  ⟨3768638,4035639⟩,
  ⟨3768587,4035591⟩,
  ⟨3768535,4035543⟩,
  ⟨3768483,4035495⟩,
  ⟨3768431,4035447⟩,
  ⟨3768380,4035399⟩,
  ⟨3768328,4035351⟩,
  ⟨3768276,4035303⟩,
  ⟨3768225,4035255⟩,
  ⟨3768173,4035207⟩,
  ⟨3768121,4035159⟩,
  ⟨3768069,4035111⟩,
  ⟨3768018,4035063⟩,
  ⟨3767966,4035015⟩,
  ⟨3767914,4034967⟩,
  ⟨3767863,4034919⟩,
  ⟨3767811,4034871⟩,
  ⟨3767759,4034823⟩,
  ⟨3767707,4034775⟩,
  ⟨3767656,4034727⟩,
  ⟨3767604,4034679⟩,
  ⟨3767552,4034631⟩,
  ⟨3767501,4034583⟩,
  ⟨3767449,4034535⟩
]

theorem screenB577900Block09760_09792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09760 screenB577900Boundary09792 screenB577900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9760 screenB577900Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09792_09824 : List CellEndpoint := [
  ⟨3767397,4034487⟩,
  ⟨3767346,4034439⟩,
  ⟨3767294,4034391⟩,
  ⟨3767242,4034343⟩,
  ⟨3767191,4034295⟩,
  ⟨3767139,4034247⟩,
  ⟨3767088,4034199⟩,
  ⟨3767036,4034151⟩,
  ⟨3766984,4034103⟩,
  ⟨3766933,4034055⟩,
  ⟨3766881,4034007⟩,
  ⟨3766829,4033960⟩,
  ⟨3766778,4033912⟩,
  ⟨3766726,4033864⟩,
  ⟨3766675,4033816⟩,
  ⟨3766623,4033768⟩,
  ⟨3766571,4033720⟩,
  ⟨3766520,4033672⟩,
  ⟨3766468,4033624⟩,
  ⟨3766417,4033576⟩,
  ⟨3766365,4033529⟩,
  ⟨3766313,4033481⟩,
  ⟨3766262,4033433⟩,
  ⟨3766210,4033385⟩,
  ⟨3766159,4033337⟩,
  ⟨3766107,4033289⟩,
  ⟨3766056,4033241⟩,
  ⟨3766004,4033193⟩,
  ⟨3765953,4033146⟩,
  ⟨3765901,4033098⟩,
  ⟨3765849,4033050⟩,
  ⟨3765798,4033002⟩
]

theorem screenB577900Block09792_09824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09792 screenB577900Boundary09824 screenB577900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9792 screenB577900Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09824_09856 : List CellEndpoint := [
  ⟨3765746,4032954⟩,
  ⟨3765695,4032907⟩,
  ⟨3765643,4032859⟩,
  ⟨3765592,4032811⟩,
  ⟨3765540,4032763⟩,
  ⟨3765489,4032715⟩,
  ⟨3765437,4032667⟩,
  ⟨3765386,4032620⟩,
  ⟨3765334,4032572⟩,
  ⟨3765283,4032524⟩,
  ⟨3765231,4032476⟩,
  ⟨3765180,4032429⟩,
  ⟨3765128,4032381⟩,
  ⟨3765077,4032333⟩,
  ⟨3765025,4032285⟩,
  ⟨3764974,4032237⟩,
  ⟨3764922,4032190⟩,
  ⟨3764871,4032142⟩,
  ⟨3764820,4032094⟩,
  ⟨3764768,4032046⟩,
  ⟨3764717,4031999⟩,
  ⟨3764665,4031951⟩,
  ⟨3764614,4031903⟩,
  ⟨3764562,4031856⟩,
  ⟨3764511,4031808⟩,
  ⟨3764460,4031760⟩,
  ⟨3764408,4031712⟩,
  ⟨3764357,4031665⟩,
  ⟨3764305,4031617⟩,
  ⟨3764254,4031569⟩,
  ⟨3764202,4031522⟩,
  ⟨3764151,4031474⟩
]

theorem screenB577900Block09824_09856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09824 screenB577900Boundary09856 screenB577900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9824 screenB577900Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09856_09888 : List CellEndpoint := [
  ⟨3764100,4031426⟩,
  ⟨3764048,4031379⟩,
  ⟨3763997,4031331⟩,
  ⟨3763946,4031283⟩,
  ⟨3763894,4031236⟩,
  ⟨3763843,4031188⟩,
  ⟨3763791,4031140⟩,
  ⟨3763740,4031093⟩,
  ⟨3763689,4031045⟩,
  ⟨3763637,4030997⟩,
  ⟨3763586,4030950⟩,
  ⟨3763535,4030902⟩,
  ⟨3763483,4030854⟩,
  ⟨3763432,4030807⟩,
  ⟨3763381,4030759⟩,
  ⟨3763329,4030711⟩,
  ⟨3763278,4030664⟩,
  ⟨3763227,4030616⟩,
  ⟨3763176,4030569⟩,
  ⟨3763124,4030521⟩,
  ⟨3763073,4030473⟩,
  ⟨3763022,4030426⟩,
  ⟨3762970,4030378⟩,
  ⟨3762919,4030331⟩,
  ⟨3762868,4030283⟩,
  ⟨3762816,4030235⟩,
  ⟨3762765,4030188⟩,
  ⟨3762714,4030140⟩,
  ⟨3762663,4030093⟩,
  ⟨3762611,4030045⟩,
  ⟨3762560,4029998⟩,
  ⟨3762509,4029950⟩
]

theorem screenB577900Block09856_09888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09856 screenB577900Boundary09888 screenB577900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9856 screenB577900Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09888_09920 : List CellEndpoint := [
  ⟨3762458,4029903⟩,
  ⟨3762406,4029855⟩,
  ⟨3762355,4029807⟩,
  ⟨3762304,4029760⟩,
  ⟨3762253,4029712⟩,
  ⟨3762202,4029665⟩,
  ⟨3762150,4029617⟩,
  ⟨3762099,4029570⟩,
  ⟨3762048,4029522⟩,
  ⟨3761997,4029475⟩,
  ⟨3761946,4029427⟩,
  ⟨3761894,4029380⟩,
  ⟨3761843,4029332⟩,
  ⟨3761792,4029285⟩,
  ⟨3761741,4029237⟩,
  ⟨3761690,4029190⟩,
  ⟨3761638,4029142⟩,
  ⟨3761587,4029095⟩,
  ⟨3761536,4029047⟩,
  ⟨3761485,4029000⟩,
  ⟨3761434,4028953⟩,
  ⟨3761383,4028905⟩,
  ⟨3761331,4028858⟩,
  ⟨3761280,4028810⟩,
  ⟨3761229,4028763⟩,
  ⟨3761178,4028715⟩,
  ⟨3761127,4028668⟩,
  ⟨3761076,4028620⟩,
  ⟨3761025,4028573⟩,
  ⟨3760974,4028526⟩,
  ⟨3760922,4028478⟩,
  ⟨3760871,4028431⟩
]

theorem screenB577900Block09888_09920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09888 screenB577900Boundary09920 screenB577900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9888 screenB577900Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09920_09952 : List CellEndpoint := [
  ⟨3760820,4028383⟩,
  ⟨3760769,4028336⟩,
  ⟨3760718,4028288⟩,
  ⟨3760667,4028241⟩,
  ⟨3760616,4028194⟩,
  ⟨3760565,4028146⟩,
  ⟨3760514,4028099⟩,
  ⟨3760462,4028052⟩,
  ⟨3760411,4028004⟩,
  ⟨3760360,4027957⟩,
  ⟨3760309,4027909⟩,
  ⟨3760258,4027862⟩,
  ⟨3760207,4027815⟩,
  ⟨3760156,4027767⟩,
  ⟨3760105,4027720⟩,
  ⟨3760054,4027673⟩,
  ⟨3760003,4027625⟩,
  ⟨3759952,4027578⟩,
  ⟨3759901,4027531⟩,
  ⟨3759850,4027483⟩,
  ⟨3759799,4027436⟩,
  ⟨3759748,4027389⟩,
  ⟨3759697,4027341⟩,
  ⟨3759646,4027294⟩,
  ⟨3759595,4027247⟩,
  ⟨3759543,4027199⟩,
  ⟨3759492,4027152⟩,
  ⟨3759441,4027105⟩,
  ⟨3759390,4027058⟩,
  ⟨3759339,4027010⟩,
  ⟨3759288,4026963⟩,
  ⟨3759237,4026916⟩
]

theorem screenB577900Block09920_09952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09920 screenB577900Boundary09952 screenB577900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9920 screenB577900Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09952_09984 : List CellEndpoint := [
  ⟨3759187,4026868⟩,
  ⟨3759136,4026821⟩,
  ⟨3759085,4026774⟩,
  ⟨3759034,4026727⟩,
  ⟨3758983,4026679⟩,
  ⟨3758932,4026632⟩,
  ⟨3758881,4026585⟩,
  ⟨3758830,4026538⟩,
  ⟨3758779,4026490⟩,
  ⟨3758728,4026443⟩,
  ⟨3758677,4026396⟩,
  ⟨3758626,4026349⟩,
  ⟨3758575,4026301⟩,
  ⟨3758524,4026254⟩,
  ⟨3758473,4026207⟩,
  ⟨3758422,4026160⟩,
  ⟨3758371,4026113⟩,
  ⟨3758320,4026065⟩,
  ⟨3758270,4026018⟩,
  ⟨3758219,4025971⟩,
  ⟨3758168,4025924⟩,
  ⟨3758117,4025877⟩,
  ⟨3758066,4025829⟩,
  ⟨3758015,4025782⟩,
  ⟨3757964,4025735⟩,
  ⟨3757913,4025688⟩,
  ⟨3757862,4025641⟩,
  ⟨3757812,4025594⟩,
  ⟨3757761,4025546⟩,
  ⟨3757710,4025499⟩,
  ⟨3757659,4025452⟩,
  ⟨3757608,4025405⟩
]

theorem screenB577900Block09952_09984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09952 screenB577900Boundary09984 screenB577900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9952 screenB577900Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09984_10016 : List CellEndpoint := [
  ⟨3757557,4025358⟩,
  ⟨3757507,4025311⟩,
  ⟨3757456,4025264⟩,
  ⟨3757405,4025216⟩,
  ⟨3757354,4025169⟩,
  ⟨3757303,4025122⟩,
  ⟨3757252,4025075⟩,
  ⟨3757202,4025028⟩,
  ⟨3757151,4024981⟩,
  ⟨3757100,4024934⟩,
  ⟨3757049,4024887⟩,
  ⟨3756998,4024840⟩,
  ⟨3756948,4024793⟩,
  ⟨3756897,4024745⟩,
  ⟨3756846,4024698⟩,
  ⟨3756795,4024651⟩,
  ⟨3756744,4024604⟩,
  ⟨3756694,4024557⟩,
  ⟨3756643,4024510⟩,
  ⟨3756592,4024463⟩,
  ⟨3756541,4024416⟩,
  ⟨3756491,4024369⟩,
  ⟨3756440,4024322⟩,
  ⟨3756389,4024275⟩,
  ⟨3756338,4024228⟩,
  ⟨3756288,4024181⟩,
  ⟨3756237,4024134⟩,
  ⟨3756186,4024087⟩,
  ⟨3756136,4024040⟩,
  ⟨3756085,4023993⟩,
  ⟨3756034,4023946⟩,
  ⟨3755983,4023899⟩
]

theorem screenB577900Block09984_10016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09984 screenB577900Boundary10016 screenB577900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9984 screenB577900Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10016_10048 : List CellEndpoint := [
  ⟨3755933,4023852⟩,
  ⟨3755882,4023805⟩,
  ⟨3755831,4023758⟩,
  ⟨3755781,4023711⟩,
  ⟨3755730,4023664⟩,
  ⟨3755679,4023617⟩,
  ⟨3755629,4023570⟩,
  ⟨3755578,4023523⟩,
  ⟨3755527,4023476⟩,
  ⟨3755477,4023429⟩,
  ⟨3755426,4023382⟩,
  ⟨3755375,4023335⟩,
  ⟨3755325,4023288⟩,
  ⟨3755274,4023241⟩,
  ⟨3755223,4023194⟩,
  ⟨3755173,4023147⟩,
  ⟨3755122,4023100⟩,
  ⟨3755071,4023053⟩,
  ⟨3755021,4023006⟩,
  ⟨3754970,4022959⟩,
  ⟨3754919,4022912⟩,
  ⟨3754869,4022866⟩,
  ⟨3754818,4022819⟩,
  ⟨3754768,4022772⟩,
  ⟨3754717,4022725⟩,
  ⟨3754666,4022678⟩,
  ⟨3754616,4022631⟩,
  ⟨3754565,4022584⟩,
  ⟨3754515,4022537⟩,
  ⟨3754464,4022490⟩,
  ⟨3754413,4022443⟩,
  ⟨3754363,4022397⟩
]

theorem screenB577900Block10016_10048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10016 screenB577900Boundary10048 screenB577900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10016 screenB577900Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10048_10080 : List CellEndpoint := [
  ⟨3754312,4022350⟩,
  ⟨3754262,4022303⟩,
  ⟨3754211,4022256⟩,
  ⟨3754160,4022209⟩,
  ⟨3754110,4022162⟩,
  ⟨3754059,4022115⟩,
  ⟨3754009,4022069⟩,
  ⟨3753958,4022022⟩,
  ⟨3753908,4021975⟩,
  ⟨3753857,4021928⟩,
  ⟨3753807,4021881⟩,
  ⟨3753756,4021834⟩,
  ⟨3753706,4021788⟩,
  ⟨3753655,4021741⟩,
  ⟨3753604,4021694⟩,
  ⟨3753554,4021647⟩,
  ⟨3753503,4021600⟩,
  ⟨3753453,4021554⟩,
  ⟨3753402,4021507⟩,
  ⟨3753352,4021460⟩,
  ⟨3753301,4021413⟩,
  ⟨3753251,4021366⟩,
  ⟨3753200,4021320⟩,
  ⟨3753150,4021273⟩,
  ⟨3753099,4021226⟩,
  ⟨3753049,4021179⟩,
  ⟨3752998,4021133⟩,
  ⟨3752948,4021086⟩,
  ⟨3752898,4021039⟩,
  ⟨3752847,4020992⟩,
  ⟨3752797,4020946⟩,
  ⟨3752746,4020899⟩
]

theorem screenB577900Block10048_10080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10048 screenB577900Boundary10080 screenB577900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10048 screenB577900Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10080_10112 : List CellEndpoint := [
  ⟨3752696,4020852⟩,
  ⟨3752645,4020805⟩,
  ⟨3752595,4020759⟩,
  ⟨3752544,4020712⟩,
  ⟨3752494,4020665⟩,
  ⟨3752444,4020618⟩,
  ⟨3752393,4020572⟩,
  ⟨3752343,4020525⟩,
  ⟨3752292,4020478⟩,
  ⟨3752242,4020432⟩,
  ⟨3752191,4020385⟩,
  ⟨3752141,4020338⟩,
  ⟨3752091,4020292⟩,
  ⟨3752040,4020245⟩,
  ⟨3751990,4020198⟩,
  ⟨3751939,4020152⟩,
  ⟨3751889,4020105⟩,
  ⟨3751839,4020058⟩,
  ⟨3751788,4020012⟩,
  ⟨3751738,4019965⟩,
  ⟨3751688,4019918⟩,
  ⟨3751637,4019872⟩,
  ⟨3751587,4019825⟩,
  ⟨3751537,4019778⟩,
  ⟨3751486,4019732⟩,
  ⟨3751436,4019685⟩,
  ⟨3751385,4019638⟩,
  ⟨3751335,4019592⟩,
  ⟨3751285,4019545⟩,
  ⟨3751234,4019499⟩,
  ⟨3751184,4019452⟩,
  ⟨3751134,4019405⟩
]

theorem screenB577900Block10080_10112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10080 screenB577900Boundary10112 screenB577900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10080 screenB577900Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10112_10144 : List CellEndpoint := [
  ⟨3751084,4019359⟩,
  ⟨3751033,4019312⟩,
  ⟨3750983,4019265⟩,
  ⟨3750933,4019219⟩,
  ⟨3750882,4019172⟩,
  ⟨3750832,4019126⟩,
  ⟨3750782,4019079⟩,
  ⟨3750731,4019033⟩,
  ⟨3750681,4018986⟩,
  ⟨3750631,4018939⟩,
  ⟨3750581,4018893⟩,
  ⟨3750530,4018846⟩,
  ⟨3750480,4018800⟩,
  ⟨3750430,4018753⟩,
  ⟨3750380,4018707⟩,
  ⟨3750329,4018660⟩,
  ⟨3750279,4018614⟩,
  ⟨3750229,4018567⟩,
  ⟨3750179,4018521⟩,
  ⟨3750128,4018474⟩,
  ⟨3750078,4018427⟩,
  ⟨3750028,4018381⟩,
  ⟨3749978,4018334⟩,
  ⟨3749928,4018288⟩,
  ⟨3749877,4018241⟩,
  ⟨3749827,4018195⟩,
  ⟨3749777,4018148⟩,
  ⟨3749727,4018102⟩,
  ⟨3749677,4018055⟩,
  ⟨3749626,4018009⟩,
  ⟨3749576,4017962⟩,
  ⟨3749526,4017916⟩
]

theorem screenB577900Block10112_10144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10112 screenB577900Boundary10144 screenB577900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10112 screenB577900Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10144_10176 : List CellEndpoint := [
  ⟨3749476,4017870⟩,
  ⟨3749426,4017823⟩,
  ⟨3749375,4017777⟩,
  ⟨3749325,4017730⟩,
  ⟨3749275,4017684⟩,
  ⟨3749225,4017637⟩,
  ⟨3749175,4017591⟩,
  ⟨3749125,4017544⟩,
  ⟨3749074,4017498⟩,
  ⟨3749024,4017451⟩,
  ⟨3748974,4017405⟩,
  ⟨3748924,4017359⟩,
  ⟨3748874,4017312⟩,
  ⟨3748824,4017266⟩,
  ⟨3748774,4017219⟩,
  ⟨3748724,4017173⟩,
  ⟨3748673,4017126⟩,
  ⟨3748623,4017080⟩,
  ⟨3748573,4017034⟩,
  ⟨3748523,4016987⟩,
  ⟨3748473,4016941⟩,
  ⟨3748423,4016895⟩,
  ⟨3748373,4016848⟩,
  ⟨3748323,4016802⟩,
  ⟨3748273,4016755⟩,
  ⟨3748222,4016709⟩,
  ⟨3748172,4016663⟩,
  ⟨3748122,4016616⟩,
  ⟨3748072,4016570⟩,
  ⟨3748022,4016524⟩,
  ⟨3747972,4016477⟩,
  ⟨3747922,4016431⟩
]

theorem screenB577900Block10144_10176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10144 screenB577900Boundary10176 screenB577900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10144 screenB577900Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10176_10208 : List CellEndpoint := [
  ⟨3747872,4016385⟩,
  ⟨3747822,4016338⟩,
  ⟨3747772,4016292⟩,
  ⟨3747722,4016246⟩,
  ⟨3747672,4016199⟩,
  ⟨3747622,4016153⟩,
  ⟨3747572,4016107⟩,
  ⟨3747522,4016060⟩,
  ⟨3747472,4016014⟩,
  ⟨3747422,4015968⟩,
  ⟨3747372,4015921⟩,
  ⟨3747322,4015875⟩,
  ⟨3747272,4015829⟩,
  ⟨3747222,4015782⟩,
  ⟨3747172,4015736⟩,
  ⟨3747122,4015690⟩,
  ⟨3747072,4015644⟩,
  ⟨3747022,4015597⟩,
  ⟨3746972,4015551⟩,
  ⟨3746922,4015505⟩,
  ⟨3746872,4015459⟩,
  ⟨3746822,4015412⟩,
  ⟨3746772,4015366⟩,
  ⟨3746722,4015320⟩,
  ⟨3746672,4015274⟩,
  ⟨3746622,4015227⟩,
  ⟨3746572,4015181⟩,
  ⟨3746522,4015135⟩,
  ⟨3746472,4015089⟩,
  ⟨3746422,4015042⟩,
  ⟨3746372,4014996⟩,
  ⟨3746322,4014950⟩
]

theorem screenB577900Block10176_10208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10176 screenB577900Boundary10208 screenB577900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10176 screenB577900Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10208_10240 : List CellEndpoint := [
  ⟨3746272,4014904⟩,
  ⟨3746222,4014857⟩,
  ⟨3746172,4014811⟩,
  ⟨3746122,4014765⟩,
  ⟨3746073,4014719⟩,
  ⟨3746023,4014673⟩,
  ⟨3745973,4014627⟩,
  ⟨3745923,4014580⟩,
  ⟨3745873,4014534⟩,
  ⟨3745823,4014488⟩,
  ⟨3745773,4014442⟩,
  ⟨3745723,4014396⟩,
  ⟨3745673,4014349⟩,
  ⟨3745623,4014303⟩,
  ⟨3745574,4014257⟩,
  ⟨3745524,4014211⟩,
  ⟨3745474,4014165⟩,
  ⟨3745424,4014119⟩,
  ⟨3745374,4014073⟩,
  ⟨3745324,4014026⟩,
  ⟨3745274,4013980⟩,
  ⟨3745225,4013934⟩,
  ⟨3745175,4013888⟩,
  ⟨3745125,4013842⟩,
  ⟨3745075,4013796⟩,
  ⟨3745025,4013750⟩,
  ⟨3744975,4013704⟩,
  ⟨3744926,4013657⟩,
  ⟨3744876,4013611⟩,
  ⟨3744826,4013565⟩,
  ⟨3744776,4013519⟩,
  ⟨3744726,4013473⟩
]

theorem screenB577900Block10208_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10208 screenB577900Boundary10240 screenB577900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10208 screenB577900Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09216_09280 : List CellEndpoint := screenB577900Rows09216_09248++screenB577900Rows09248_09280
theorem screenB577900Block09216_09280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary09280 screenB577900Rows09216_09280 :=
  screenB577900Block09216_09248.append screenB577900Block09248_09280

def screenB577900Rows09280_09344 : List CellEndpoint := screenB577900Rows09280_09312++screenB577900Rows09312_09344
theorem screenB577900Block09280_09344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09280 screenB577900Boundary09344 screenB577900Rows09280_09344 :=
  screenB577900Block09280_09312.append screenB577900Block09312_09344

def screenB577900Rows09216_09344 : List CellEndpoint := screenB577900Rows09216_09280++screenB577900Rows09280_09344
theorem screenB577900Block09216_09344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary09344 screenB577900Rows09216_09344 :=
  screenB577900Block09216_09280.append screenB577900Block09280_09344

def screenB577900Rows09344_09408 : List CellEndpoint := screenB577900Rows09344_09376++screenB577900Rows09376_09408
theorem screenB577900Block09344_09408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09344 screenB577900Boundary09408 screenB577900Rows09344_09408 :=
  screenB577900Block09344_09376.append screenB577900Block09376_09408

def screenB577900Rows09408_09472 : List CellEndpoint := screenB577900Rows09408_09440++screenB577900Rows09440_09472
theorem screenB577900Block09408_09472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09408 screenB577900Boundary09472 screenB577900Rows09408_09472 :=
  screenB577900Block09408_09440.append screenB577900Block09440_09472

def screenB577900Rows09344_09472 : List CellEndpoint := screenB577900Rows09344_09408++screenB577900Rows09408_09472
theorem screenB577900Block09344_09472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09344 screenB577900Boundary09472 screenB577900Rows09344_09472 :=
  screenB577900Block09344_09408.append screenB577900Block09408_09472

def screenB577900Rows09216_09472 : List CellEndpoint := screenB577900Rows09216_09344++screenB577900Rows09344_09472
theorem screenB577900Block09216_09472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary09472 screenB577900Rows09216_09472 :=
  screenB577900Block09216_09344.append screenB577900Block09344_09472

def screenB577900Rows09472_09536 : List CellEndpoint := screenB577900Rows09472_09504++screenB577900Rows09504_09536
theorem screenB577900Block09472_09536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09472 screenB577900Boundary09536 screenB577900Rows09472_09536 :=
  screenB577900Block09472_09504.append screenB577900Block09504_09536

def screenB577900Rows09536_09600 : List CellEndpoint := screenB577900Rows09536_09568++screenB577900Rows09568_09600
theorem screenB577900Block09536_09600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09536 screenB577900Boundary09600 screenB577900Rows09536_09600 :=
  screenB577900Block09536_09568.append screenB577900Block09568_09600

def screenB577900Rows09472_09600 : List CellEndpoint := screenB577900Rows09472_09536++screenB577900Rows09536_09600
theorem screenB577900Block09472_09600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09472 screenB577900Boundary09600 screenB577900Rows09472_09600 :=
  screenB577900Block09472_09536.append screenB577900Block09536_09600

def screenB577900Rows09600_09664 : List CellEndpoint := screenB577900Rows09600_09632++screenB577900Rows09632_09664
theorem screenB577900Block09600_09664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09600 screenB577900Boundary09664 screenB577900Rows09600_09664 :=
  screenB577900Block09600_09632.append screenB577900Block09632_09664

def screenB577900Rows09664_09728 : List CellEndpoint := screenB577900Rows09664_09696++screenB577900Rows09696_09728
theorem screenB577900Block09664_09728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09664 screenB577900Boundary09728 screenB577900Rows09664_09728 :=
  screenB577900Block09664_09696.append screenB577900Block09696_09728

def screenB577900Rows09600_09728 : List CellEndpoint := screenB577900Rows09600_09664++screenB577900Rows09664_09728
theorem screenB577900Block09600_09728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09600 screenB577900Boundary09728 screenB577900Rows09600_09728 :=
  screenB577900Block09600_09664.append screenB577900Block09664_09728

def screenB577900Rows09472_09728 : List CellEndpoint := screenB577900Rows09472_09600++screenB577900Rows09600_09728
theorem screenB577900Block09472_09728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09472 screenB577900Boundary09728 screenB577900Rows09472_09728 :=
  screenB577900Block09472_09600.append screenB577900Block09600_09728

def screenB577900Rows09216_09728 : List CellEndpoint := screenB577900Rows09216_09472++screenB577900Rows09472_09728
theorem screenB577900Block09216_09728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary09728 screenB577900Rows09216_09728 :=
  screenB577900Block09216_09472.append screenB577900Block09472_09728

def screenB577900Rows09728_09792 : List CellEndpoint := screenB577900Rows09728_09760++screenB577900Rows09760_09792
theorem screenB577900Block09728_09792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09728 screenB577900Boundary09792 screenB577900Rows09728_09792 :=
  screenB577900Block09728_09760.append screenB577900Block09760_09792

def screenB577900Rows09792_09856 : List CellEndpoint := screenB577900Rows09792_09824++screenB577900Rows09824_09856
theorem screenB577900Block09792_09856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09792 screenB577900Boundary09856 screenB577900Rows09792_09856 :=
  screenB577900Block09792_09824.append screenB577900Block09824_09856

def screenB577900Rows09728_09856 : List CellEndpoint := screenB577900Rows09728_09792++screenB577900Rows09792_09856
theorem screenB577900Block09728_09856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09728 screenB577900Boundary09856 screenB577900Rows09728_09856 :=
  screenB577900Block09728_09792.append screenB577900Block09792_09856

def screenB577900Rows09856_09920 : List CellEndpoint := screenB577900Rows09856_09888++screenB577900Rows09888_09920
theorem screenB577900Block09856_09920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09856 screenB577900Boundary09920 screenB577900Rows09856_09920 :=
  screenB577900Block09856_09888.append screenB577900Block09888_09920

def screenB577900Rows09920_09984 : List CellEndpoint := screenB577900Rows09920_09952++screenB577900Rows09952_09984
theorem screenB577900Block09920_09984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09920 screenB577900Boundary09984 screenB577900Rows09920_09984 :=
  screenB577900Block09920_09952.append screenB577900Block09952_09984

def screenB577900Rows09856_09984 : List CellEndpoint := screenB577900Rows09856_09920++screenB577900Rows09920_09984
theorem screenB577900Block09856_09984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09856 screenB577900Boundary09984 screenB577900Rows09856_09984 :=
  screenB577900Block09856_09920.append screenB577900Block09920_09984

def screenB577900Rows09728_09984 : List CellEndpoint := screenB577900Rows09728_09856++screenB577900Rows09856_09984
theorem screenB577900Block09728_09984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09728 screenB577900Boundary09984 screenB577900Rows09728_09984 :=
  screenB577900Block09728_09856.append screenB577900Block09856_09984

def screenB577900Rows09984_10048 : List CellEndpoint := screenB577900Rows09984_10016++screenB577900Rows10016_10048
theorem screenB577900Block09984_10048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09984 screenB577900Boundary10048 screenB577900Rows09984_10048 :=
  screenB577900Block09984_10016.append screenB577900Block10016_10048

def screenB577900Rows10048_10112 : List CellEndpoint := screenB577900Rows10048_10080++screenB577900Rows10080_10112
theorem screenB577900Block10048_10112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10048 screenB577900Boundary10112 screenB577900Rows10048_10112 :=
  screenB577900Block10048_10080.append screenB577900Block10080_10112

def screenB577900Rows09984_10112 : List CellEndpoint := screenB577900Rows09984_10048++screenB577900Rows10048_10112
theorem screenB577900Block09984_10112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09984 screenB577900Boundary10112 screenB577900Rows09984_10112 :=
  screenB577900Block09984_10048.append screenB577900Block10048_10112

def screenB577900Rows10112_10176 : List CellEndpoint := screenB577900Rows10112_10144++screenB577900Rows10144_10176
theorem screenB577900Block10112_10176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10112 screenB577900Boundary10176 screenB577900Rows10112_10176 :=
  screenB577900Block10112_10144.append screenB577900Block10144_10176

def screenB577900Rows10176_10240 : List CellEndpoint := screenB577900Rows10176_10208++screenB577900Rows10208_10240
theorem screenB577900Block10176_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10176 screenB577900Boundary10240 screenB577900Rows10176_10240 :=
  screenB577900Block10176_10208.append screenB577900Block10208_10240

def screenB577900Rows10112_10240 : List CellEndpoint := screenB577900Rows10112_10176++screenB577900Rows10176_10240
theorem screenB577900Block10112_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10112 screenB577900Boundary10240 screenB577900Rows10112_10240 :=
  screenB577900Block10112_10176.append screenB577900Block10176_10240

def screenB577900Rows09984_10240 : List CellEndpoint := screenB577900Rows09984_10112++screenB577900Rows10112_10240
theorem screenB577900Block09984_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09984 screenB577900Boundary10240 screenB577900Rows09984_10240 :=
  screenB577900Block09984_10112.append screenB577900Block10112_10240

def screenB577900Rows09728_10240 : List CellEndpoint := screenB577900Rows09728_09984++screenB577900Rows09984_10240
theorem screenB577900Block09728_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09728 screenB577900Boundary10240 screenB577900Rows09728_10240 :=
  screenB577900Block09728_09984.append screenB577900Block09984_10240

def screenB577900Rows09216_10240 : List CellEndpoint := screenB577900Rows09216_09728++screenB577900Rows09728_10240
theorem screenB577900Block09216_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09216 screenB577900Boundary10240 screenB577900Rows09216_10240 :=
  screenB577900Block09216_09728.append screenB577900Block09728_10240

end V8.RealModel.ScreenGrid
