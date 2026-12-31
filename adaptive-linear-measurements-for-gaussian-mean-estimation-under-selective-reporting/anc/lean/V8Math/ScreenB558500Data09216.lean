import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows09216_09248 : List CellEndpoint := [
  ⟨3789278,4054832⟩,
  ⟨3789224,4054781⟩,
  ⟨3789169,4054731⟩,
  ⟨3789115,4054680⟩,
  ⟨3789060,4054629⟩,
  ⟨3789006,4054578⟩,
  ⟨3788951,4054528⟩,
  ⟨3788897,4054477⟩,
  ⟨3788843,4054426⟩,
  ⟨3788788,4054376⟩,
  ⟨3788734,4054325⟩,
  ⟨3788679,4054274⟩,
  ⟨3788625,4054224⟩,
  ⟨3788570,4054173⟩,
  ⟨3788516,4054122⟩,
  ⟨3788462,4054072⟩,
  ⟨3788407,4054021⟩,
  ⟨3788353,4053970⟩,
  ⟨3788298,4053920⟩,
  ⟨3788244,4053869⟩,
  ⟨3788190,4053818⟩,
  ⟨3788135,4053768⟩,
  ⟨3788081,4053717⟩,
  ⟨3788026,4053667⟩,
  ⟨3787972,4053616⟩,
  ⟨3787918,4053565⟩,
  ⟨3787863,4053515⟩,
  ⟨3787809,4053464⟩,
  ⟨3787755,4053414⟩,
  ⟨3787700,4053363⟩,
  ⟨3787646,4053312⟩,
  ⟨3787592,4053262⟩
]

theorem screenB558500Block09216_09248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary09248 screenB558500Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9216 screenB558500Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09248_09280 : List CellEndpoint := [
  ⟨3787537,4053211⟩,
  ⟨3787483,4053161⟩,
  ⟨3787429,4053110⟩,
  ⟨3787374,4053060⟩,
  ⟨3787320,4053009⟩,
  ⟨3787266,4052958⟩,
  ⟨3787211,4052908⟩,
  ⟨3787157,4052857⟩,
  ⟨3787103,4052807⟩,
  ⟨3787048,4052756⟩,
  ⟨3786994,4052706⟩,
  ⟨3786940,4052655⟩,
  ⟨3786886,4052605⟩,
  ⟨3786831,4052554⟩,
  ⟨3786777,4052504⟩,
  ⟨3786723,4052453⟩,
  ⟨3786669,4052403⟩,
  ⟨3786614,4052352⟩,
  ⟨3786560,4052302⟩,
  ⟨3786506,4052251⟩,
  ⟨3786452,4052201⟩,
  ⟨3786397,4052150⟩,
  ⟨3786343,4052100⟩,
  ⟨3786289,4052049⟩,
  ⟨3786235,4051999⟩,
  ⟨3786181,4051948⟩,
  ⟨3786126,4051898⟩,
  ⟨3786072,4051848⟩,
  ⟨3786018,4051797⟩,
  ⟨3785964,4051747⟩,
  ⟨3785910,4051696⟩,
  ⟨3785856,4051646⟩
]

theorem screenB558500Block09248_09280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09248 screenB558500Boundary09280 screenB558500Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9248 screenB558500Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09280_09312 : List CellEndpoint := [
  ⟨3785801,4051595⟩,
  ⟨3785747,4051545⟩,
  ⟨3785693,4051495⟩,
  ⟨3785639,4051444⟩,
  ⟨3785585,4051394⟩,
  ⟨3785531,4051343⟩,
  ⟨3785476,4051293⟩,
  ⟨3785422,4051243⟩,
  ⟨3785368,4051192⟩,
  ⟨3785314,4051142⟩,
  ⟨3785260,4051092⟩,
  ⟨3785206,4051041⟩,
  ⟨3785152,4050991⟩,
  ⟨3785098,4050940⟩,
  ⟨3785043,4050890⟩,
  ⟨3784989,4050840⟩,
  ⟨3784935,4050789⟩,
  ⟨3784881,4050739⟩,
  ⟨3784827,4050689⟩,
  ⟨3784773,4050638⟩,
  ⟨3784719,4050588⟩,
  ⟨3784665,4050538⟩,
  ⟨3784611,4050487⟩,
  ⟨3784557,4050437⟩,
  ⟨3784503,4050387⟩,
  ⟨3784449,4050337⟩,
  ⟨3784395,4050286⟩,
  ⟨3784341,4050236⟩,
  ⟨3784286,4050186⟩,
  ⟨3784232,4050135⟩,
  ⟨3784178,4050085⟩,
  ⟨3784124,4050035⟩
]

theorem screenB558500Block09280_09312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09280 screenB558500Boundary09312 screenB558500Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9280 screenB558500Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09312_09344 : List CellEndpoint := [
  ⟨3784070,4049985⟩,
  ⟨3784016,4049934⟩,
  ⟨3783962,4049884⟩,
  ⟨3783908,4049834⟩,
  ⟨3783854,4049784⟩,
  ⟨3783800,4049733⟩,
  ⟨3783746,4049683⟩,
  ⟨3783692,4049633⟩,
  ⟨3783638,4049583⟩,
  ⟨3783584,4049533⟩,
  ⟨3783531,4049482⟩,
  ⟨3783477,4049432⟩,
  ⟨3783423,4049382⟩,
  ⟨3783369,4049332⟩,
  ⟨3783315,4049281⟩,
  ⟨3783261,4049231⟩,
  ⟨3783207,4049181⟩,
  ⟨3783153,4049131⟩,
  ⟨3783099,4049081⟩,
  ⟨3783045,4049031⟩,
  ⟨3782991,4048980⟩,
  ⟨3782937,4048930⟩,
  ⟨3782883,4048880⟩,
  ⟨3782829,4048830⟩,
  ⟨3782775,4048780⟩,
  ⟨3782722,4048730⟩,
  ⟨3782668,4048680⟩,
  ⟨3782614,4048629⟩,
  ⟨3782560,4048579⟩,
  ⟨3782506,4048529⟩,
  ⟨3782452,4048479⟩,
  ⟨3782398,4048429⟩
]

theorem screenB558500Block09312_09344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09312 screenB558500Boundary09344 screenB558500Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9312 screenB558500Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09344_09376 : List CellEndpoint := [
  ⟨3782344,4048379⟩,
  ⟨3782291,4048329⟩,
  ⟨3782237,4048279⟩,
  ⟨3782183,4048228⟩,
  ⟨3782129,4048178⟩,
  ⟨3782075,4048128⟩,
  ⟨3782021,4048078⟩,
  ⟨3781967,4048028⟩,
  ⟨3781914,4047978⟩,
  ⟨3781860,4047928⟩,
  ⟨3781806,4047878⟩,
  ⟨3781752,4047828⟩,
  ⟨3781698,4047778⟩,
  ⟨3781645,4047728⟩,
  ⟨3781591,4047678⟩,
  ⟨3781537,4047628⟩,
  ⟨3781483,4047578⟩,
  ⟨3781429,4047528⟩,
  ⟨3781376,4047478⟩,
  ⟨3781322,4047428⟩,
  ⟨3781268,4047378⟩,
  ⟨3781214,4047328⟩,
  ⟨3781161,4047278⟩,
  ⟨3781107,4047228⟩,
  ⟨3781053,4047178⟩,
  ⟨3780999,4047128⟩,
  ⟨3780946,4047078⟩,
  ⟨3780892,4047028⟩,
  ⟨3780838,4046978⟩,
  ⟨3780784,4046928⟩,
  ⟨3780731,4046878⟩,
  ⟨3780677,4046828⟩
]

theorem screenB558500Block09344_09376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09344 screenB558500Boundary09376 screenB558500Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9344 screenB558500Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09376_09408 : List CellEndpoint := [
  ⟨3780623,4046778⟩,
  ⟨3780570,4046728⟩,
  ⟨3780516,4046678⟩,
  ⟨3780462,4046628⟩,
  ⟨3780408,4046578⟩,
  ⟨3780355,4046528⟩,
  ⟨3780301,4046478⟩,
  ⟨3780247,4046428⟩,
  ⟨3780194,4046378⟩,
  ⟨3780140,4046328⟩,
  ⟨3780086,4046279⟩,
  ⟨3780033,4046229⟩,
  ⟨3779979,4046179⟩,
  ⟨3779925,4046129⟩,
  ⟨3779872,4046079⟩,
  ⟨3779818,4046029⟩,
  ⟨3779764,4045979⟩,
  ⟨3779711,4045929⟩,
  ⟨3779657,4045879⟩,
  ⟨3779604,4045830⟩,
  ⟨3779550,4045780⟩,
  ⟨3779496,4045730⟩,
  ⟨3779443,4045680⟩,
  ⟨3779389,4045630⟩,
  ⟨3779336,4045580⟩,
  ⟨3779282,4045531⟩,
  ⟨3779228,4045481⟩,
  ⟨3779175,4045431⟩,
  ⟨3779121,4045381⟩,
  ⟨3779068,4045331⟩,
  ⟨3779014,4045281⟩,
  ⟨3778960,4045232⟩
]

theorem screenB558500Block09376_09408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09376 screenB558500Boundary09408 screenB558500Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9376 screenB558500Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09408_09440 : List CellEndpoint := [
  ⟨3778907,4045182⟩,
  ⟨3778853,4045132⟩,
  ⟨3778800,4045082⟩,
  ⟨3778746,4045032⟩,
  ⟨3778693,4044983⟩,
  ⟨3778639,4044933⟩,
  ⟨3778586,4044883⟩,
  ⟨3778532,4044833⟩,
  ⟨3778479,4044784⟩,
  ⟨3778425,4044734⟩,
  ⟨3778372,4044684⟩,
  ⟨3778318,4044634⟩,
  ⟨3778265,4044585⟩,
  ⟨3778211,4044535⟩,
  ⟨3778158,4044485⟩,
  ⟨3778104,4044435⟩,
  ⟨3778051,4044386⟩,
  ⟨3777997,4044336⟩,
  ⟨3777944,4044286⟩,
  ⟨3777890,4044236⟩,
  ⟨3777837,4044187⟩,
  ⟨3777783,4044137⟩,
  ⟨3777730,4044087⟩,
  ⟨3777676,4044038⟩,
  ⟨3777623,4043988⟩,
  ⟨3777569,4043938⟩,
  ⟨3777516,4043889⟩,
  ⟨3777463,4043839⟩,
  ⟨3777409,4043789⟩,
  ⟨3777356,4043740⟩,
  ⟨3777302,4043690⟩,
  ⟨3777249,4043640⟩
]

theorem screenB558500Block09408_09440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09408 screenB558500Boundary09440 screenB558500Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9408 screenB558500Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09440_09472 : List CellEndpoint := [
  ⟨3777195,4043591⟩,
  ⟨3777142,4043541⟩,
  ⟨3777089,4043491⟩,
  ⟨3777035,4043442⟩,
  ⟨3776982,4043392⟩,
  ⟨3776929,4043342⟩,
  ⟨3776875,4043293⟩,
  ⟨3776822,4043243⟩,
  ⟨3776768,4043194⟩,
  ⟨3776715,4043144⟩,
  ⟨3776662,4043094⟩,
  ⟨3776608,4043045⟩,
  ⟨3776555,4042995⟩,
  ⟨3776502,4042946⟩,
  ⟨3776448,4042896⟩,
  ⟨3776395,4042846⟩,
  ⟨3776342,4042797⟩,
  ⟨3776288,4042747⟩,
  ⟨3776235,4042698⟩,
  ⟨3776182,4042648⟩,
  ⟨3776128,4042599⟩,
  ⟨3776075,4042549⟩,
  ⟨3776022,4042499⟩,
  ⟨3775968,4042450⟩,
  ⟨3775915,4042400⟩,
  ⟨3775862,4042351⟩,
  ⟨3775809,4042301⟩,
  ⟨3775755,4042252⟩,
  ⟨3775702,4042202⟩,
  ⟨3775649,4042153⟩,
  ⟨3775595,4042103⟩,
  ⟨3775542,4042054⟩
]

theorem screenB558500Block09440_09472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09440 screenB558500Boundary09472 screenB558500Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9440 screenB558500Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09472_09504 : List CellEndpoint := [
  ⟨3775489,4042004⟩,
  ⟨3775436,4041955⟩,
  ⟨3775382,4041905⟩,
  ⟨3775329,4041856⟩,
  ⟨3775276,4041806⟩,
  ⟨3775223,4041757⟩,
  ⟨3775169,4041707⟩,
  ⟨3775116,4041658⟩,
  ⟨3775063,4041608⟩,
  ⟨3775010,4041559⟩,
  ⟨3774957,4041509⟩,
  ⟨3774903,4041460⟩,
  ⟨3774850,4041411⟩,
  ⟨3774797,4041361⟩,
  ⟨3774744,4041312⟩,
  ⟨3774691,4041262⟩,
  ⟨3774637,4041213⟩,
  ⟨3774584,4041163⟩,
  ⟨3774531,4041114⟩,
  ⟨3774478,4041065⟩,
  ⟨3774425,4041015⟩,
  ⟨3774372,4040966⟩,
  ⟨3774318,4040916⟩,
  ⟨3774265,4040867⟩,
  ⟨3774212,4040818⟩,
  ⟨3774159,4040768⟩,
  ⟨3774106,4040719⟩,
  ⟨3774053,4040669⟩,
  ⟨3774000,4040620⟩,
  ⟨3773946,4040571⟩,
  ⟨3773893,4040521⟩,
  ⟨3773840,4040472⟩
]

theorem screenB558500Block09472_09504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09472 screenB558500Boundary09504 screenB558500Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9472 screenB558500Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09504_09536 : List CellEndpoint := [
  ⟨3773787,4040423⟩,
  ⟨3773734,4040373⟩,
  ⟨3773681,4040324⟩,
  ⟨3773628,4040275⟩,
  ⟨3773575,4040225⟩,
  ⟨3773522,4040176⟩,
  ⟨3773469,4040127⟩,
  ⟨3773415,4040077⟩,
  ⟨3773362,4040028⟩,
  ⟨3773309,4039979⟩,
  ⟨3773256,4039929⟩,
  ⟨3773203,4039880⟩,
  ⟨3773150,4039831⟩,
  ⟨3773097,4039781⟩,
  ⟨3773044,4039732⟩,
  ⟨3772991,4039683⟩,
  ⟨3772938,4039634⟩,
  ⟨3772885,4039584⟩,
  ⟨3772832,4039535⟩,
  ⟨3772779,4039486⟩,
  ⟨3772726,4039437⟩,
  ⟨3772673,4039387⟩,
  ⟨3772620,4039338⟩,
  ⟨3772567,4039289⟩,
  ⟨3772514,4039240⟩,
  ⟨3772461,4039190⟩,
  ⟨3772408,4039141⟩,
  ⟨3772355,4039092⟩,
  ⟨3772302,4039043⟩,
  ⟨3772249,4038993⟩,
  ⟨3772196,4038944⟩,
  ⟨3772143,4038895⟩
]

theorem screenB558500Block09504_09536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09504 screenB558500Boundary09536 screenB558500Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9504 screenB558500Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09536_09568 : List CellEndpoint := [
  ⟨3772090,4038846⟩,
  ⟨3772037,4038797⟩,
  ⟨3771984,4038747⟩,
  ⟨3771931,4038698⟩,
  ⟨3771878,4038649⟩,
  ⟨3771825,4038600⟩,
  ⟨3771772,4038551⟩,
  ⟨3771719,4038501⟩,
  ⟨3771666,4038452⟩,
  ⟨3771613,4038403⟩,
  ⟨3771560,4038354⟩,
  ⟨3771508,4038305⟩,
  ⟨3771455,4038256⟩,
  ⟨3771402,4038207⟩,
  ⟨3771349,4038157⟩,
  ⟨3771296,4038108⟩,
  ⟨3771243,4038059⟩,
  ⟨3771190,4038010⟩,
  ⟨3771137,4037961⟩,
  ⟨3771084,4037912⟩,
  ⟨3771031,4037863⟩,
  ⟨3770979,4037814⟩,
  ⟨3770926,4037764⟩,
  ⟨3770873,4037715⟩,
  ⟨3770820,4037666⟩,
  ⟨3770767,4037617⟩,
  ⟨3770714,4037568⟩,
  ⟨3770661,4037519⟩,
  ⟨3770609,4037470⟩,
  ⟨3770556,4037421⟩,
  ⟨3770503,4037372⟩,
  ⟨3770450,4037323⟩
]

theorem screenB558500Block09536_09568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09536 screenB558500Boundary09568 screenB558500Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9536 screenB558500Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09568_09600 : List CellEndpoint := [
  ⟨3770397,4037274⟩,
  ⟨3770344,4037225⟩,
  ⟨3770292,4037176⟩,
  ⟨3770239,4037127⟩,
  ⟨3770186,4037077⟩,
  ⟨3770133,4037028⟩,
  ⟨3770080,4036979⟩,
  ⟨3770028,4036930⟩,
  ⟨3769975,4036881⟩,
  ⟨3769922,4036832⟩,
  ⟨3769869,4036783⟩,
  ⟨3769817,4036734⟩,
  ⟨3769764,4036685⟩,
  ⟨3769711,4036636⟩,
  ⟨3769658,4036587⟩,
  ⟨3769606,4036538⟩,
  ⟨3769553,4036489⟩,
  ⟨3769500,4036440⟩,
  ⟨3769447,4036391⟩,
  ⟨3769395,4036342⟩,
  ⟨3769342,4036293⟩,
  ⟨3769289,4036245⟩,
  ⟨3769237,4036196⟩,
  ⟨3769184,4036147⟩,
  ⟨3769131,4036098⟩,
  ⟨3769078,4036049⟩,
  ⟨3769026,4036000⟩,
  ⟨3768973,4035951⟩,
  ⟨3768920,4035902⟩,
  ⟨3768868,4035853⟩,
  ⟨3768815,4035804⟩,
  ⟨3768762,4035755⟩
]

theorem screenB558500Block09568_09600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09568 screenB558500Boundary09600 screenB558500Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9568 screenB558500Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09600_09632 : List CellEndpoint := [
  ⟨3768710,4035706⟩,
  ⟨3768657,4035657⟩,
  ⟨3768604,4035608⟩,
  ⟨3768552,4035560⟩,
  ⟨3768499,4035511⟩,
  ⟨3768446,4035462⟩,
  ⟨3768394,4035413⟩,
  ⟨3768341,4035364⟩,
  ⟨3768288,4035315⟩,
  ⟨3768236,4035266⟩,
  ⟨3768183,4035217⟩,
  ⟨3768131,4035169⟩,
  ⟨3768078,4035120⟩,
  ⟨3768025,4035071⟩,
  ⟨3767973,4035022⟩,
  ⟨3767920,4034973⟩,
  ⟨3767868,4034924⟩,
  ⟨3767815,4034875⟩,
  ⟨3767762,4034827⟩,
  ⟨3767710,4034778⟩,
  ⟨3767657,4034729⟩,
  ⟨3767605,4034680⟩,
  ⟨3767552,4034631⟩,
  ⟨3767500,4034583⟩,
  ⟨3767447,4034534⟩,
  ⟨3767394,4034485⟩,
  ⟨3767342,4034436⟩,
  ⟨3767289,4034387⟩,
  ⟨3767237,4034339⟩,
  ⟨3767184,4034290⟩,
  ⟨3767132,4034241⟩,
  ⟨3767079,4034192⟩
]

theorem screenB558500Block09600_09632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09600 screenB558500Boundary09632 screenB558500Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9600 screenB558500Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09632_09664 : List CellEndpoint := [
  ⟨3767027,4034143⟩,
  ⟨3766974,4034095⟩,
  ⟨3766922,4034046⟩,
  ⟨3766869,4033997⟩,
  ⟨3766817,4033948⟩,
  ⟨3766764,4033900⟩,
  ⟨3766712,4033851⟩,
  ⟨3766659,4033802⟩,
  ⟨3766607,4033754⟩,
  ⟨3766554,4033705⟩,
  ⟨3766502,4033656⟩,
  ⟨3766449,4033607⟩,
  ⟨3766397,4033559⟩,
  ⟨3766344,4033510⟩,
  ⟨3766292,4033461⟩,
  ⟨3766239,4033413⟩,
  ⟨3766187,4033364⟩,
  ⟨3766134,4033315⟩,
  ⟨3766082,4033266⟩,
  ⟨3766029,4033218⟩,
  ⟨3765977,4033169⟩,
  ⟨3765924,4033120⟩,
  ⟨3765872,4033072⟩,
  ⟨3765820,4033023⟩,
  ⟨3765767,4032974⟩,
  ⟨3765715,4032926⟩,
  ⟨3765662,4032877⟩,
  ⟨3765610,4032829⟩,
  ⟨3765558,4032780⟩,
  ⟨3765505,4032731⟩,
  ⟨3765453,4032683⟩,
  ⟨3765400,4032634⟩
]

theorem screenB558500Block09632_09664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09632 screenB558500Boundary09664 screenB558500Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9632 screenB558500Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09664_09696 : List CellEndpoint := [
  ⟨3765348,4032585⟩,
  ⟨3765296,4032537⟩,
  ⟨3765243,4032488⟩,
  ⟨3765191,4032440⟩,
  ⟨3765138,4032391⟩,
  ⟨3765086,4032342⟩,
  ⟨3765034,4032294⟩,
  ⟨3764981,4032245⟩,
  ⟨3764929,4032197⟩,
  ⟨3764877,4032148⟩,
  ⟨3764824,4032099⟩,
  ⟨3764772,4032051⟩,
  ⟨3764720,4032002⟩,
  ⟨3764667,4031954⟩,
  ⟨3764615,4031905⟩,
  ⟨3764563,4031857⟩,
  ⟨3764510,4031808⟩,
  ⟨3764458,4031760⟩,
  ⟨3764406,4031711⟩,
  ⟨3764353,4031662⟩,
  ⟨3764301,4031614⟩,
  ⟨3764249,4031565⟩,
  ⟨3764197,4031517⟩,
  ⟨3764144,4031468⟩,
  ⟨3764092,4031420⟩,
  ⟨3764040,4031371⟩,
  ⟨3763987,4031323⟩,
  ⟨3763935,4031274⟩,
  ⟨3763883,4031226⟩,
  ⟨3763831,4031177⟩,
  ⟨3763778,4031129⟩,
  ⟨3763726,4031080⟩
]

theorem screenB558500Block09664_09696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09664 screenB558500Boundary09696 screenB558500Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9664 screenB558500Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09696_09728 : List CellEndpoint := [
  ⟨3763674,4031032⟩,
  ⟨3763622,4030983⟩,
  ⟨3763569,4030935⟩,
  ⟨3763517,4030886⟩,
  ⟨3763465,4030838⟩,
  ⟨3763413,4030790⟩,
  ⟨3763361,4030741⟩,
  ⟨3763308,4030693⟩,
  ⟨3763256,4030644⟩,
  ⟨3763204,4030596⟩,
  ⟨3763152,4030547⟩,
  ⟨3763100,4030499⟩,
  ⟨3763047,4030451⟩,
  ⟨3762995,4030402⟩,
  ⟨3762943,4030354⟩,
  ⟨3762891,4030305⟩,
  ⟨3762839,4030257⟩,
  ⟨3762786,4030208⟩,
  ⟨3762734,4030160⟩,
  ⟨3762682,4030112⟩,
  ⟨3762630,4030063⟩,
  ⟨3762578,4030015⟩,
  ⟨3762526,4029967⟩,
  ⟨3762474,4029918⟩,
  ⟨3762421,4029870⟩,
  ⟨3762369,4029821⟩,
  ⟨3762317,4029773⟩,
  ⟨3762265,4029725⟩,
  ⟨3762213,4029676⟩,
  ⟨3762161,4029628⟩,
  ⟨3762109,4029580⟩,
  ⟨3762057,4029531⟩
]

theorem screenB558500Block09696_09728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09696 screenB558500Boundary09728 screenB558500Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9696 screenB558500Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09728_09760 : List CellEndpoint := [
  ⟨3762005,4029483⟩,
  ⟨3761953,4029435⟩,
  ⟨3761900,4029386⟩,
  ⟨3761848,4029338⟩,
  ⟨3761796,4029290⟩,
  ⟨3761744,4029241⟩,
  ⟨3761692,4029193⟩,
  ⟨3761640,4029145⟩,
  ⟨3761588,4029096⟩,
  ⟨3761536,4029048⟩,
  ⟨3761484,4029000⟩,
  ⟨3761432,4028952⟩,
  ⟨3761380,4028903⟩,
  ⟨3761328,4028855⟩,
  ⟨3761276,4028807⟩,
  ⟨3761224,4028758⟩,
  ⟨3761172,4028710⟩,
  ⟨3761120,4028662⟩,
  ⟨3761068,4028614⟩,
  ⟨3761016,4028565⟩,
  ⟨3760964,4028517⟩,
  ⟨3760912,4028469⟩,
  ⟨3760860,4028421⟩,
  ⟨3760808,4028373⟩,
  ⟨3760756,4028324⟩,
  ⟨3760704,4028276⟩,
  ⟨3760652,4028228⟩,
  ⟨3760600,4028180⟩,
  ⟨3760548,4028131⟩,
  ⟨3760496,4028083⟩,
  ⟨3760444,4028035⟩,
  ⟨3760392,4027987⟩
]

theorem screenB558500Block09728_09760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09728 screenB558500Boundary09760 screenB558500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9728 screenB558500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09760_09792 : List CellEndpoint := [
  ⟨3760340,4027939⟩,
  ⟨3760288,4027890⟩,
  ⟨3760236,4027842⟩,
  ⟨3760184,4027794⟩,
  ⟨3760132,4027746⟩,
  ⟨3760080,4027698⟩,
  ⟨3760028,4027650⟩,
  ⟨3759976,4027601⟩,
  ⟨3759924,4027553⟩,
  ⟨3759872,4027505⟩,
  ⟨3759820,4027457⟩,
  ⟨3759768,4027409⟩,
  ⟨3759716,4027361⟩,
  ⟨3759665,4027313⟩,
  ⟨3759613,4027264⟩,
  ⟨3759561,4027216⟩,
  ⟨3759509,4027168⟩,
  ⟨3759457,4027120⟩,
  ⟨3759405,4027072⟩,
  ⟨3759353,4027024⟩,
  ⟨3759301,4026976⟩,
  ⟨3759249,4026928⟩,
  ⟨3759198,4026879⟩,
  ⟨3759146,4026831⟩,
  ⟨3759094,4026783⟩,
  ⟨3759042,4026735⟩,
  ⟨3758990,4026687⟩,
  ⟨3758938,4026639⟩,
  ⟨3758886,4026591⟩,
  ⟨3758835,4026543⟩,
  ⟨3758783,4026495⟩,
  ⟨3758731,4026447⟩
]

theorem screenB558500Block09760_09792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09760 screenB558500Boundary09792 screenB558500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9760 screenB558500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09792_09824 : List CellEndpoint := [
  ⟨3758679,4026399⟩,
  ⟨3758627,4026351⟩,
  ⟨3758576,4026303⟩,
  ⟨3758524,4026255⟩,
  ⟨3758472,4026207⟩,
  ⟨3758420,4026159⟩,
  ⟨3758368,4026111⟩,
  ⟨3758316,4026063⟩,
  ⟨3758265,4026015⟩,
  ⟨3758213,4025967⟩,
  ⟨3758161,4025918⟩,
  ⟨3758109,4025870⟩,
  ⟨3758058,4025822⟩,
  ⟨3758006,4025775⟩,
  ⟨3757954,4025727⟩,
  ⟨3757902,4025679⟩,
  ⟨3757851,4025631⟩,
  ⟨3757799,4025583⟩,
  ⟨3757747,4025535⟩,
  ⟨3757695,4025487⟩,
  ⟨3757644,4025439⟩,
  ⟨3757592,4025391⟩,
  ⟨3757540,4025343⟩,
  ⟨3757488,4025295⟩,
  ⟨3757437,4025247⟩,
  ⟨3757385,4025199⟩,
  ⟨3757333,4025151⟩,
  ⟨3757282,4025103⟩,
  ⟨3757230,4025055⟩,
  ⟨3757178,4025007⟩,
  ⟨3757127,4024959⟩,
  ⟨3757075,4024911⟩
]

theorem screenB558500Block09792_09824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09792 screenB558500Boundary09824 screenB558500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9792 screenB558500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09824_09856 : List CellEndpoint := [
  ⟨3757023,4024863⟩,
  ⟨3756972,4024816⟩,
  ⟨3756920,4024768⟩,
  ⟨3756868,4024720⟩,
  ⟨3756817,4024672⟩,
  ⟨3756765,4024624⟩,
  ⟨3756713,4024576⟩,
  ⟨3756662,4024528⟩,
  ⟨3756610,4024480⟩,
  ⟨3756558,4024432⟩,
  ⟨3756507,4024385⟩,
  ⟨3756455,4024337⟩,
  ⟨3756403,4024289⟩,
  ⟨3756352,4024241⟩,
  ⟨3756300,4024193⟩,
  ⟨3756249,4024145⟩,
  ⟨3756197,4024097⟩,
  ⟨3756145,4024050⟩,
  ⟨3756094,4024002⟩,
  ⟨3756042,4023954⟩,
  ⟨3755991,4023906⟩,
  ⟨3755939,4023858⟩,
  ⟨3755887,4023810⟩,
  ⟨3755836,4023763⟩,
  ⟨3755784,4023715⟩,
  ⟨3755733,4023667⟩,
  ⟨3755681,4023619⟩,
  ⟨3755630,4023571⟩,
  ⟨3755578,4023524⟩,
  ⟨3755526,4023476⟩,
  ⟨3755475,4023428⟩,
  ⟨3755423,4023380⟩
]

theorem screenB558500Block09824_09856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09824 screenB558500Boundary09856 screenB558500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9824 screenB558500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09856_09888 : List CellEndpoint := [
  ⟨3755372,4023333⟩,
  ⟨3755320,4023285⟩,
  ⟨3755269,4023237⟩,
  ⟨3755217,4023189⟩,
  ⟨3755166,4023142⟩,
  ⟨3755114,4023094⟩,
  ⟨3755063,4023046⟩,
  ⟨3755011,4022998⟩,
  ⟨3754960,4022951⟩,
  ⟨3754908,4022903⟩,
  ⟨3754857,4022855⟩,
  ⟨3754805,4022807⟩,
  ⟨3754754,4022760⟩,
  ⟨3754702,4022712⟩,
  ⟨3754651,4022664⟩,
  ⟨3754599,4022616⟩,
  ⟨3754548,4022569⟩,
  ⟨3754496,4022521⟩,
  ⟨3754445,4022473⟩,
  ⟨3754393,4022426⟩,
  ⟨3754342,4022378⟩,
  ⟨3754290,4022330⟩,
  ⟨3754239,4022283⟩,
  ⟨3754187,4022235⟩,
  ⟨3754136,4022187⟩,
  ⟨3754085,4022140⟩,
  ⟨3754033,4022092⟩,
  ⟨3753982,4022044⟩,
  ⟨3753930,4021997⟩,
  ⟨3753879,4021949⟩,
  ⟨3753827,4021901⟩,
  ⟨3753776,4021854⟩
]

theorem screenB558500Block09856_09888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09856 screenB558500Boundary09888 screenB558500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9856 screenB558500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09888_09920 : List CellEndpoint := [
  ⟨3753725,4021806⟩,
  ⟨3753673,4021758⟩,
  ⟨3753622,4021711⟩,
  ⟨3753570,4021663⟩,
  ⟨3753519,4021616⟩,
  ⟨3753468,4021568⟩,
  ⟨3753416,4021520⟩,
  ⟨3753365,4021473⟩,
  ⟨3753313,4021425⟩,
  ⟨3753262,4021378⟩,
  ⟨3753211,4021330⟩,
  ⟨3753159,4021282⟩,
  ⟨3753108,4021235⟩,
  ⟨3753057,4021187⟩,
  ⟨3753005,4021140⟩,
  ⟨3752954,4021092⟩,
  ⟨3752903,4021045⟩,
  ⟨3752851,4020997⟩,
  ⟨3752800,4020949⟩,
  ⟨3752749,4020902⟩,
  ⟨3752697,4020854⟩,
  ⟨3752646,4020807⟩,
  ⟨3752595,4020759⟩,
  ⟨3752543,4020712⟩,
  ⟨3752492,4020664⟩,
  ⟨3752441,4020617⟩,
  ⟨3752389,4020569⟩,
  ⟨3752338,4020522⟩,
  ⟨3752287,4020474⟩,
  ⟨3752236,4020427⟩,
  ⟨3752184,4020379⟩,
  ⟨3752133,4020332⟩
]

theorem screenB558500Block09888_09920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09888 screenB558500Boundary09920 screenB558500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9888 screenB558500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09920_09952 : List CellEndpoint := [
  ⟨3752082,4020284⟩,
  ⟨3752030,4020237⟩,
  ⟨3751979,4020189⟩,
  ⟨3751928,4020142⟩,
  ⟨3751877,4020094⟩,
  ⟨3751825,4020047⟩,
  ⟨3751774,4019999⟩,
  ⟨3751723,4019952⟩,
  ⟨3751672,4019904⟩,
  ⟨3751620,4019857⟩,
  ⟨3751569,4019809⟩,
  ⟨3751518,4019762⟩,
  ⟨3751467,4019714⟩,
  ⟨3751416,4019667⟩,
  ⟨3751364,4019620⟩,
  ⟨3751313,4019572⟩,
  ⟨3751262,4019525⟩,
  ⟨3751211,4019477⟩,
  ⟨3751160,4019430⟩,
  ⟨3751108,4019382⟩,
  ⟨3751057,4019335⟩,
  ⟨3751006,4019288⟩,
  ⟨3750955,4019240⟩,
  ⟨3750904,4019193⟩,
  ⟨3750852,4019145⟩,
  ⟨3750801,4019098⟩,
  ⟨3750750,4019051⟩,
  ⟨3750699,4019003⟩,
  ⟨3750648,4018956⟩,
  ⟨3750597,4018909⟩,
  ⟨3750546,4018861⟩,
  ⟨3750494,4018814⟩
]

theorem screenB558500Block09920_09952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09920 screenB558500Boundary09952 screenB558500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9920 screenB558500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09952_09984 : List CellEndpoint := [
  ⟨3750443,4018766⟩,
  ⟨3750392,4018719⟩,
  ⟨3750341,4018672⟩,
  ⟨3750290,4018624⟩,
  ⟨3750239,4018577⟩,
  ⟨3750188,4018530⟩,
  ⟨3750137,4018482⟩,
  ⟨3750085,4018435⟩,
  ⟨3750034,4018388⟩,
  ⟨3749983,4018340⟩,
  ⟨3749932,4018293⟩,
  ⟨3749881,4018246⟩,
  ⟨3749830,4018198⟩,
  ⟨3749779,4018151⟩,
  ⟨3749728,4018104⟩,
  ⟨3749677,4018057⟩,
  ⟨3749626,4018009⟩,
  ⟨3749575,4017962⟩,
  ⟨3749524,4017915⟩,
  ⟨3749473,4017867⟩,
  ⟨3749422,4017820⟩,
  ⟨3749371,4017773⟩,
  ⟨3749320,4017726⟩,
  ⟨3749268,4017678⟩,
  ⟨3749217,4017631⟩,
  ⟨3749166,4017584⟩,
  ⟨3749115,4017537⟩,
  ⟨3749064,4017489⟩,
  ⟨3749013,4017442⟩,
  ⟨3748962,4017395⟩,
  ⟨3748911,4017348⟩,
  ⟨3748860,4017300⟩
]

theorem screenB558500Block09952_09984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09952 screenB558500Boundary09984 screenB558500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9952 screenB558500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09984_10016 : List CellEndpoint := [
  ⟨3748809,4017253⟩,
  ⟨3748758,4017206⟩,
  ⟨3748707,4017159⟩,
  ⟨3748656,4017111⟩,
  ⟨3748605,4017064⟩,
  ⟨3748554,4017017⟩,
  ⟨3748503,4016970⟩,
  ⟨3748452,4016923⟩,
  ⟨3748401,4016875⟩,
  ⟨3748350,4016828⟩,
  ⟨3748300,4016781⟩,
  ⟨3748249,4016734⟩,
  ⟨3748198,4016687⟩,
  ⟨3748147,4016640⟩,
  ⟨3748096,4016592⟩,
  ⟨3748045,4016545⟩,
  ⟨3747994,4016498⟩,
  ⟨3747943,4016451⟩,
  ⟨3747892,4016404⟩,
  ⟨3747841,4016357⟩,
  ⟨3747790,4016310⟩,
  ⟨3747739,4016262⟩,
  ⟨3747688,4016215⟩,
  ⟨3747637,4016168⟩,
  ⟨3747586,4016121⟩,
  ⟨3747536,4016074⟩,
  ⟨3747485,4016027⟩,
  ⟨3747434,4015980⟩,
  ⟨3747383,4015933⟩,
  ⟨3747332,4015885⟩,
  ⟨3747281,4015838⟩,
  ⟨3747230,4015791⟩
]

theorem screenB558500Block09984_10016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09984 screenB558500Boundary10016 screenB558500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9984 screenB558500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10016_10048 : List CellEndpoint := [
  ⟨3747179,4015744⟩,
  ⟨3747128,4015697⟩,
  ⟨3747078,4015650⟩,
  ⟨3747027,4015603⟩,
  ⟨3746976,4015556⟩,
  ⟨3746925,4015509⟩,
  ⟨3746874,4015462⟩,
  ⟨3746823,4015415⟩,
  ⟨3746773,4015368⟩,
  ⟨3746722,4015321⟩,
  ⟨3746671,4015274⟩,
  ⟨3746620,4015226⟩,
  ⟨3746569,4015179⟩,
  ⟨3746518,4015132⟩,
  ⟨3746468,4015085⟩,
  ⟨3746417,4015038⟩,
  ⟨3746366,4014991⟩,
  ⟨3746315,4014944⟩,
  ⟨3746264,4014897⟩,
  ⟨3746214,4014850⟩,
  ⟨3746163,4014803⟩,
  ⟨3746112,4014756⟩,
  ⟨3746061,4014709⟩,
  ⟨3746010,4014662⟩,
  ⟨3745960,4014615⟩,
  ⟨3745909,4014568⟩,
  ⟨3745858,4014521⟩,
  ⟨3745807,4014474⟩,
  ⟨3745757,4014427⟩,
  ⟨3745706,4014380⟩,
  ⟨3745655,4014333⟩,
  ⟨3745604,4014286⟩
]

theorem screenB558500Block10016_10048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10016 screenB558500Boundary10048 screenB558500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10016 screenB558500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10048_10080 : List CellEndpoint := [
  ⟨3745554,4014240⟩,
  ⟨3745503,4014193⟩,
  ⟨3745452,4014146⟩,
  ⟨3745402,4014099⟩,
  ⟨3745351,4014052⟩,
  ⟨3745300,4014005⟩,
  ⟨3745249,4013958⟩,
  ⟨3745199,4013911⟩,
  ⟨3745148,4013864⟩,
  ⟨3745097,4013817⟩,
  ⟨3745047,4013770⟩,
  ⟨3744996,4013723⟩,
  ⟨3744945,4013676⟩,
  ⟨3744894,4013629⟩,
  ⟨3744844,4013583⟩,
  ⟨3744793,4013536⟩,
  ⟨3744742,4013489⟩,
  ⟨3744692,4013442⟩,
  ⟨3744641,4013395⟩,
  ⟨3744590,4013348⟩,
  ⟨3744540,4013301⟩,
  ⟨3744489,4013254⟩,
  ⟨3744439,4013208⟩,
  ⟨3744388,4013161⟩,
  ⟨3744337,4013114⟩,
  ⟨3744287,4013067⟩,
  ⟨3744236,4013020⟩,
  ⟨3744185,4012973⟩,
  ⟨3744135,4012926⟩,
  ⟨3744084,4012880⟩,
  ⟨3744034,4012833⟩,
  ⟨3743983,4012786⟩
]

theorem screenB558500Block10048_10080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10048 screenB558500Boundary10080 screenB558500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10048 screenB558500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10080_10112 : List CellEndpoint := [
  ⟨3743932,4012739⟩,
  ⟨3743882,4012692⟩,
  ⟨3743831,4012646⟩,
  ⟨3743781,4012599⟩,
  ⟨3743730,4012552⟩,
  ⟨3743679,4012505⟩,
  ⟨3743629,4012458⟩,
  ⟨3743578,4012412⟩,
  ⟨3743528,4012365⟩,
  ⟨3743477,4012318⟩,
  ⟨3743427,4012271⟩,
  ⟨3743376,4012224⟩,
  ⟨3743325,4012178⟩,
  ⟨3743275,4012131⟩,
  ⟨3743224,4012084⟩,
  ⟨3743174,4012037⟩,
  ⟨3743123,4011991⟩,
  ⟨3743073,4011944⟩,
  ⟨3743022,4011897⟩,
  ⟨3742972,4011850⟩,
  ⟨3742921,4011804⟩,
  ⟨3742871,4011757⟩,
  ⟨3742820,4011710⟩,
  ⟨3742770,4011663⟩,
  ⟨3742719,4011617⟩,
  ⟨3742669,4011570⟩,
  ⟨3742618,4011523⟩,
  ⟨3742568,4011477⟩,
  ⟨3742517,4011430⟩,
  ⟨3742467,4011383⟩,
  ⟨3742416,4011336⟩,
  ⟨3742366,4011290⟩
]

theorem screenB558500Block10080_10112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10080 screenB558500Boundary10112 screenB558500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10080 screenB558500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10112_10144 : List CellEndpoint := [
  ⟨3742315,4011243⟩,
  ⟨3742265,4011196⟩,
  ⟨3742214,4011150⟩,
  ⟨3742164,4011103⟩,
  ⟨3742113,4011056⟩,
  ⟨3742063,4011010⟩,
  ⟨3742012,4010963⟩,
  ⟨3741962,4010916⟩,
  ⟨3741912,4010870⟩,
  ⟨3741861,4010823⟩,
  ⟨3741811,4010776⟩,
  ⟨3741760,4010730⟩,
  ⟨3741710,4010683⟩,
  ⟨3741659,4010636⟩,
  ⟨3741609,4010590⟩,
  ⟨3741559,4010543⟩,
  ⟨3741508,4010497⟩,
  ⟨3741458,4010450⟩,
  ⟨3741407,4010403⟩,
  ⟨3741357,4010357⟩,
  ⟨3741307,4010310⟩,
  ⟨3741256,4010263⟩,
  ⟨3741206,4010217⟩,
  ⟨3741155,4010170⟩,
  ⟨3741105,4010124⟩,
  ⟨3741055,4010077⟩,
  ⟨3741004,4010031⟩,
  ⟨3740954,4009984⟩,
  ⟨3740904,4009937⟩,
  ⟨3740853,4009891⟩,
  ⟨3740803,4009844⟩,
  ⟨3740752,4009798⟩
]

theorem screenB558500Block10112_10144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10112 screenB558500Boundary10144 screenB558500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10112 screenB558500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10144_10176 : List CellEndpoint := [
  ⟨3740702,4009751⟩,
  ⟨3740652,4009705⟩,
  ⟨3740601,4009658⟩,
  ⟨3740551,4009611⟩,
  ⟨3740501,4009565⟩,
  ⟨3740450,4009518⟩,
  ⟨3740400,4009472⟩,
  ⟨3740350,4009425⟩,
  ⟨3740300,4009379⟩,
  ⟨3740249,4009332⟩,
  ⟨3740199,4009286⟩,
  ⟨3740149,4009239⟩,
  ⟨3740098,4009193⟩,
  ⟨3740048,4009146⟩,
  ⟨3739998,4009100⟩,
  ⟨3739947,4009053⟩,
  ⟨3739897,4009007⟩,
  ⟨3739847,4008960⟩,
  ⟨3739797,4008914⟩,
  ⟨3739746,4008867⟩,
  ⟨3739696,4008821⟩,
  ⟨3739646,4008774⟩,
  ⟨3739596,4008728⟩,
  ⟨3739545,4008681⟩,
  ⟨3739495,4008635⟩,
  ⟨3739445,4008588⟩,
  ⟨3739395,4008542⟩,
  ⟨3739344,4008496⟩,
  ⟨3739294,4008449⟩,
  ⟨3739244,4008403⟩,
  ⟨3739194,4008356⟩,
  ⟨3739144,4008310⟩
]

theorem screenB558500Block10144_10176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10144 screenB558500Boundary10176 screenB558500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10144 screenB558500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10176_10208 : List CellEndpoint := [
  ⟨3739093,4008263⟩,
  ⟨3739043,4008217⟩,
  ⟨3738993,4008171⟩,
  ⟨3738943,4008124⟩,
  ⟨3738893,4008078⟩,
  ⟨3738842,4008031⟩,
  ⟨3738792,4007985⟩,
  ⟨3738742,4007939⟩,
  ⟨3738692,4007892⟩,
  ⟨3738642,4007846⟩,
  ⟨3738592,4007799⟩,
  ⟨3738541,4007753⟩,
  ⟨3738491,4007707⟩,
  ⟨3738441,4007660⟩,
  ⟨3738391,4007614⟩,
  ⟨3738341,4007567⟩,
  ⟨3738291,4007521⟩,
  ⟨3738240,4007475⟩,
  ⟨3738190,4007428⟩,
  ⟨3738140,4007382⟩,
  ⟨3738090,4007336⟩,
  ⟨3738040,4007289⟩,
  ⟨3737990,4007243⟩,
  ⟨3737940,4007197⟩,
  ⟨3737889,4007150⟩,
  ⟨3737839,4007104⟩,
  ⟨3737789,4007058⟩,
  ⟨3737739,4007011⟩,
  ⟨3737689,4006965⟩,
  ⟨3737639,4006919⟩,
  ⟨3737589,4006872⟩,
  ⟨3737539,4006826⟩
]

theorem screenB558500Block10176_10208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10176 screenB558500Boundary10208 screenB558500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10176 screenB558500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows10208_10240 : List CellEndpoint := [
  ⟨3737489,4006780⟩,
  ⟨3737439,4006734⟩,
  ⟨3737389,4006687⟩,
  ⟨3737338,4006641⟩,
  ⟨3737288,4006595⟩,
  ⟨3737238,4006548⟩,
  ⟨3737188,4006502⟩,
  ⟨3737138,4006456⟩,
  ⟨3737088,4006410⟩,
  ⟨3737038,4006363⟩,
  ⟨3736988,4006317⟩,
  ⟨3736938,4006271⟩,
  ⟨3736888,4006225⟩,
  ⟨3736838,4006178⟩,
  ⟨3736788,4006132⟩,
  ⟨3736738,4006086⟩,
  ⟨3736688,4006040⟩,
  ⟨3736638,4005993⟩,
  ⟨3736588,4005947⟩,
  ⟨3736538,4005901⟩,
  ⟨3736488,4005855⟩,
  ⟨3736438,4005809⟩,
  ⟨3736388,4005762⟩,
  ⟨3736338,4005716⟩,
  ⟨3736288,4005670⟩,
  ⟨3736238,4005624⟩,
  ⟨3736188,4005578⟩,
  ⟨3736138,4005531⟩,
  ⟨3736088,4005485⟩,
  ⟨3736038,4005439⟩,
  ⟨3735988,4005393⟩,
  ⟨3735938,4005347⟩
]

theorem screenB558500Block10208_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10208 screenB558500Boundary10240 screenB558500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 10208 screenB558500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09216_09280 : List CellEndpoint := screenB558500Rows09216_09248++screenB558500Rows09248_09280
theorem screenB558500Block09216_09280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary09280 screenB558500Rows09216_09280 :=
  screenB558500Block09216_09248.append screenB558500Block09248_09280

def screenB558500Rows09280_09344 : List CellEndpoint := screenB558500Rows09280_09312++screenB558500Rows09312_09344
theorem screenB558500Block09280_09344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09280 screenB558500Boundary09344 screenB558500Rows09280_09344 :=
  screenB558500Block09280_09312.append screenB558500Block09312_09344

def screenB558500Rows09216_09344 : List CellEndpoint := screenB558500Rows09216_09280++screenB558500Rows09280_09344
theorem screenB558500Block09216_09344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary09344 screenB558500Rows09216_09344 :=
  screenB558500Block09216_09280.append screenB558500Block09280_09344

def screenB558500Rows09344_09408 : List CellEndpoint := screenB558500Rows09344_09376++screenB558500Rows09376_09408
theorem screenB558500Block09344_09408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09344 screenB558500Boundary09408 screenB558500Rows09344_09408 :=
  screenB558500Block09344_09376.append screenB558500Block09376_09408

def screenB558500Rows09408_09472 : List CellEndpoint := screenB558500Rows09408_09440++screenB558500Rows09440_09472
theorem screenB558500Block09408_09472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09408 screenB558500Boundary09472 screenB558500Rows09408_09472 :=
  screenB558500Block09408_09440.append screenB558500Block09440_09472

def screenB558500Rows09344_09472 : List CellEndpoint := screenB558500Rows09344_09408++screenB558500Rows09408_09472
theorem screenB558500Block09344_09472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09344 screenB558500Boundary09472 screenB558500Rows09344_09472 :=
  screenB558500Block09344_09408.append screenB558500Block09408_09472

def screenB558500Rows09216_09472 : List CellEndpoint := screenB558500Rows09216_09344++screenB558500Rows09344_09472
theorem screenB558500Block09216_09472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary09472 screenB558500Rows09216_09472 :=
  screenB558500Block09216_09344.append screenB558500Block09344_09472

def screenB558500Rows09472_09536 : List CellEndpoint := screenB558500Rows09472_09504++screenB558500Rows09504_09536
theorem screenB558500Block09472_09536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09472 screenB558500Boundary09536 screenB558500Rows09472_09536 :=
  screenB558500Block09472_09504.append screenB558500Block09504_09536

def screenB558500Rows09536_09600 : List CellEndpoint := screenB558500Rows09536_09568++screenB558500Rows09568_09600
theorem screenB558500Block09536_09600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09536 screenB558500Boundary09600 screenB558500Rows09536_09600 :=
  screenB558500Block09536_09568.append screenB558500Block09568_09600

def screenB558500Rows09472_09600 : List CellEndpoint := screenB558500Rows09472_09536++screenB558500Rows09536_09600
theorem screenB558500Block09472_09600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09472 screenB558500Boundary09600 screenB558500Rows09472_09600 :=
  screenB558500Block09472_09536.append screenB558500Block09536_09600

def screenB558500Rows09600_09664 : List CellEndpoint := screenB558500Rows09600_09632++screenB558500Rows09632_09664
theorem screenB558500Block09600_09664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09600 screenB558500Boundary09664 screenB558500Rows09600_09664 :=
  screenB558500Block09600_09632.append screenB558500Block09632_09664

def screenB558500Rows09664_09728 : List CellEndpoint := screenB558500Rows09664_09696++screenB558500Rows09696_09728
theorem screenB558500Block09664_09728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09664 screenB558500Boundary09728 screenB558500Rows09664_09728 :=
  screenB558500Block09664_09696.append screenB558500Block09696_09728

def screenB558500Rows09600_09728 : List CellEndpoint := screenB558500Rows09600_09664++screenB558500Rows09664_09728
theorem screenB558500Block09600_09728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09600 screenB558500Boundary09728 screenB558500Rows09600_09728 :=
  screenB558500Block09600_09664.append screenB558500Block09664_09728

def screenB558500Rows09472_09728 : List CellEndpoint := screenB558500Rows09472_09600++screenB558500Rows09600_09728
theorem screenB558500Block09472_09728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09472 screenB558500Boundary09728 screenB558500Rows09472_09728 :=
  screenB558500Block09472_09600.append screenB558500Block09600_09728

def screenB558500Rows09216_09728 : List CellEndpoint := screenB558500Rows09216_09472++screenB558500Rows09472_09728
theorem screenB558500Block09216_09728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary09728 screenB558500Rows09216_09728 :=
  screenB558500Block09216_09472.append screenB558500Block09472_09728

def screenB558500Rows09728_09792 : List CellEndpoint := screenB558500Rows09728_09760++screenB558500Rows09760_09792
theorem screenB558500Block09728_09792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09728 screenB558500Boundary09792 screenB558500Rows09728_09792 :=
  screenB558500Block09728_09760.append screenB558500Block09760_09792

def screenB558500Rows09792_09856 : List CellEndpoint := screenB558500Rows09792_09824++screenB558500Rows09824_09856
theorem screenB558500Block09792_09856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09792 screenB558500Boundary09856 screenB558500Rows09792_09856 :=
  screenB558500Block09792_09824.append screenB558500Block09824_09856

def screenB558500Rows09728_09856 : List CellEndpoint := screenB558500Rows09728_09792++screenB558500Rows09792_09856
theorem screenB558500Block09728_09856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09728 screenB558500Boundary09856 screenB558500Rows09728_09856 :=
  screenB558500Block09728_09792.append screenB558500Block09792_09856

def screenB558500Rows09856_09920 : List CellEndpoint := screenB558500Rows09856_09888++screenB558500Rows09888_09920
theorem screenB558500Block09856_09920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09856 screenB558500Boundary09920 screenB558500Rows09856_09920 :=
  screenB558500Block09856_09888.append screenB558500Block09888_09920

def screenB558500Rows09920_09984 : List CellEndpoint := screenB558500Rows09920_09952++screenB558500Rows09952_09984
theorem screenB558500Block09920_09984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09920 screenB558500Boundary09984 screenB558500Rows09920_09984 :=
  screenB558500Block09920_09952.append screenB558500Block09952_09984

def screenB558500Rows09856_09984 : List CellEndpoint := screenB558500Rows09856_09920++screenB558500Rows09920_09984
theorem screenB558500Block09856_09984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09856 screenB558500Boundary09984 screenB558500Rows09856_09984 :=
  screenB558500Block09856_09920.append screenB558500Block09920_09984

def screenB558500Rows09728_09984 : List CellEndpoint := screenB558500Rows09728_09856++screenB558500Rows09856_09984
theorem screenB558500Block09728_09984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09728 screenB558500Boundary09984 screenB558500Rows09728_09984 :=
  screenB558500Block09728_09856.append screenB558500Block09856_09984

def screenB558500Rows09984_10048 : List CellEndpoint := screenB558500Rows09984_10016++screenB558500Rows10016_10048
theorem screenB558500Block09984_10048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09984 screenB558500Boundary10048 screenB558500Rows09984_10048 :=
  screenB558500Block09984_10016.append screenB558500Block10016_10048

def screenB558500Rows10048_10112 : List CellEndpoint := screenB558500Rows10048_10080++screenB558500Rows10080_10112
theorem screenB558500Block10048_10112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10048 screenB558500Boundary10112 screenB558500Rows10048_10112 :=
  screenB558500Block10048_10080.append screenB558500Block10080_10112

def screenB558500Rows09984_10112 : List CellEndpoint := screenB558500Rows09984_10048++screenB558500Rows10048_10112
theorem screenB558500Block09984_10112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09984 screenB558500Boundary10112 screenB558500Rows09984_10112 :=
  screenB558500Block09984_10048.append screenB558500Block10048_10112

def screenB558500Rows10112_10176 : List CellEndpoint := screenB558500Rows10112_10144++screenB558500Rows10144_10176
theorem screenB558500Block10112_10176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10112 screenB558500Boundary10176 screenB558500Rows10112_10176 :=
  screenB558500Block10112_10144.append screenB558500Block10144_10176

def screenB558500Rows10176_10240 : List CellEndpoint := screenB558500Rows10176_10208++screenB558500Rows10208_10240
theorem screenB558500Block10176_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10176 screenB558500Boundary10240 screenB558500Rows10176_10240 :=
  screenB558500Block10176_10208.append screenB558500Block10208_10240

def screenB558500Rows10112_10240 : List CellEndpoint := screenB558500Rows10112_10176++screenB558500Rows10176_10240
theorem screenB558500Block10112_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10112 screenB558500Boundary10240 screenB558500Rows10112_10240 :=
  screenB558500Block10112_10176.append screenB558500Block10176_10240

def screenB558500Rows09984_10240 : List CellEndpoint := screenB558500Rows09984_10112++screenB558500Rows10112_10240
theorem screenB558500Block09984_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09984 screenB558500Boundary10240 screenB558500Rows09984_10240 :=
  screenB558500Block09984_10112.append screenB558500Block10112_10240

def screenB558500Rows09728_10240 : List CellEndpoint := screenB558500Rows09728_09984++screenB558500Rows09984_10240
theorem screenB558500Block09728_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09728 screenB558500Boundary10240 screenB558500Rows09728_10240 :=
  screenB558500Block09728_09984.append screenB558500Block09984_10240

def screenB558500Rows09216_10240 : List CellEndpoint := screenB558500Rows09216_09728++screenB558500Rows09728_10240
theorem screenB558500Block09216_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09216 screenB558500Boundary10240 screenB558500Rows09216_10240 :=
  screenB558500Block09216_09728.append screenB558500Block09728_10240

end V8.RealModel.ScreenGrid
