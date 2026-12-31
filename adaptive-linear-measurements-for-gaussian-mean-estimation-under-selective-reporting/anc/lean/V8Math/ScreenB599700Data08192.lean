import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows08192_08224 : List CellEndpoint := [
  ⟨3865502,4126106⟩,
  ⟨3865442,4126050⟩,
  ⟨3865382,4125993⟩,
  ⟨3865322,4125937⟩,
  ⟨3865262,4125881⟩,
  ⟨3865202,4125825⟩,
  ⟨3865143,4125769⟩,
  ⟨3865083,4125713⟩,
  ⟨3865023,4125657⟩,
  ⟨3864963,4125600⟩,
  ⟨3864903,4125544⟩,
  ⟨3864844,4125488⟩,
  ⟨3864784,4125432⟩,
  ⟨3864724,4125376⟩,
  ⟨3864664,4125320⟩,
  ⟨3864604,4125264⟩,
  ⟨3864545,4125208⟩,
  ⟨3864485,4125152⟩,
  ⟨3864425,4125096⟩,
  ⟨3864365,4125039⟩,
  ⟨3864306,4124983⟩,
  ⟨3864246,4124927⟩,
  ⟨3864186,4124871⟩,
  ⟨3864127,4124815⟩,
  ⟨3864067,4124759⟩,
  ⟨3864007,4124703⟩,
  ⟨3863947,4124647⟩,
  ⟨3863888,4124591⟩,
  ⟨3863828,4124535⟩,
  ⟨3863768,4124479⟩,
  ⟨3863709,4124423⟩,
  ⟨3863649,4124367⟩
]

theorem screenB599700Block08192_08224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary08224 screenB599700Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8192 screenB599700Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08224_08256 : List CellEndpoint := [
  ⟨3863589,4124311⟩,
  ⟨3863530,4124255⟩,
  ⟨3863470,4124199⟩,
  ⟨3863410,4124143⟩,
  ⟨3863351,4124087⟩,
  ⟨3863291,4124031⟩,
  ⟨3863232,4123975⟩,
  ⟨3863172,4123920⟩,
  ⟨3863112,4123864⟩,
  ⟨3863053,4123808⟩,
  ⟨3862993,4123752⟩,
  ⟨3862934,4123696⟩,
  ⟨3862874,4123640⟩,
  ⟨3862814,4123584⟩,
  ⟨3862755,4123528⟩,
  ⟨3862695,4123472⟩,
  ⟨3862636,4123416⟩,
  ⟨3862576,4123360⟩,
  ⟨3862517,4123305⟩,
  ⟨3862457,4123249⟩,
  ⟨3862397,4123193⟩,
  ⟨3862338,4123137⟩,
  ⟨3862278,4123081⟩,
  ⟨3862219,4123025⟩,
  ⟨3862159,4122969⟩,
  ⟨3862100,4122914⟩,
  ⟨3862040,4122858⟩,
  ⟨3861981,4122802⟩,
  ⟨3861921,4122746⟩,
  ⟨3861862,4122690⟩,
  ⟨3861802,4122635⟩,
  ⟨3861743,4122579⟩
]

theorem screenB599700Block08224_08256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08224 screenB599700Boundary08256 screenB599700Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8224 screenB599700Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08256_08288 : List CellEndpoint := [
  ⟨3861684,4122523⟩,
  ⟨3861624,4122467⟩,
  ⟨3861565,4122411⟩,
  ⟨3861505,4122356⟩,
  ⟨3861446,4122300⟩,
  ⟨3861386,4122244⟩,
  ⟨3861327,4122188⟩,
  ⟨3861268,4122133⟩,
  ⟨3861208,4122077⟩,
  ⟨3861149,4122021⟩,
  ⟨3861089,4121965⟩,
  ⟨3861030,4121910⟩,
  ⟨3860971,4121854⟩,
  ⟨3860911,4121798⟩,
  ⟨3860852,4121743⟩,
  ⟨3860792,4121687⟩,
  ⟨3860733,4121631⟩,
  ⟨3860674,4121576⟩,
  ⟨3860614,4121520⟩,
  ⟨3860555,4121464⟩,
  ⟨3860496,4121409⟩,
  ⟨3860436,4121353⟩,
  ⟨3860377,4121297⟩,
  ⟨3860318,4121242⟩,
  ⟨3860258,4121186⟩,
  ⟨3860199,4121130⟩,
  ⟨3860140,4121075⟩,
  ⟨3860081,4121019⟩,
  ⟨3860021,4120963⟩,
  ⟨3859962,4120908⟩,
  ⟨3859903,4120852⟩,
  ⟨3859843,4120797⟩
]

theorem screenB599700Block08256_08288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08256 screenB599700Boundary08288 screenB599700Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8256 screenB599700Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08288_08320 : List CellEndpoint := [
  ⟨3859784,4120741⟩,
  ⟨3859725,4120685⟩,
  ⟨3859666,4120630⟩,
  ⟨3859606,4120574⟩,
  ⟨3859547,4120519⟩,
  ⟨3859488,4120463⟩,
  ⟨3859429,4120408⟩,
  ⟨3859370,4120352⟩,
  ⟨3859310,4120296⟩,
  ⟨3859251,4120241⟩,
  ⟨3859192,4120185⟩,
  ⟨3859133,4120130⟩,
  ⟨3859074,4120074⟩,
  ⟨3859014,4120019⟩,
  ⟨3858955,4119963⟩,
  ⟨3858896,4119908⟩,
  ⟨3858837,4119852⟩,
  ⟨3858778,4119797⟩,
  ⟨3858719,4119741⟩,
  ⟨3858659,4119686⟩,
  ⟨3858600,4119630⟩,
  ⟨3858541,4119575⟩,
  ⟨3858482,4119519⟩,
  ⟨3858423,4119464⟩,
  ⟨3858364,4119409⟩,
  ⟨3858305,4119353⟩,
  ⟨3858246,4119298⟩,
  ⟨3858186,4119242⟩,
  ⟨3858127,4119187⟩,
  ⟨3858068,4119131⟩,
  ⟨3858009,4119076⟩,
  ⟨3857950,4119021⟩
]

theorem screenB599700Block08288_08320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08288 screenB599700Boundary08320 screenB599700Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8288 screenB599700Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08320_08352 : List CellEndpoint := [
  ⟨3857891,4118965⟩,
  ⟨3857832,4118910⟩,
  ⟨3857773,4118854⟩,
  ⟨3857714,4118799⟩,
  ⟨3857655,4118744⟩,
  ⟨3857596,4118688⟩,
  ⟨3857537,4118633⟩,
  ⟨3857478,4118577⟩,
  ⟨3857419,4118522⟩,
  ⟨3857360,4118467⟩,
  ⟨3857301,4118411⟩,
  ⟨3857242,4118356⟩,
  ⟨3857183,4118301⟩,
  ⟨3857124,4118245⟩,
  ⟨3857065,4118190⟩,
  ⟨3857006,4118135⟩,
  ⟨3856947,4118080⟩,
  ⟨3856888,4118024⟩,
  ⟨3856829,4117969⟩,
  ⟨3856770,4117914⟩,
  ⟨3856711,4117858⟩,
  ⟨3856652,4117803⟩,
  ⟨3856593,4117748⟩,
  ⟨3856534,4117693⟩,
  ⟨3856475,4117637⟩,
  ⟨3856416,4117582⟩,
  ⟨3856357,4117527⟩,
  ⟨3856298,4117472⟩,
  ⟨3856240,4117416⟩,
  ⟨3856181,4117361⟩,
  ⟨3856122,4117306⟩,
  ⟨3856063,4117251⟩
]

theorem screenB599700Block08320_08352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08320 screenB599700Boundary08352 screenB599700Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8320 screenB599700Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08352_08384 : List CellEndpoint := [
  ⟨3856004,4117195⟩,
  ⟨3855945,4117140⟩,
  ⟨3855886,4117085⟩,
  ⟨3855827,4117030⟩,
  ⟨3855769,4116975⟩,
  ⟨3855710,4116919⟩,
  ⟨3855651,4116864⟩,
  ⟨3855592,4116809⟩,
  ⟨3855533,4116754⟩,
  ⟨3855474,4116699⟩,
  ⟨3855416,4116644⟩,
  ⟨3855357,4116588⟩,
  ⟨3855298,4116533⟩,
  ⟨3855239,4116478⟩,
  ⟨3855180,4116423⟩,
  ⟨3855122,4116368⟩,
  ⟨3855063,4116313⟩,
  ⟨3855004,4116258⟩,
  ⟨3854945,4116203⟩,
  ⟨3854887,4116148⟩,
  ⟨3854828,4116092⟩,
  ⟨3854769,4116037⟩,
  ⟨3854710,4115982⟩,
  ⟨3854652,4115927⟩,
  ⟨3854593,4115872⟩,
  ⟨3854534,4115817⟩,
  ⟨3854475,4115762⟩,
  ⟨3854417,4115707⟩,
  ⟨3854358,4115652⟩,
  ⟨3854299,4115597⟩,
  ⟨3854241,4115542⟩,
  ⟨3854182,4115487⟩
]

theorem screenB599700Block08352_08384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08352 screenB599700Boundary08384 screenB599700Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8352 screenB599700Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08384_08416 : List CellEndpoint := [
  ⟨3854123,4115432⟩,
  ⟨3854065,4115377⟩,
  ⟨3854006,4115322⟩,
  ⟨3853947,4115267⟩,
  ⟨3853889,4115212⟩,
  ⟨3853830,4115157⟩,
  ⟨3853771,4115102⟩,
  ⟨3853713,4115047⟩,
  ⟨3853654,4114992⟩,
  ⟨3853595,4114937⟩,
  ⟨3853537,4114882⟩,
  ⟨3853478,4114827⟩,
  ⟨3853420,4114772⟩,
  ⟨3853361,4114717⟩,
  ⟨3853302,4114662⟩,
  ⟨3853244,4114607⟩,
  ⟨3853185,4114552⟩,
  ⟨3853127,4114497⟩,
  ⟨3853068,4114442⟩,
  ⟨3853010,4114387⟩,
  ⟨3852951,4114333⟩,
  ⟨3852892,4114278⟩,
  ⟨3852834,4114223⟩,
  ⟨3852775,4114168⟩,
  ⟨3852717,4114113⟩,
  ⟨3852658,4114058⟩,
  ⟨3852600,4114003⟩,
  ⟨3852541,4113948⟩,
  ⟨3852483,4113894⟩,
  ⟨3852424,4113839⟩,
  ⟨3852366,4113784⟩,
  ⟨3852307,4113729⟩
]

theorem screenB599700Block08384_08416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08384 screenB599700Boundary08416 screenB599700Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8384 screenB599700Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08416_08448 : List CellEndpoint := [
  ⟨3852249,4113674⟩,
  ⟨3852190,4113619⟩,
  ⟨3852132,4113565⟩,
  ⟨3852073,4113510⟩,
  ⟨3852015,4113455⟩,
  ⟨3851956,4113400⟩,
  ⟨3851898,4113345⟩,
  ⟨3851840,4113291⟩,
  ⟨3851781,4113236⟩,
  ⟨3851723,4113181⟩,
  ⟨3851664,4113126⟩,
  ⟨3851606,4113071⟩,
  ⟨3851547,4113017⟩,
  ⟨3851489,4112962⟩,
  ⟨3851431,4112907⟩,
  ⟨3851372,4112852⟩,
  ⟨3851314,4112798⟩,
  ⟨3851255,4112743⟩,
  ⟨3851197,4112688⟩,
  ⟨3851139,4112633⟩,
  ⟨3851080,4112579⟩,
  ⟨3851022,4112524⟩,
  ⟨3850963,4112469⟩,
  ⟨3850905,4112415⟩,
  ⟨3850847,4112360⟩,
  ⟨3850788,4112305⟩,
  ⟨3850730,4112251⟩,
  ⟨3850672,4112196⟩,
  ⟨3850613,4112141⟩,
  ⟨3850555,4112087⟩,
  ⟨3850497,4112032⟩,
  ⟨3850438,4111977⟩
]

theorem screenB599700Block08416_08448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08416 screenB599700Boundary08448 screenB599700Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8416 screenB599700Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08448_08480 : List CellEndpoint := [
  ⟨3850380,4111923⟩,
  ⟨3850322,4111868⟩,
  ⟨3850264,4111813⟩,
  ⟨3850205,4111759⟩,
  ⟨3850147,4111704⟩,
  ⟨3850089,4111649⟩,
  ⟨3850030,4111595⟩,
  ⟨3849972,4111540⟩,
  ⟨3849914,4111486⟩,
  ⟨3849856,4111431⟩,
  ⟨3849797,4111376⟩,
  ⟨3849739,4111322⟩,
  ⟨3849681,4111267⟩,
  ⟨3849623,4111213⟩,
  ⟨3849564,4111158⟩,
  ⟨3849506,4111104⟩,
  ⟨3849448,4111049⟩,
  ⟨3849390,4110994⟩,
  ⟨3849332,4110940⟩,
  ⟨3849273,4110885⟩,
  ⟨3849215,4110831⟩,
  ⟨3849157,4110776⟩,
  ⟨3849099,4110722⟩,
  ⟨3849041,4110667⟩,
  ⟨3848983,4110613⟩,
  ⟨3848924,4110558⟩,
  ⟨3848866,4110504⟩,
  ⟨3848808,4110449⟩,
  ⟨3848750,4110395⟩,
  ⟨3848692,4110340⟩,
  ⟨3848634,4110286⟩,
  ⟨3848576,4110231⟩
]

theorem screenB599700Block08448_08480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08448 screenB599700Boundary08480 screenB599700Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8448 screenB599700Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08480_08512 : List CellEndpoint := [
  ⟨3848518,4110177⟩,
  ⟨3848459,4110122⟩,
  ⟨3848401,4110068⟩,
  ⟨3848343,4110014⟩,
  ⟨3848285,4109959⟩,
  ⟨3848227,4109905⟩,
  ⟨3848169,4109850⟩,
  ⟨3848111,4109796⟩,
  ⟨3848053,4109741⟩,
  ⟨3847995,4109687⟩,
  ⟨3847937,4109633⟩,
  ⟨3847879,4109578⟩,
  ⟨3847821,4109524⟩,
  ⟨3847763,4109469⟩,
  ⟨3847705,4109415⟩,
  ⟨3847647,4109361⟩,
  ⟨3847589,4109306⟩,
  ⟨3847531,4109252⟩,
  ⟨3847472,4109198⟩,
  ⟨3847414,4109143⟩,
  ⟨3847356,4109089⟩,
  ⟨3847299,4109035⟩,
  ⟨3847241,4108980⟩,
  ⟨3847183,4108926⟩,
  ⟨3847125,4108872⟩,
  ⟨3847067,4108817⟩,
  ⟨3847009,4108763⟩,
  ⟨3846951,4108709⟩,
  ⟨3846893,4108654⟩,
  ⟨3846835,4108600⟩,
  ⟨3846777,4108546⟩,
  ⟨3846719,4108491⟩
]

theorem screenB599700Block08480_08512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08480 screenB599700Boundary08512 screenB599700Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8480 screenB599700Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08512_08544 : List CellEndpoint := [
  ⟨3846661,4108437⟩,
  ⟨3846603,4108383⟩,
  ⟨3846545,4108329⟩,
  ⟨3846487,4108274⟩,
  ⟨3846429,4108220⟩,
  ⟨3846371,4108166⟩,
  ⟨3846314,4108112⟩,
  ⟨3846256,4108057⟩,
  ⟨3846198,4108003⟩,
  ⟨3846140,4107949⟩,
  ⟨3846082,4107895⟩,
  ⟨3846024,4107840⟩,
  ⟨3845966,4107786⟩,
  ⟨3845909,4107732⟩,
  ⟨3845851,4107678⟩,
  ⟨3845793,4107624⟩,
  ⟨3845735,4107570⟩,
  ⟨3845677,4107515⟩,
  ⟨3845619,4107461⟩,
  ⟨3845562,4107407⟩,
  ⟨3845504,4107353⟩,
  ⟨3845446,4107299⟩,
  ⟨3845388,4107244⟩,
  ⟨3845330,4107190⟩,
  ⟨3845273,4107136⟩,
  ⟨3845215,4107082⟩,
  ⟨3845157,4107028⟩,
  ⟨3845099,4106974⟩,
  ⟨3845042,4106920⟩,
  ⟨3844984,4106866⟩,
  ⟨3844926,4106811⟩,
  ⟨3844868,4106757⟩
]

theorem screenB599700Block08512_08544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08512 screenB599700Boundary08544 screenB599700Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8512 screenB599700Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08544_08576 : List CellEndpoint := [
  ⟨3844811,4106703⟩,
  ⟨3844753,4106649⟩,
  ⟨3844695,4106595⟩,
  ⟨3844637,4106541⟩,
  ⟨3844580,4106487⟩,
  ⟨3844522,4106433⟩,
  ⟨3844464,4106379⟩,
  ⟨3844406,4106325⟩,
  ⟨3844349,4106271⟩,
  ⟨3844291,4106217⟩,
  ⟨3844233,4106163⟩,
  ⟨3844176,4106109⟩,
  ⟨3844118,4106055⟩,
  ⟨3844060,4106001⟩,
  ⟨3844003,4105947⟩,
  ⟨3843945,4105893⟩,
  ⟨3843887,4105839⟩,
  ⟨3843830,4105785⟩,
  ⟨3843772,4105731⟩,
  ⟨3843714,4105677⟩,
  ⟨3843657,4105623⟩,
  ⟨3843599,4105569⟩,
  ⟨3843542,4105515⟩,
  ⟨3843484,4105461⟩,
  ⟨3843426,4105407⟩,
  ⟨3843369,4105353⟩,
  ⟨3843311,4105299⟩,
  ⟨3843253,4105245⟩,
  ⟨3843196,4105191⟩,
  ⟨3843138,4105137⟩,
  ⟨3843081,4105083⟩,
  ⟨3843023,4105029⟩
]

theorem screenB599700Block08544_08576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08544 screenB599700Boundary08576 screenB599700Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8544 screenB599700Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08576_08608 : List CellEndpoint := [
  ⟨3842966,4104975⟩,
  ⟨3842908,4104921⟩,
  ⟨3842851,4104867⟩,
  ⟨3842793,4104814⟩,
  ⟨3842735,4104760⟩,
  ⟨3842678,4104706⟩,
  ⟨3842620,4104652⟩,
  ⟨3842563,4104598⟩,
  ⟨3842505,4104544⟩,
  ⟨3842448,4104490⟩,
  ⟨3842390,4104436⟩,
  ⟨3842333,4104383⟩,
  ⟨3842275,4104329⟩,
  ⟨3842218,4104275⟩,
  ⟨3842160,4104221⟩,
  ⟨3842103,4104167⟩,
  ⟨3842045,4104113⟩,
  ⟨3841988,4104060⟩,
  ⟨3841930,4104006⟩,
  ⟨3841873,4103952⟩,
  ⟨3841816,4103898⟩,
  ⟨3841758,4103844⟩,
  ⟨3841701,4103791⟩,
  ⟨3841643,4103737⟩,
  ⟨3841586,4103683⟩,
  ⟨3841528,4103629⟩,
  ⟨3841471,4103575⟩,
  ⟨3841414,4103522⟩,
  ⟨3841356,4103468⟩,
  ⟨3841299,4103414⟩,
  ⟨3841241,4103360⟩,
  ⟨3841184,4103307⟩
]

theorem screenB599700Block08576_08608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08576 screenB599700Boundary08608 screenB599700Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8576 screenB599700Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08608_08640 : List CellEndpoint := [
  ⟨3841127,4103253⟩,
  ⟨3841069,4103199⟩,
  ⟨3841012,4103145⟩,
  ⟨3840955,4103092⟩,
  ⟨3840897,4103038⟩,
  ⟨3840840,4102984⟩,
  ⟨3840783,4102931⟩,
  ⟨3840725,4102877⟩,
  ⟨3840668,4102823⟩,
  ⟨3840611,4102770⟩,
  ⟨3840553,4102716⟩,
  ⟨3840496,4102662⟩,
  ⟨3840439,4102609⟩,
  ⟨3840381,4102555⟩,
  ⟨3840324,4102501⟩,
  ⟨3840267,4102448⟩,
  ⟨3840210,4102394⟩,
  ⟨3840152,4102340⟩,
  ⟨3840095,4102287⟩,
  ⟨3840038,4102233⟩,
  ⟨3839980,4102179⟩,
  ⟨3839923,4102126⟩,
  ⟨3839866,4102072⟩,
  ⟨3839809,4102019⟩,
  ⟨3839751,4101965⟩,
  ⟨3839694,4101911⟩,
  ⟨3839637,4101858⟩,
  ⟨3839580,4101804⟩,
  ⟨3839523,4101751⟩,
  ⟨3839465,4101697⟩,
  ⟨3839408,4101644⟩,
  ⟨3839351,4101590⟩
]

theorem screenB599700Block08608_08640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08608 screenB599700Boundary08640 screenB599700Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8608 screenB599700Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08640_08672 : List CellEndpoint := [
  ⟨3839294,4101536⟩,
  ⟨3839237,4101483⟩,
  ⟨3839179,4101429⟩,
  ⟨3839122,4101376⟩,
  ⟨3839065,4101322⟩,
  ⟨3839008,4101269⟩,
  ⟨3838951,4101215⟩,
  ⟨3838894,4101162⟩,
  ⟨3838836,4101108⟩,
  ⟨3838779,4101055⟩,
  ⟨3838722,4101001⟩,
  ⟨3838665,4100948⟩,
  ⟨3838608,4100894⟩,
  ⟨3838551,4100841⟩,
  ⟨3838494,4100787⟩,
  ⟨3838437,4100734⟩,
  ⟨3838380,4100680⟩,
  ⟨3838322,4100627⟩,
  ⟨3838265,4100573⟩,
  ⟨3838208,4100520⟩,
  ⟨3838151,4100466⟩,
  ⟨3838094,4100413⟩,
  ⟨3838037,4100360⟩,
  ⟨3837980,4100306⟩,
  ⟨3837923,4100253⟩,
  ⟨3837866,4100199⟩,
  ⟨3837809,4100146⟩,
  ⟨3837752,4100092⟩,
  ⟨3837695,4100039⟩,
  ⟨3837638,4099986⟩,
  ⟨3837581,4099932⟩,
  ⟨3837524,4099879⟩
]

theorem screenB599700Block08640_08672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08640 screenB599700Boundary08672 screenB599700Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8640 screenB599700Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08672_08704 : List CellEndpoint := [
  ⟨3837466,4099826⟩,
  ⟨3837409,4099772⟩,
  ⟨3837352,4099719⟩,
  ⟨3837295,4099665⟩,
  ⟨3837238,4099612⟩,
  ⟨3837181,4099559⟩,
  ⟨3837124,4099505⟩,
  ⟨3837067,4099452⟩,
  ⟨3837010,4099399⟩,
  ⟨3836954,4099345⟩,
  ⟨3836897,4099292⟩,
  ⟨3836840,4099239⟩,
  ⟨3836783,4099185⟩,
  ⟨3836726,4099132⟩,
  ⟨3836669,4099079⟩,
  ⟨3836612,4099026⟩,
  ⟨3836555,4098972⟩,
  ⟨3836498,4098919⟩,
  ⟨3836441,4098866⟩,
  ⟨3836384,4098812⟩,
  ⟨3836327,4098759⟩,
  ⟨3836270,4098706⟩,
  ⟨3836213,4098653⟩,
  ⟨3836156,4098599⟩,
  ⟨3836100,4098546⟩,
  ⟨3836043,4098493⟩,
  ⟨3835986,4098440⟩,
  ⟨3835929,4098386⟩,
  ⟨3835872,4098333⟩,
  ⟨3835815,4098280⟩,
  ⟨3835758,4098227⟩,
  ⟨3835702,4098174⟩
]

theorem screenB599700Block08672_08704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08672 screenB599700Boundary08704 screenB599700Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8672 screenB599700Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08704_08736 : List CellEndpoint := [
  ⟨3835645,4098120⟩,
  ⟨3835588,4098067⟩,
  ⟨3835531,4098014⟩,
  ⟨3835474,4097961⟩,
  ⟨3835417,4097908⟩,
  ⟨3835361,4097854⟩,
  ⟨3835304,4097801⟩,
  ⟨3835247,4097748⟩,
  ⟨3835190,4097695⟩,
  ⟨3835133,4097642⟩,
  ⟨3835077,4097589⟩,
  ⟨3835020,4097536⟩,
  ⟨3834963,4097482⟩,
  ⟨3834906,4097429⟩,
  ⟨3834849,4097376⟩,
  ⟨3834793,4097323⟩,
  ⟨3834736,4097270⟩,
  ⟨3834679,4097217⟩,
  ⟨3834623,4097164⟩,
  ⟨3834566,4097111⟩,
  ⟨3834509,4097057⟩,
  ⟨3834452,4097004⟩,
  ⟨3834396,4096951⟩,
  ⟨3834339,4096898⟩,
  ⟨3834282,4096845⟩,
  ⟨3834225,4096792⟩,
  ⟨3834169,4096739⟩,
  ⟨3834112,4096686⟩,
  ⟨3834055,4096633⟩,
  ⟨3833999,4096580⟩,
  ⟨3833942,4096527⟩,
  ⟨3833885,4096474⟩
]

theorem screenB599700Block08704_08736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08704 screenB599700Boundary08736 screenB599700Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8704 screenB599700Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08736_08768 : List CellEndpoint := [
  ⟨3833829,4096421⟩,
  ⟨3833772,4096368⟩,
  ⟨3833715,4096315⟩,
  ⟨3833659,4096262⟩,
  ⟨3833602,4096209⟩,
  ⟨3833546,4096156⟩,
  ⟨3833489,4096103⟩,
  ⟨3833432,4096050⟩,
  ⟨3833376,4095997⟩,
  ⟨3833319,4095944⟩,
  ⟨3833262,4095891⟩,
  ⟨3833206,4095838⟩,
  ⟨3833149,4095785⟩,
  ⟨3833093,4095732⟩,
  ⟨3833036,4095679⟩,
  ⟨3832980,4095626⟩,
  ⟨3832923,4095573⟩,
  ⟨3832866,4095520⟩,
  ⟨3832810,4095467⟩,
  ⟨3832753,4095414⟩,
  ⟨3832697,4095361⟩,
  ⟨3832640,4095308⟩,
  ⟨3832584,4095256⟩,
  ⟨3832527,4095203⟩,
  ⟨3832471,4095150⟩,
  ⟨3832414,4095097⟩,
  ⟨3832358,4095044⟩,
  ⟨3832301,4094991⟩,
  ⟨3832245,4094938⟩,
  ⟨3832188,4094885⟩,
  ⟨3832132,4094833⟩,
  ⟨3832075,4094780⟩
]

theorem screenB599700Block08736_08768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08736 screenB599700Boundary08768 screenB599700Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8736 screenB599700Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08768_08800 : List CellEndpoint := [
  ⟨3832019,4094727⟩,
  ⟨3831962,4094674⟩,
  ⟨3831906,4094621⟩,
  ⟨3831849,4094568⟩,
  ⟨3831793,4094515⟩,
  ⟨3831736,4094463⟩,
  ⟨3831680,4094410⟩,
  ⟨3831623,4094357⟩,
  ⟨3831567,4094304⟩,
  ⟨3831511,4094251⟩,
  ⟨3831454,4094199⟩,
  ⟨3831398,4094146⟩,
  ⟨3831341,4094093⟩,
  ⟨3831285,4094040⟩,
  ⟨3831228,4093987⟩,
  ⟨3831172,4093935⟩,
  ⟨3831116,4093882⟩,
  ⟨3831059,4093829⟩,
  ⟨3831003,4093776⟩,
  ⟨3830946,4093724⟩,
  ⟨3830890,4093671⟩,
  ⟨3830834,4093618⟩,
  ⟨3830777,4093565⟩,
  ⟨3830721,4093513⟩,
  ⟨3830665,4093460⟩,
  ⟨3830608,4093407⟩,
  ⟨3830552,4093355⟩,
  ⟨3830496,4093302⟩,
  ⟨3830439,4093249⟩,
  ⟨3830383,4093196⟩,
  ⟨3830327,4093144⟩,
  ⟨3830270,4093091⟩
]

theorem screenB599700Block08768_08800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08768 screenB599700Boundary08800 screenB599700Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8768 screenB599700Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08800_08832 : List CellEndpoint := [
  ⟨3830214,4093038⟩,
  ⟨3830158,4092986⟩,
  ⟨3830101,4092933⟩,
  ⟨3830045,4092880⟩,
  ⟨3829989,4092828⟩,
  ⟨3829932,4092775⟩,
  ⟨3829876,4092722⟩,
  ⟨3829820,4092670⟩,
  ⟨3829764,4092617⟩,
  ⟨3829707,4092564⟩,
  ⟨3829651,4092512⟩,
  ⟨3829595,4092459⟩,
  ⟨3829538,4092407⟩,
  ⟨3829482,4092354⟩,
  ⟨3829426,4092301⟩,
  ⟨3829370,4092249⟩,
  ⟨3829314,4092196⟩,
  ⟨3829257,4092144⟩,
  ⟨3829201,4092091⟩,
  ⟨3829145,4092038⟩,
  ⟨3829089,4091986⟩,
  ⟨3829032,4091933⟩,
  ⟨3828976,4091881⟩,
  ⟨3828920,4091828⟩,
  ⟨3828864,4091776⟩,
  ⟨3828808,4091723⟩,
  ⟨3828752,4091671⟩,
  ⟨3828695,4091618⟩,
  ⟨3828639,4091565⟩,
  ⟨3828583,4091513⟩,
  ⟨3828527,4091460⟩,
  ⟨3828471,4091408⟩
]

theorem screenB599700Block08800_08832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08800 screenB599700Boundary08832 screenB599700Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8800 screenB599700Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08832_08864 : List CellEndpoint := [
  ⟨3828415,4091355⟩,
  ⟨3828358,4091303⟩,
  ⟨3828302,4091250⟩,
  ⟨3828246,4091198⟩,
  ⟨3828190,4091145⟩,
  ⟨3828134,4091093⟩,
  ⟨3828078,4091040⟩,
  ⟨3828022,4090988⟩,
  ⟨3827966,4090936⟩,
  ⟨3827910,4090883⟩,
  ⟨3827853,4090831⟩,
  ⟨3827797,4090778⟩,
  ⟨3827741,4090726⟩,
  ⟨3827685,4090673⟩,
  ⟨3827629,4090621⟩,
  ⟨3827573,4090568⟩,
  ⟨3827517,4090516⟩,
  ⟨3827461,4090464⟩,
  ⟨3827405,4090411⟩,
  ⟨3827349,4090359⟩,
  ⟨3827293,4090306⟩,
  ⟨3827237,4090254⟩,
  ⟨3827181,4090202⟩,
  ⟨3827125,4090149⟩,
  ⟨3827069,4090097⟩,
  ⟨3827013,4090044⟩,
  ⟨3826957,4089992⟩,
  ⟨3826901,4089940⟩,
  ⟨3826845,4089887⟩,
  ⟨3826789,4089835⟩,
  ⟨3826733,4089783⟩,
  ⟨3826677,4089730⟩
]

theorem screenB599700Block08832_08864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08832 screenB599700Boundary08864 screenB599700Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8832 screenB599700Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08864_08896 : List CellEndpoint := [
  ⟨3826621,4089678⟩,
  ⟨3826565,4089626⟩,
  ⟨3826509,4089573⟩,
  ⟨3826453,4089521⟩,
  ⟨3826397,4089469⟩,
  ⟨3826341,4089416⟩,
  ⟨3826285,4089364⟩,
  ⟨3826229,4089312⟩,
  ⟨3826173,4089259⟩,
  ⟨3826117,4089207⟩,
  ⟨3826062,4089155⟩,
  ⟨3826006,4089103⟩,
  ⟨3825950,4089050⟩,
  ⟨3825894,4088998⟩,
  ⟨3825838,4088946⟩,
  ⟨3825782,4088893⟩,
  ⟨3825726,4088841⟩,
  ⟨3825670,4088789⟩,
  ⟨3825614,4088737⟩,
  ⟨3825559,4088684⟩,
  ⟨3825503,4088632⟩,
  ⟨3825447,4088580⟩,
  ⟨3825391,4088528⟩,
  ⟨3825335,4088476⟩,
  ⟨3825279,4088423⟩,
  ⟨3825224,4088371⟩,
  ⟨3825168,4088319⟩,
  ⟨3825112,4088267⟩,
  ⟨3825056,4088215⟩,
  ⟨3825000,4088162⟩,
  ⟨3824944,4088110⟩,
  ⟨3824889,4088058⟩
]

theorem screenB599700Block08864_08896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08864 screenB599700Boundary08896 screenB599700Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8864 screenB599700Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08896_08928 : List CellEndpoint := [
  ⟨3824833,4088006⟩,
  ⟨3824777,4087954⟩,
  ⟨3824721,4087902⟩,
  ⟨3824665,4087849⟩,
  ⟨3824610,4087797⟩,
  ⟨3824554,4087745⟩,
  ⟨3824498,4087693⟩,
  ⟨3824442,4087641⟩,
  ⟨3824387,4087589⟩,
  ⟨3824331,4087537⟩,
  ⟨3824275,4087484⟩,
  ⟨3824219,4087432⟩,
  ⟨3824164,4087380⟩,
  ⟨3824108,4087328⟩,
  ⟨3824052,4087276⟩,
  ⟨3823996,4087224⟩,
  ⟨3823941,4087172⟩,
  ⟨3823885,4087120⟩,
  ⟨3823829,4087068⟩,
  ⟨3823774,4087016⟩,
  ⟨3823718,4086964⟩,
  ⟨3823662,4086911⟩,
  ⟨3823607,4086859⟩,
  ⟨3823551,4086807⟩,
  ⟨3823495,4086755⟩,
  ⟨3823440,4086703⟩,
  ⟨3823384,4086651⟩,
  ⟨3823328,4086599⟩,
  ⟨3823273,4086547⟩,
  ⟨3823217,4086495⟩,
  ⟨3823161,4086443⟩,
  ⟨3823106,4086391⟩
]

theorem screenB599700Block08896_08928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08896 screenB599700Boundary08928 screenB599700Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8896 screenB599700Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08928_08960 : List CellEndpoint := [
  ⟨3823050,4086339⟩,
  ⟨3822994,4086287⟩,
  ⟨3822939,4086235⟩,
  ⟨3822883,4086183⟩,
  ⟨3822828,4086131⟩,
  ⟨3822772,4086079⟩,
  ⟨3822716,4086027⟩,
  ⟨3822661,4085975⟩,
  ⟨3822605,4085923⟩,
  ⟨3822550,4085871⟩,
  ⟨3822494,4085819⟩,
  ⟨3822438,4085767⟩,
  ⟨3822383,4085716⟩,
  ⟨3822327,4085664⟩,
  ⟨3822272,4085612⟩,
  ⟨3822216,4085560⟩,
  ⟨3822161,4085508⟩,
  ⟨3822105,4085456⟩,
  ⟨3822050,4085404⟩,
  ⟨3821994,4085352⟩,
  ⟨3821938,4085300⟩,
  ⟨3821883,4085248⟩,
  ⟨3821827,4085196⟩,
  ⟨3821772,4085145⟩,
  ⟨3821716,4085093⟩,
  ⟨3821661,4085041⟩,
  ⟨3821605,4084989⟩,
  ⟨3821550,4084937⟩,
  ⟨3821494,4084885⟩,
  ⟨3821439,4084833⟩,
  ⟨3821383,4084782⟩,
  ⟨3821328,4084730⟩
]

theorem screenB599700Block08928_08960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08928 screenB599700Boundary08960 screenB599700Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8928 screenB599700Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08960_08992 : List CellEndpoint := [
  ⟨3821273,4084678⟩,
  ⟨3821217,4084626⟩,
  ⟨3821162,4084574⟩,
  ⟨3821106,4084522⟩,
  ⟨3821051,4084471⟩,
  ⟨3820995,4084419⟩,
  ⟨3820940,4084367⟩,
  ⟨3820884,4084315⟩,
  ⟨3820829,4084263⟩,
  ⟨3820774,4084212⟩,
  ⟨3820718,4084160⟩,
  ⟨3820663,4084108⟩,
  ⟨3820607,4084056⟩,
  ⟨3820552,4084004⟩,
  ⟨3820497,4083953⟩,
  ⟨3820441,4083901⟩,
  ⟨3820386,4083849⟩,
  ⟨3820331,4083797⟩,
  ⟨3820275,4083746⟩,
  ⟨3820220,4083694⟩,
  ⟨3820164,4083642⟩,
  ⟨3820109,4083590⟩,
  ⟨3820054,4083539⟩,
  ⟨3819998,4083487⟩,
  ⟨3819943,4083435⟩,
  ⟨3819888,4083384⟩,
  ⟨3819832,4083332⟩,
  ⟨3819777,4083280⟩,
  ⟨3819722,4083229⟩,
  ⟨3819666,4083177⟩,
  ⟨3819611,4083125⟩,
  ⟨3819556,4083073⟩
]

theorem screenB599700Block08960_08992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08960 screenB599700Boundary08992 screenB599700Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8960 screenB599700Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08992_09024 : List CellEndpoint := [
  ⟨3819501,4083022⟩,
  ⟨3819445,4082970⟩,
  ⟨3819390,4082919⟩,
  ⟨3819335,4082867⟩,
  ⟨3819279,4082815⟩,
  ⟨3819224,4082764⟩,
  ⟨3819169,4082712⟩,
  ⟨3819114,4082660⟩,
  ⟨3819058,4082609⟩,
  ⟨3819003,4082557⟩,
  ⟨3818948,4082505⟩,
  ⟨3818893,4082454⟩,
  ⟨3818837,4082402⟩,
  ⟨3818782,4082351⟩,
  ⟨3818727,4082299⟩,
  ⟨3818672,4082247⟩,
  ⟨3818617,4082196⟩,
  ⟨3818561,4082144⟩,
  ⟨3818506,4082093⟩,
  ⟨3818451,4082041⟩,
  ⟨3818396,4081990⟩,
  ⟨3818341,4081938⟩,
  ⟨3818285,4081886⟩,
  ⟨3818230,4081835⟩,
  ⟨3818175,4081783⟩,
  ⟨3818120,4081732⟩,
  ⟨3818065,4081680⟩,
  ⟨3818010,4081629⟩,
  ⟨3817954,4081577⟩,
  ⟨3817899,4081526⟩,
  ⟨3817844,4081474⟩,
  ⟨3817789,4081423⟩
]

theorem screenB599700Block08992_09024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08992 screenB599700Boundary09024 screenB599700Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8992 screenB599700Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09024_09056 : List CellEndpoint := [
  ⟨3817734,4081371⟩,
  ⟨3817679,4081320⟩,
  ⟨3817624,4081268⟩,
  ⟨3817568,4081217⟩,
  ⟨3817513,4081165⟩,
  ⟨3817458,4081114⟩,
  ⟨3817403,4081062⟩,
  ⟨3817348,4081011⟩,
  ⟨3817293,4080959⟩,
  ⟨3817238,4080908⟩,
  ⟨3817183,4080856⟩,
  ⟨3817128,4080805⟩,
  ⟨3817073,4080753⟩,
  ⟨3817018,4080702⟩,
  ⟨3816963,4080651⟩,
  ⟨3816907,4080599⟩,
  ⟨3816852,4080548⟩,
  ⟨3816797,4080496⟩,
  ⟨3816742,4080445⟩,
  ⟨3816687,4080393⟩,
  ⟨3816632,4080342⟩,
  ⟨3816577,4080291⟩,
  ⟨3816522,4080239⟩,
  ⟨3816467,4080188⟩,
  ⟨3816412,4080136⟩,
  ⟨3816357,4080085⟩,
  ⟨3816302,4080034⟩,
  ⟨3816247,4079982⟩,
  ⟨3816192,4079931⟩,
  ⟨3816137,4079880⟩,
  ⟨3816082,4079828⟩,
  ⟨3816027,4079777⟩
]

theorem screenB599700Block09024_09056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09024 screenB599700Boundary09056 screenB599700Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9024 screenB599700Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09056_09088 : List CellEndpoint := [
  ⟨3815972,4079726⟩,
  ⟨3815917,4079674⟩,
  ⟨3815862,4079623⟩,
  ⟨3815807,4079572⟩,
  ⟨3815753,4079520⟩,
  ⟨3815698,4079469⟩,
  ⟨3815643,4079418⟩,
  ⟨3815588,4079366⟩,
  ⟨3815533,4079315⟩,
  ⟨3815478,4079264⟩,
  ⟨3815423,4079212⟩,
  ⟨3815368,4079161⟩,
  ⟨3815313,4079110⟩,
  ⟨3815258,4079059⟩,
  ⟨3815203,4079007⟩,
  ⟨3815148,4078956⟩,
  ⟨3815094,4078905⟩,
  ⟨3815039,4078854⟩,
  ⟨3814984,4078802⟩,
  ⟨3814929,4078751⟩,
  ⟨3814874,4078700⟩,
  ⟨3814819,4078649⟩,
  ⟨3814764,4078597⟩,
  ⟨3814710,4078546⟩,
  ⟨3814655,4078495⟩,
  ⟨3814600,4078444⟩,
  ⟨3814545,4078392⟩,
  ⟨3814490,4078341⟩,
  ⟨3814435,4078290⟩,
  ⟨3814381,4078239⟩,
  ⟨3814326,4078188⟩,
  ⟨3814271,4078136⟩
]

theorem screenB599700Block09056_09088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09056 screenB599700Boundary09088 screenB599700Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9056 screenB599700Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09088_09120 : List CellEndpoint := [
  ⟨3814216,4078085⟩,
  ⟨3814161,4078034⟩,
  ⟨3814107,4077983⟩,
  ⟨3814052,4077932⟩,
  ⟨3813997,4077881⟩,
  ⟨3813942,4077829⟩,
  ⟨3813887,4077778⟩,
  ⟨3813833,4077727⟩,
  ⟨3813778,4077676⟩,
  ⟨3813723,4077625⟩,
  ⟨3813668,4077574⟩,
  ⟨3813614,4077523⟩,
  ⟨3813559,4077472⟩,
  ⟨3813504,4077420⟩,
  ⟨3813449,4077369⟩,
  ⟨3813395,4077318⟩,
  ⟨3813340,4077267⟩,
  ⟨3813285,4077216⟩,
  ⟨3813231,4077165⟩,
  ⟨3813176,4077114⟩,
  ⟨3813121,4077063⟩,
  ⟨3813066,4077012⟩,
  ⟨3813012,4076961⟩,
  ⟨3812957,4076910⟩,
  ⟨3812902,4076858⟩,
  ⟨3812848,4076807⟩,
  ⟨3812793,4076756⟩,
  ⟨3812738,4076705⟩,
  ⟨3812684,4076654⟩,
  ⟨3812629,4076603⟩,
  ⟨3812574,4076552⟩,
  ⟨3812520,4076501⟩
]

theorem screenB599700Block09088_09120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09088 screenB599700Boundary09120 screenB599700Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9088 screenB599700Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09120_09152 : List CellEndpoint := [
  ⟨3812465,4076450⟩,
  ⟨3812410,4076399⟩,
  ⟨3812356,4076348⟩,
  ⟨3812301,4076297⟩,
  ⟨3812247,4076246⟩,
  ⟨3812192,4076195⟩,
  ⟨3812137,4076144⟩,
  ⟨3812083,4076093⟩,
  ⟨3812028,4076042⟩,
  ⟨3811973,4075991⟩,
  ⟨3811919,4075940⟩,
  ⟨3811864,4075889⟩,
  ⟨3811810,4075838⟩,
  ⟨3811755,4075787⟩,
  ⟨3811701,4075736⟩,
  ⟨3811646,4075686⟩,
  ⟨3811591,4075635⟩,
  ⟨3811537,4075584⟩,
  ⟨3811482,4075533⟩,
  ⟨3811428,4075482⟩,
  ⟨3811373,4075431⟩,
  ⟨3811319,4075380⟩,
  ⟨3811264,4075329⟩,
  ⟨3811210,4075278⟩,
  ⟨3811155,4075227⟩,
  ⟨3811101,4075176⟩,
  ⟨3811046,4075125⟩,
  ⟨3810992,4075075⟩,
  ⟨3810937,4075024⟩,
  ⟨3810883,4074973⟩,
  ⟨3810828,4074922⟩,
  ⟨3810774,4074871⟩
]

theorem screenB599700Block09120_09152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09120 screenB599700Boundary09152 screenB599700Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9120 screenB599700Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09152_09184 : List CellEndpoint := [
  ⟨3810719,4074820⟩,
  ⟨3810665,4074769⟩,
  ⟨3810610,4074719⟩,
  ⟨3810556,4074668⟩,
  ⟨3810501,4074617⟩,
  ⟨3810447,4074566⟩,
  ⟨3810392,4074515⟩,
  ⟨3810338,4074464⟩,
  ⟨3810283,4074414⟩,
  ⟨3810229,4074363⟩,
  ⟨3810175,4074312⟩,
  ⟨3810120,4074261⟩,
  ⟨3810066,4074210⟩,
  ⟨3810011,4074160⟩,
  ⟨3809957,4074109⟩,
  ⟨3809902,4074058⟩,
  ⟨3809848,4074007⟩,
  ⟨3809794,4073956⟩,
  ⟨3809739,4073906⟩,
  ⟨3809685,4073855⟩,
  ⟨3809631,4073804⟩,
  ⟨3809576,4073753⟩,
  ⟨3809522,4073703⟩,
  ⟨3809467,4073652⟩,
  ⟨3809413,4073601⟩,
  ⟨3809359,4073550⟩,
  ⟨3809304,4073500⟩,
  ⟨3809250,4073449⟩,
  ⟨3809196,4073398⟩,
  ⟨3809141,4073347⟩,
  ⟨3809087,4073297⟩,
  ⟨3809033,4073246⟩
]

theorem screenB599700Block09152_09184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09152 screenB599700Boundary09184 screenB599700Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9152 screenB599700Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows09184_09216 : List CellEndpoint := [
  ⟨3808978,4073195⟩,
  ⟨3808924,4073145⟩,
  ⟨3808870,4073094⟩,
  ⟨3808815,4073043⟩,
  ⟨3808761,4072993⟩,
  ⟨3808707,4072942⟩,
  ⟨3808653,4072891⟩,
  ⟨3808598,4072841⟩,
  ⟨3808544,4072790⟩,
  ⟨3808490,4072739⟩,
  ⟨3808435,4072689⟩,
  ⟨3808381,4072638⟩,
  ⟨3808327,4072587⟩,
  ⟨3808273,4072537⟩,
  ⟨3808218,4072486⟩,
  ⟨3808164,4072435⟩,
  ⟨3808110,4072385⟩,
  ⟨3808056,4072334⟩,
  ⟨3808001,4072284⟩,
  ⟨3807947,4072233⟩,
  ⟨3807893,4072182⟩,
  ⟨3807839,4072132⟩,
  ⟨3807785,4072081⟩,
  ⟨3807730,4072031⟩,
  ⟨3807676,4071980⟩,
  ⟨3807622,4071929⟩,
  ⟨3807568,4071879⟩,
  ⟨3807514,4071828⟩,
  ⟨3807459,4071778⟩,
  ⟨3807405,4071727⟩,
  ⟨3807351,4071677⟩,
  ⟨3807297,4071626⟩
]

theorem screenB599700Block09184_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09184 screenB599700Boundary09216 screenB599700Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 9184 screenB599700Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08192_08256 : List CellEndpoint := screenB599700Rows08192_08224++screenB599700Rows08224_08256
theorem screenB599700Block08192_08256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary08256 screenB599700Rows08192_08256 :=
  screenB599700Block08192_08224.append screenB599700Block08224_08256

def screenB599700Rows08256_08320 : List CellEndpoint := screenB599700Rows08256_08288++screenB599700Rows08288_08320
theorem screenB599700Block08256_08320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08256 screenB599700Boundary08320 screenB599700Rows08256_08320 :=
  screenB599700Block08256_08288.append screenB599700Block08288_08320

def screenB599700Rows08192_08320 : List CellEndpoint := screenB599700Rows08192_08256++screenB599700Rows08256_08320
theorem screenB599700Block08192_08320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary08320 screenB599700Rows08192_08320 :=
  screenB599700Block08192_08256.append screenB599700Block08256_08320

def screenB599700Rows08320_08384 : List CellEndpoint := screenB599700Rows08320_08352++screenB599700Rows08352_08384
theorem screenB599700Block08320_08384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08320 screenB599700Boundary08384 screenB599700Rows08320_08384 :=
  screenB599700Block08320_08352.append screenB599700Block08352_08384

def screenB599700Rows08384_08448 : List CellEndpoint := screenB599700Rows08384_08416++screenB599700Rows08416_08448
theorem screenB599700Block08384_08448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08384 screenB599700Boundary08448 screenB599700Rows08384_08448 :=
  screenB599700Block08384_08416.append screenB599700Block08416_08448

def screenB599700Rows08320_08448 : List CellEndpoint := screenB599700Rows08320_08384++screenB599700Rows08384_08448
theorem screenB599700Block08320_08448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08320 screenB599700Boundary08448 screenB599700Rows08320_08448 :=
  screenB599700Block08320_08384.append screenB599700Block08384_08448

def screenB599700Rows08192_08448 : List CellEndpoint := screenB599700Rows08192_08320++screenB599700Rows08320_08448
theorem screenB599700Block08192_08448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary08448 screenB599700Rows08192_08448 :=
  screenB599700Block08192_08320.append screenB599700Block08320_08448

def screenB599700Rows08448_08512 : List CellEndpoint := screenB599700Rows08448_08480++screenB599700Rows08480_08512
theorem screenB599700Block08448_08512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08448 screenB599700Boundary08512 screenB599700Rows08448_08512 :=
  screenB599700Block08448_08480.append screenB599700Block08480_08512

def screenB599700Rows08512_08576 : List CellEndpoint := screenB599700Rows08512_08544++screenB599700Rows08544_08576
theorem screenB599700Block08512_08576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08512 screenB599700Boundary08576 screenB599700Rows08512_08576 :=
  screenB599700Block08512_08544.append screenB599700Block08544_08576

def screenB599700Rows08448_08576 : List CellEndpoint := screenB599700Rows08448_08512++screenB599700Rows08512_08576
theorem screenB599700Block08448_08576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08448 screenB599700Boundary08576 screenB599700Rows08448_08576 :=
  screenB599700Block08448_08512.append screenB599700Block08512_08576

def screenB599700Rows08576_08640 : List CellEndpoint := screenB599700Rows08576_08608++screenB599700Rows08608_08640
theorem screenB599700Block08576_08640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08576 screenB599700Boundary08640 screenB599700Rows08576_08640 :=
  screenB599700Block08576_08608.append screenB599700Block08608_08640

def screenB599700Rows08640_08704 : List CellEndpoint := screenB599700Rows08640_08672++screenB599700Rows08672_08704
theorem screenB599700Block08640_08704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08640 screenB599700Boundary08704 screenB599700Rows08640_08704 :=
  screenB599700Block08640_08672.append screenB599700Block08672_08704

def screenB599700Rows08576_08704 : List CellEndpoint := screenB599700Rows08576_08640++screenB599700Rows08640_08704
theorem screenB599700Block08576_08704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08576 screenB599700Boundary08704 screenB599700Rows08576_08704 :=
  screenB599700Block08576_08640.append screenB599700Block08640_08704

def screenB599700Rows08448_08704 : List CellEndpoint := screenB599700Rows08448_08576++screenB599700Rows08576_08704
theorem screenB599700Block08448_08704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08448 screenB599700Boundary08704 screenB599700Rows08448_08704 :=
  screenB599700Block08448_08576.append screenB599700Block08576_08704

def screenB599700Rows08192_08704 : List CellEndpoint := screenB599700Rows08192_08448++screenB599700Rows08448_08704
theorem screenB599700Block08192_08704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary08704 screenB599700Rows08192_08704 :=
  screenB599700Block08192_08448.append screenB599700Block08448_08704

def screenB599700Rows08704_08768 : List CellEndpoint := screenB599700Rows08704_08736++screenB599700Rows08736_08768
theorem screenB599700Block08704_08768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08704 screenB599700Boundary08768 screenB599700Rows08704_08768 :=
  screenB599700Block08704_08736.append screenB599700Block08736_08768

def screenB599700Rows08768_08832 : List CellEndpoint := screenB599700Rows08768_08800++screenB599700Rows08800_08832
theorem screenB599700Block08768_08832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08768 screenB599700Boundary08832 screenB599700Rows08768_08832 :=
  screenB599700Block08768_08800.append screenB599700Block08800_08832

def screenB599700Rows08704_08832 : List CellEndpoint := screenB599700Rows08704_08768++screenB599700Rows08768_08832
theorem screenB599700Block08704_08832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08704 screenB599700Boundary08832 screenB599700Rows08704_08832 :=
  screenB599700Block08704_08768.append screenB599700Block08768_08832

def screenB599700Rows08832_08896 : List CellEndpoint := screenB599700Rows08832_08864++screenB599700Rows08864_08896
theorem screenB599700Block08832_08896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08832 screenB599700Boundary08896 screenB599700Rows08832_08896 :=
  screenB599700Block08832_08864.append screenB599700Block08864_08896

def screenB599700Rows08896_08960 : List CellEndpoint := screenB599700Rows08896_08928++screenB599700Rows08928_08960
theorem screenB599700Block08896_08960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08896 screenB599700Boundary08960 screenB599700Rows08896_08960 :=
  screenB599700Block08896_08928.append screenB599700Block08928_08960

def screenB599700Rows08832_08960 : List CellEndpoint := screenB599700Rows08832_08896++screenB599700Rows08896_08960
theorem screenB599700Block08832_08960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08832 screenB599700Boundary08960 screenB599700Rows08832_08960 :=
  screenB599700Block08832_08896.append screenB599700Block08896_08960

def screenB599700Rows08704_08960 : List CellEndpoint := screenB599700Rows08704_08832++screenB599700Rows08832_08960
theorem screenB599700Block08704_08960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08704 screenB599700Boundary08960 screenB599700Rows08704_08960 :=
  screenB599700Block08704_08832.append screenB599700Block08832_08960

def screenB599700Rows08960_09024 : List CellEndpoint := screenB599700Rows08960_08992++screenB599700Rows08992_09024
theorem screenB599700Block08960_09024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08960 screenB599700Boundary09024 screenB599700Rows08960_09024 :=
  screenB599700Block08960_08992.append screenB599700Block08992_09024

def screenB599700Rows09024_09088 : List CellEndpoint := screenB599700Rows09024_09056++screenB599700Rows09056_09088
theorem screenB599700Block09024_09088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09024 screenB599700Boundary09088 screenB599700Rows09024_09088 :=
  screenB599700Block09024_09056.append screenB599700Block09056_09088

def screenB599700Rows08960_09088 : List CellEndpoint := screenB599700Rows08960_09024++screenB599700Rows09024_09088
theorem screenB599700Block08960_09088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08960 screenB599700Boundary09088 screenB599700Rows08960_09088 :=
  screenB599700Block08960_09024.append screenB599700Block09024_09088

def screenB599700Rows09088_09152 : List CellEndpoint := screenB599700Rows09088_09120++screenB599700Rows09120_09152
theorem screenB599700Block09088_09152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09088 screenB599700Boundary09152 screenB599700Rows09088_09152 :=
  screenB599700Block09088_09120.append screenB599700Block09120_09152

def screenB599700Rows09152_09216 : List CellEndpoint := screenB599700Rows09152_09184++screenB599700Rows09184_09216
theorem screenB599700Block09152_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09152 screenB599700Boundary09216 screenB599700Rows09152_09216 :=
  screenB599700Block09152_09184.append screenB599700Block09184_09216

def screenB599700Rows09088_09216 : List CellEndpoint := screenB599700Rows09088_09152++screenB599700Rows09152_09216
theorem screenB599700Block09088_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary09088 screenB599700Boundary09216 screenB599700Rows09088_09216 :=
  screenB599700Block09088_09152.append screenB599700Block09152_09216

def screenB599700Rows08960_09216 : List CellEndpoint := screenB599700Rows08960_09088++screenB599700Rows09088_09216
theorem screenB599700Block08960_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08960 screenB599700Boundary09216 screenB599700Rows08960_09216 :=
  screenB599700Block08960_09088.append screenB599700Block09088_09216

def screenB599700Rows08704_09216 : List CellEndpoint := screenB599700Rows08704_08960++screenB599700Rows08960_09216
theorem screenB599700Block08704_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08704 screenB599700Boundary09216 screenB599700Rows08704_09216 :=
  screenB599700Block08704_08960.append screenB599700Block08960_09216

def screenB599700Rows08192_09216 : List CellEndpoint := screenB599700Rows08192_08704++screenB599700Rows08704_09216
theorem screenB599700Block08192_09216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary09216 screenB599700Rows08192_09216 :=
  screenB599700Block08192_08704.append screenB599700Block08704_09216

end V8.RealModel.ScreenGrid
