import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows06656_06688 : List CellEndpoint := [
  ⟨3884395,4143736⟩,
  ⟨3884322,4143667⟩,
  ⟨3884249,4143598⟩,
  ⟨3884176,4143529⟩,
  ⟨3884103,4143460⟩,
  ⟨3884029,4143391⟩,
  ⟨3883956,4143323⟩,
  ⟨3883883,4143254⟩,
  ⟨3883810,4143185⟩,
  ⟨3883737,4143116⟩,
  ⟨3883664,4143047⟩,
  ⟨3883591,4142979⟩,
  ⟨3883518,4142910⟩,
  ⟨3883445,4142841⟩,
  ⟨3883372,4142772⟩,
  ⟨3883299,4142704⟩,
  ⟨3883226,4142635⟩,
  ⟨3883153,4142566⟩,
  ⟨3883080,4142497⟩,
  ⟨3883007,4142429⟩,
  ⟨3882934,4142360⟩,
  ⟨3882861,4142291⟩,
  ⟨3882788,4142223⟩,
  ⟨3882715,4142154⟩,
  ⟨3882642,4142085⟩,
  ⟨3882570,4142017⟩,
  ⟨3882497,4141948⟩,
  ⟨3882424,4141879⟩,
  ⟨3882351,4141811⟩,
  ⟨3882278,4141742⟩,
  ⟨3882205,4141674⟩,
  ⟨3882132,4141605⟩
]

theorem screenA433200Block06656_06688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06656 screenA433200Boundary06688 screenA433200Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6656 screenA433200Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06688_06720 : List CellEndpoint := [
  ⟨3882060,4141536⟩,
  ⟨3881987,4141468⟩,
  ⟨3881914,4141399⟩,
  ⟨3881841,4141331⟩,
  ⟨3881768,4141262⟩,
  ⟨3881696,4141194⟩,
  ⟨3881623,4141125⟩,
  ⟨3881550,4141057⟩,
  ⟨3881477,4140988⟩,
  ⟨3881404,4140920⟩,
  ⟨3881332,4140851⟩,
  ⟨3881259,4140783⟩,
  ⟨3881186,4140714⟩,
  ⟨3881114,4140646⟩,
  ⟨3881041,4140577⟩,
  ⟨3880968,4140509⟩,
  ⟨3880895,4140440⟩,
  ⟨3880823,4140372⟩,
  ⟨3880750,4140304⟩,
  ⟨3880678,4140235⟩,
  ⟨3880605,4140167⟩,
  ⟨3880532,4140098⟩,
  ⟨3880460,4140030⟩,
  ⟨3880387,4139962⟩,
  ⟨3880314,4139893⟩,
  ⟨3880242,4139825⟩,
  ⟨3880169,4139757⟩,
  ⟨3880097,4139688⟩,
  ⟨3880024,4139620⟩,
  ⟨3879952,4139552⟩,
  ⟨3879879,4139483⟩,
  ⟨3879806,4139415⟩
]

theorem screenA433200Block06688_06720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06688 screenA433200Boundary06720 screenA433200Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6688 screenA433200Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06720_06752 : List CellEndpoint := [
  ⟨3879734,4139347⟩,
  ⟨3879661,4139278⟩,
  ⟨3879589,4139210⟩,
  ⟨3879516,4139142⟩,
  ⟨3879444,4139074⟩,
  ⟨3879371,4139005⟩,
  ⟨3879299,4138937⟩,
  ⟨3879226,4138869⟩,
  ⟨3879154,4138801⟩,
  ⟨3879082,4138733⟩,
  ⟨3879009,4138664⟩,
  ⟨3878937,4138596⟩,
  ⟨3878864,4138528⟩,
  ⟨3878792,4138460⟩,
  ⟨3878720,4138392⟩,
  ⟨3878647,4138324⟩,
  ⟨3878575,4138255⟩,
  ⟨3878502,4138187⟩,
  ⟨3878430,4138119⟩,
  ⟨3878358,4138051⟩,
  ⟨3878285,4137983⟩,
  ⟨3878213,4137915⟩,
  ⟨3878141,4137847⟩,
  ⟨3878068,4137779⟩,
  ⟨3877996,4137711⟩,
  ⟨3877924,4137643⟩,
  ⟨3877852,4137574⟩,
  ⟨3877779,4137506⟩,
  ⟨3877707,4137438⟩,
  ⟨3877635,4137370⟩,
  ⟨3877562,4137302⟩,
  ⟨3877490,4137234⟩
]

theorem screenA433200Block06720_06752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06720 screenA433200Boundary06752 screenA433200Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6720 screenA433200Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06752_06784 : List CellEndpoint := [
  ⟨3877418,4137166⟩,
  ⟨3877346,4137098⟩,
  ⟨3877274,4137030⟩,
  ⟨3877201,4136962⟩,
  ⟨3877129,4136894⟩,
  ⟨3877057,4136827⟩,
  ⟨3876985,4136759⟩,
  ⟨3876913,4136691⟩,
  ⟨3876841,4136623⟩,
  ⟨3876768,4136555⟩,
  ⟨3876696,4136487⟩,
  ⟨3876624,4136419⟩,
  ⟨3876552,4136351⟩,
  ⟨3876480,4136283⟩,
  ⟨3876408,4136215⟩,
  ⟨3876336,4136148⟩,
  ⟨3876264,4136080⟩,
  ⟨3876192,4136012⟩,
  ⟨3876119,4135944⟩,
  ⟨3876047,4135876⟩,
  ⟨3875975,4135808⟩,
  ⟨3875903,4135741⟩,
  ⟨3875831,4135673⟩,
  ⟨3875759,4135605⟩,
  ⟨3875687,4135537⟩,
  ⟨3875615,4135469⟩,
  ⟨3875543,4135402⟩,
  ⟨3875471,4135334⟩,
  ⟨3875399,4135266⟩,
  ⟨3875327,4135198⟩,
  ⟨3875255,4135131⟩,
  ⟨3875183,4135063⟩
]

theorem screenA433200Block06752_06784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06752 screenA433200Boundary06784 screenA433200Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6752 screenA433200Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06784_06816 : List CellEndpoint := [
  ⟨3875112,4134995⟩,
  ⟨3875040,4134928⟩,
  ⟨3874968,4134860⟩,
  ⟨3874896,4134792⟩,
  ⟨3874824,4134725⟩,
  ⟨3874752,4134657⟩,
  ⟨3874680,4134589⟩,
  ⟨3874608,4134522⟩,
  ⟨3874536,4134454⟩,
  ⟨3874465,4134386⟩,
  ⟨3874393,4134319⟩,
  ⟨3874321,4134251⟩,
  ⟨3874249,4134183⟩,
  ⟨3874177,4134116⟩,
  ⟨3874105,4134048⟩,
  ⟨3874034,4133981⟩,
  ⟨3873962,4133913⟩,
  ⟨3873890,4133846⟩,
  ⟨3873818,4133778⟩,
  ⟨3873747,4133711⟩,
  ⟨3873675,4133643⟩,
  ⟨3873603,4133575⟩,
  ⟨3873531,4133508⟩,
  ⟨3873460,4133440⟩,
  ⟨3873388,4133373⟩,
  ⟨3873316,4133305⟩,
  ⟨3873244,4133238⟩,
  ⟨3873173,4133171⟩,
  ⟨3873101,4133103⟩,
  ⟨3873029,4133036⟩,
  ⟨3872958,4132968⟩,
  ⟨3872886,4132901⟩
]

theorem screenA433200Block06784_06816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06784 screenA433200Boundary06816 screenA433200Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6784 screenA433200Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06816_06848 : List CellEndpoint := [
  ⟨3872814,4132833⟩,
  ⟨3872743,4132766⟩,
  ⟨3872671,4132699⟩,
  ⟨3872600,4132631⟩,
  ⟨3872528,4132564⟩,
  ⟨3872456,4132496⟩,
  ⟨3872385,4132429⟩,
  ⟨3872313,4132362⟩,
  ⟨3872242,4132294⟩,
  ⟨3872170,4132227⟩,
  ⟨3872099,4132160⟩,
  ⟨3872027,4132092⟩,
  ⟨3871956,4132025⟩,
  ⟨3871884,4131958⟩,
  ⟨3871813,4131890⟩,
  ⟨3871741,4131823⟩,
  ⟨3871670,4131756⟩,
  ⟨3871598,4131689⟩,
  ⟨3871527,4131621⟩,
  ⟨3871455,4131554⟩,
  ⟨3871384,4131487⟩,
  ⟨3871312,4131420⟩,
  ⟨3871241,4131352⟩,
  ⟨3871169,4131285⟩,
  ⟨3871098,4131218⟩,
  ⟨3871027,4131151⟩,
  ⟨3870955,4131083⟩,
  ⟨3870884,4131016⟩,
  ⟨3870812,4130949⟩,
  ⟨3870741,4130882⟩,
  ⟨3870670,4130815⟩,
  ⟨3870598,4130748⟩
]

theorem screenA433200Block06816_06848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06816 screenA433200Boundary06848 screenA433200Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6816 screenA433200Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06848_06880 : List CellEndpoint := [
  ⟨3870527,4130681⟩,
  ⟨3870456,4130613⟩,
  ⟨3870384,4130546⟩,
  ⟨3870313,4130479⟩,
  ⟨3870242,4130412⟩,
  ⟨3870170,4130345⟩,
  ⟨3870099,4130278⟩,
  ⟨3870028,4130211⟩,
  ⟨3869957,4130144⟩,
  ⟨3869885,4130077⟩,
  ⟨3869814,4130010⟩,
  ⟨3869743,4129943⟩,
  ⟨3869672,4129876⟩,
  ⟨3869600,4129809⟩,
  ⟨3869529,4129741⟩,
  ⟨3869458,4129674⟩,
  ⟨3869387,4129607⟩,
  ⟨3869315,4129540⟩,
  ⟨3869244,4129474⟩,
  ⟨3869173,4129407⟩,
  ⟨3869102,4129340⟩,
  ⟨3869031,4129273⟩,
  ⟨3868960,4129206⟩,
  ⟨3868889,4129139⟩,
  ⟨3868817,4129072⟩,
  ⟨3868746,4129005⟩,
  ⟨3868675,4128938⟩,
  ⟨3868604,4128871⟩,
  ⟨3868533,4128804⟩,
  ⟨3868462,4128737⟩,
  ⟨3868391,4128670⟩,
  ⟨3868320,4128604⟩
]

theorem screenA433200Block06848_06880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06848 screenA433200Boundary06880 screenA433200Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6848 screenA433200Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06880_06912 : List CellEndpoint := [
  ⟨3868249,4128537⟩,
  ⟨3868178,4128470⟩,
  ⟨3868107,4128403⟩,
  ⟨3868036,4128336⟩,
  ⟨3867965,4128269⟩,
  ⟨3867894,4128203⟩,
  ⟨3867823,4128136⟩,
  ⟨3867752,4128069⟩,
  ⟨3867681,4128002⟩,
  ⟨3867610,4127935⟩,
  ⟨3867539,4127869⟩,
  ⟨3867468,4127802⟩,
  ⟨3867397,4127735⟩,
  ⟨3867326,4127668⟩,
  ⟨3867255,4127602⟩,
  ⟨3867184,4127535⟩,
  ⟨3867113,4127468⟩,
  ⟨3867042,4127401⟩,
  ⟨3866971,4127335⟩,
  ⟨3866900,4127268⟩,
  ⟨3866829,4127201⟩,
  ⟨3866758,4127135⟩,
  ⟨3866688,4127068⟩,
  ⟨3866617,4127001⟩,
  ⟨3866546,4126935⟩,
  ⟨3866475,4126868⟩,
  ⟨3866404,4126801⟩,
  ⟨3866333,4126735⟩,
  ⟨3866263,4126668⟩,
  ⟨3866192,4126602⟩,
  ⟨3866121,4126535⟩,
  ⟨3866050,4126468⟩
]

theorem screenA433200Block06880_06912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06880 screenA433200Boundary06912 screenA433200Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6880 screenA433200Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06912_06944 : List CellEndpoint := [
  ⟨3865980,4126402⟩,
  ⟨3865909,4126335⟩,
  ⟨3865838,4126269⟩,
  ⟨3865767,4126202⟩,
  ⟨3865697,4126136⟩,
  ⟨3865626,4126069⟩,
  ⟨3865555,4126003⟩,
  ⟨3865484,4125936⟩,
  ⟨3865414,4125870⟩,
  ⟨3865343,4125803⟩,
  ⟨3865272,4125737⟩,
  ⟨3865202,4125670⟩,
  ⟨3865131,4125604⟩,
  ⟨3865060,4125537⟩,
  ⟨3864990,4125471⟩,
  ⟨3864919,4125404⟩,
  ⟨3864848,4125338⟩,
  ⟨3864778,4125271⟩,
  ⟨3864707,4125205⟩,
  ⟨3864637,4125138⟩,
  ⟨3864566,4125072⟩,
  ⟨3864495,4125006⟩,
  ⟨3864425,4124939⟩,
  ⟨3864354,4124873⟩,
  ⟨3864284,4124807⟩,
  ⟨3864213,4124740⟩,
  ⟨3864143,4124674⟩,
  ⟨3864072,4124607⟩,
  ⟨3864002,4124541⟩,
  ⟨3863931,4124475⟩,
  ⟨3863861,4124408⟩,
  ⟨3863790,4124342⟩
]

theorem screenA433200Block06912_06944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06912 screenA433200Boundary06944 screenA433200Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6912 screenA433200Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06944_06976 : List CellEndpoint := [
  ⟨3863720,4124276⟩,
  ⟨3863649,4124210⟩,
  ⟨3863579,4124143⟩,
  ⟨3863508,4124077⟩,
  ⟨3863438,4124011⟩,
  ⟨3863367,4123944⟩,
  ⟨3863297,4123878⟩,
  ⟨3863226,4123812⟩,
  ⟨3863156,4123746⟩,
  ⟨3863086,4123680⟩,
  ⟨3863015,4123613⟩,
  ⟨3862945,4123547⟩,
  ⟨3862874,4123481⟩,
  ⟨3862804,4123415⟩,
  ⟨3862734,4123349⟩,
  ⟨3862663,4123282⟩,
  ⟨3862593,4123216⟩,
  ⟨3862523,4123150⟩,
  ⟨3862452,4123084⟩,
  ⟨3862382,4123018⟩,
  ⟨3862312,4122952⟩,
  ⟨3862241,4122885⟩,
  ⟨3862171,4122819⟩,
  ⟨3862101,4122753⟩,
  ⟨3862031,4122687⟩,
  ⟨3861960,4122621⟩,
  ⟨3861890,4122555⟩,
  ⟨3861820,4122489⟩,
  ⟨3861749,4122423⟩,
  ⟨3861679,4122357⟩,
  ⟨3861609,4122291⟩,
  ⟨3861539,4122225⟩
]

theorem screenA433200Block06944_06976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06944 screenA433200Boundary06976 screenA433200Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6944 screenA433200Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06976_07008 : List CellEndpoint := [
  ⟨3861469,4122159⟩,
  ⟨3861398,4122093⟩,
  ⟨3861328,4122027⟩,
  ⟨3861258,4121961⟩,
  ⟨3861188,4121895⟩,
  ⟨3861118,4121829⟩,
  ⟨3861048,4121763⟩,
  ⟨3860977,4121697⟩,
  ⟨3860907,4121631⟩,
  ⟨3860837,4121565⟩,
  ⟨3860767,4121499⟩,
  ⟨3860697,4121433⟩,
  ⟨3860627,4121367⟩,
  ⟨3860557,4121301⟩,
  ⟨3860487,4121235⟩,
  ⟨3860417,4121169⟩,
  ⟨3860347,4121103⟩,
  ⟨3860276,4121037⟩,
  ⟨3860206,4120972⟩,
  ⟨3860136,4120906⟩,
  ⟨3860066,4120840⟩,
  ⟨3859996,4120774⟩,
  ⟨3859926,4120708⟩,
  ⟨3859856,4120642⟩,
  ⟨3859786,4120577⟩,
  ⟨3859716,4120511⟩,
  ⟨3859646,4120445⟩,
  ⟨3859576,4120379⟩,
  ⟨3859506,4120313⟩,
  ⟨3859436,4120248⟩,
  ⟨3859366,4120182⟩,
  ⟨3859297,4120116⟩
]

theorem screenA433200Block06976_07008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06976 screenA433200Boundary07008 screenA433200Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6976 screenA433200Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07008_07040 : List CellEndpoint := [
  ⟨3859227,4120050⟩,
  ⟨3859157,4119984⟩,
  ⟨3859087,4119919⟩,
  ⟨3859017,4119853⟩,
  ⟨3858947,4119787⟩,
  ⟨3858877,4119722⟩,
  ⟨3858807,4119656⟩,
  ⟨3858737,4119590⟩,
  ⟨3858667,4119524⟩,
  ⟨3858598,4119459⟩,
  ⟨3858528,4119393⟩,
  ⟨3858458,4119327⟩,
  ⟨3858388,4119262⟩,
  ⟨3858318,4119196⟩,
  ⟨3858248,4119130⟩,
  ⟨3858179,4119065⟩,
  ⟨3858109,4118999⟩,
  ⟨3858039,4118934⟩,
  ⟨3857969,4118868⟩,
  ⟨3857900,4118802⟩,
  ⟨3857830,4118737⟩,
  ⟨3857760,4118671⟩,
  ⟨3857690,4118606⟩,
  ⟨3857621,4118540⟩,
  ⟨3857551,4118475⟩,
  ⟨3857481,4118409⟩,
  ⟨3857411,4118343⟩,
  ⟨3857342,4118278⟩,
  ⟨3857272,4118212⟩,
  ⟨3857202,4118147⟩,
  ⟨3857133,4118081⟩,
  ⟨3857063,4118016⟩
]

theorem screenA433200Block07008_07040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07008 screenA433200Boundary07040 screenA433200Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7008 screenA433200Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07040_07072 : List CellEndpoint := [
  ⟨3856993,4117950⟩,
  ⟨3856924,4117885⟩,
  ⟨3856854,4117819⟩,
  ⟨3856785,4117754⟩,
  ⟨3856715,4117688⟩,
  ⟨3856645,4117623⟩,
  ⟨3856576,4117558⟩,
  ⟨3856506,4117492⟩,
  ⟨3856437,4117427⟩,
  ⟨3856367,4117361⟩,
  ⟨3856297,4117296⟩,
  ⟨3856228,4117231⟩,
  ⟨3856158,4117165⟩,
  ⟨3856089,4117100⟩,
  ⟨3856019,4117034⟩,
  ⟨3855950,4116969⟩,
  ⟨3855880,4116904⟩,
  ⟨3855811,4116838⟩,
  ⟨3855741,4116773⟩,
  ⟨3855672,4116708⟩,
  ⟨3855602,4116642⟩,
  ⟨3855533,4116577⟩,
  ⟨3855463,4116512⟩,
  ⟨3855394,4116446⟩,
  ⟨3855324,4116381⟩,
  ⟨3855255,4116316⟩,
  ⟨3855185,4116251⟩,
  ⟨3855116,4116185⟩,
  ⟨3855047,4116120⟩,
  ⟨3854977,4116055⟩,
  ⟨3854908,4115990⟩,
  ⟨3854838,4115924⟩
]

theorem screenA433200Block07040_07072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07040 screenA433200Boundary07072 screenA433200Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7040 screenA433200Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07072_07104 : List CellEndpoint := [
  ⟨3854769,4115859⟩,
  ⟨3854700,4115794⟩,
  ⟨3854630,4115729⟩,
  ⟨3854561,4115663⟩,
  ⟨3854492,4115598⟩,
  ⟨3854422,4115533⟩,
  ⟨3854353,4115468⟩,
  ⟨3854284,4115403⟩,
  ⟨3854214,4115338⟩,
  ⟨3854145,4115272⟩,
  ⟨3854076,4115207⟩,
  ⟨3854006,4115142⟩,
  ⟨3853937,4115077⟩,
  ⟨3853868,4115012⟩,
  ⟨3853799,4114947⟩,
  ⟨3853729,4114882⟩,
  ⟨3853660,4114817⟩,
  ⟨3853591,4114752⟩,
  ⟨3853522,4114686⟩,
  ⟨3853453,4114621⟩,
  ⟨3853383,4114556⟩,
  ⟨3853314,4114491⟩,
  ⟨3853245,4114426⟩,
  ⟨3853176,4114361⟩,
  ⟨3853107,4114296⟩,
  ⟨3853037,4114231⟩,
  ⟨3852968,4114166⟩,
  ⟨3852899,4114101⟩,
  ⟨3852830,4114036⟩,
  ⟨3852761,4113971⟩,
  ⟨3852692,4113906⟩,
  ⟨3852623,4113841⟩
]

theorem screenA433200Block07072_07104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07072 screenA433200Boundary07104 screenA433200Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7072 screenA433200Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07104_07136 : List CellEndpoint := [
  ⟨3852553,4113776⟩,
  ⟨3852484,4113711⟩,
  ⟨3852415,4113646⟩,
  ⟨3852346,4113581⟩,
  ⟨3852277,4113516⟩,
  ⟨3852208,4113452⟩,
  ⟨3852139,4113387⟩,
  ⟨3852070,4113322⟩,
  ⟨3852001,4113257⟩,
  ⟨3851932,4113192⟩,
  ⟨3851863,4113127⟩,
  ⟨3851794,4113062⟩,
  ⟨3851725,4112997⟩,
  ⟨3851656,4112933⟩,
  ⟨3851587,4112868⟩,
  ⟨3851518,4112803⟩,
  ⟨3851449,4112738⟩,
  ⟨3851380,4112673⟩,
  ⟨3851311,4112608⟩,
  ⟨3851242,4112544⟩,
  ⟨3851173,4112479⟩,
  ⟨3851104,4112414⟩,
  ⟨3851035,4112349⟩,
  ⟨3850966,4112284⟩,
  ⟨3850897,4112220⟩,
  ⟨3850828,4112155⟩,
  ⟨3850760,4112090⟩,
  ⟨3850691,4112025⟩,
  ⟨3850622,4111961⟩,
  ⟨3850553,4111896⟩,
  ⟨3850484,4111831⟩,
  ⟨3850415,4111767⟩
]

theorem screenA433200Block07104_07136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07104 screenA433200Boundary07136 screenA433200Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7104 screenA433200Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07136_07168 : List CellEndpoint := [
  ⟨3850346,4111702⟩,
  ⟨3850278,4111637⟩,
  ⟨3850209,4111572⟩,
  ⟨3850140,4111508⟩,
  ⟨3850071,4111443⟩,
  ⟨3850002,4111378⟩,
  ⟨3849934,4111314⟩,
  ⟨3849865,4111249⟩,
  ⟨3849796,4111185⟩,
  ⟨3849727,4111120⟩,
  ⟨3849658,4111055⟩,
  ⟨3849590,4110991⟩,
  ⟨3849521,4110926⟩,
  ⟨3849452,4110861⟩,
  ⟨3849384,4110797⟩,
  ⟨3849315,4110732⟩,
  ⟨3849246,4110668⟩,
  ⟨3849177,4110603⟩,
  ⟨3849109,4110539⟩,
  ⟨3849040,4110474⟩,
  ⟨3848971,4110410⟩,
  ⟨3848903,4110345⟩,
  ⟨3848834,4110281⟩,
  ⟨3848765,4110216⟩,
  ⟨3848697,4110152⟩,
  ⟨3848628,4110087⟩,
  ⟨3848560,4110023⟩,
  ⟨3848491,4109958⟩,
  ⟨3848422,4109894⟩,
  ⟨3848354,4109829⟩,
  ⟨3848285,4109765⟩,
  ⟨3848217,4109700⟩
]

theorem screenA433200Block07136_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07136 screenA433200Boundary07168 screenA433200Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7136 screenA433200Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06656_06720 : List CellEndpoint := screenA433200Rows06656_06688++screenA433200Rows06688_06720
theorem screenA433200Block06656_06720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06656 screenA433200Boundary06720 screenA433200Rows06656_06720 :=
  screenA433200Block06656_06688.append screenA433200Block06688_06720

def screenA433200Rows06720_06784 : List CellEndpoint := screenA433200Rows06720_06752++screenA433200Rows06752_06784
theorem screenA433200Block06720_06784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06720 screenA433200Boundary06784 screenA433200Rows06720_06784 :=
  screenA433200Block06720_06752.append screenA433200Block06752_06784

def screenA433200Rows06656_06784 : List CellEndpoint := screenA433200Rows06656_06720++screenA433200Rows06720_06784
theorem screenA433200Block06656_06784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06656 screenA433200Boundary06784 screenA433200Rows06656_06784 :=
  screenA433200Block06656_06720.append screenA433200Block06720_06784

def screenA433200Rows06784_06848 : List CellEndpoint := screenA433200Rows06784_06816++screenA433200Rows06816_06848
theorem screenA433200Block06784_06848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06784 screenA433200Boundary06848 screenA433200Rows06784_06848 :=
  screenA433200Block06784_06816.append screenA433200Block06816_06848

def screenA433200Rows06848_06912 : List CellEndpoint := screenA433200Rows06848_06880++screenA433200Rows06880_06912
theorem screenA433200Block06848_06912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06848 screenA433200Boundary06912 screenA433200Rows06848_06912 :=
  screenA433200Block06848_06880.append screenA433200Block06880_06912

def screenA433200Rows06784_06912 : List CellEndpoint := screenA433200Rows06784_06848++screenA433200Rows06848_06912
theorem screenA433200Block06784_06912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06784 screenA433200Boundary06912 screenA433200Rows06784_06912 :=
  screenA433200Block06784_06848.append screenA433200Block06848_06912

def screenA433200Rows06656_06912 : List CellEndpoint := screenA433200Rows06656_06784++screenA433200Rows06784_06912
theorem screenA433200Block06656_06912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06656 screenA433200Boundary06912 screenA433200Rows06656_06912 :=
  screenA433200Block06656_06784.append screenA433200Block06784_06912

def screenA433200Rows06912_06976 : List CellEndpoint := screenA433200Rows06912_06944++screenA433200Rows06944_06976
theorem screenA433200Block06912_06976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06912 screenA433200Boundary06976 screenA433200Rows06912_06976 :=
  screenA433200Block06912_06944.append screenA433200Block06944_06976

def screenA433200Rows06976_07040 : List CellEndpoint := screenA433200Rows06976_07008++screenA433200Rows07008_07040
theorem screenA433200Block06976_07040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06976 screenA433200Boundary07040 screenA433200Rows06976_07040 :=
  screenA433200Block06976_07008.append screenA433200Block07008_07040

def screenA433200Rows06912_07040 : List CellEndpoint := screenA433200Rows06912_06976++screenA433200Rows06976_07040
theorem screenA433200Block06912_07040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06912 screenA433200Boundary07040 screenA433200Rows06912_07040 :=
  screenA433200Block06912_06976.append screenA433200Block06976_07040

def screenA433200Rows07040_07104 : List CellEndpoint := screenA433200Rows07040_07072++screenA433200Rows07072_07104
theorem screenA433200Block07040_07104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07040 screenA433200Boundary07104 screenA433200Rows07040_07104 :=
  screenA433200Block07040_07072.append screenA433200Block07072_07104

def screenA433200Rows07104_07168 : List CellEndpoint := screenA433200Rows07104_07136++screenA433200Rows07136_07168
theorem screenA433200Block07104_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07104 screenA433200Boundary07168 screenA433200Rows07104_07168 :=
  screenA433200Block07104_07136.append screenA433200Block07136_07168

def screenA433200Rows07040_07168 : List CellEndpoint := screenA433200Rows07040_07104++screenA433200Rows07104_07168
theorem screenA433200Block07040_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07040 screenA433200Boundary07168 screenA433200Rows07040_07168 :=
  screenA433200Block07040_07104.append screenA433200Block07104_07168

def screenA433200Rows06912_07168 : List CellEndpoint := screenA433200Rows06912_07040++screenA433200Rows07040_07168
theorem screenA433200Block06912_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06912 screenA433200Boundary07168 screenA433200Rows06912_07168 :=
  screenA433200Block06912_07040.append screenA433200Block07040_07168

def screenA433200Rows06656_07168 : List CellEndpoint := screenA433200Rows06656_06912++screenA433200Rows06912_07168
theorem screenA433200Block06656_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06656 screenA433200Boundary07168 screenA433200Rows06656_07168 :=
  screenA433200Block06656_06912.append screenA433200Block06912_07168

end V8.RealModel.ScreenGrid
