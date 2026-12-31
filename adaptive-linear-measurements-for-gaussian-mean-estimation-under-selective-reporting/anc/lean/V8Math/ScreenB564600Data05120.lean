import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows05120_05152 : List CellEndpoint := [
  ⟨4075218,4324078⟩,
  ⟨4075127,4323992⟩,
  ⟨4075037,4323906⟩,
  ⟨4074946,4323820⟩,
  ⟨4074855,4323734⟩,
  ⟨4074764,4323648⟩,
  ⟨4074673,4323562⟩,
  ⟨4074582,4323476⟩,
  ⟨4074492,4323390⟩,
  ⟨4074401,4323304⟩,
  ⟨4074310,4323218⟩,
  ⟨4074219,4323132⟩,
  ⟨4074129,4323046⟩,
  ⟨4074038,4322960⟩,
  ⟨4073947,4322874⟩,
  ⟨4073857,4322788⟩,
  ⟨4073766,4322702⟩,
  ⟨4073675,4322616⟩,
  ⟨4073585,4322531⟩,
  ⟨4073494,4322445⟩,
  ⟨4073404,4322359⟩,
  ⟨4073313,4322273⟩,
  ⟨4073223,4322187⟩,
  ⟨4073132,4322102⟩,
  ⟨4073041,4322016⟩,
  ⟨4072951,4321930⟩,
  ⟨4072860,4321844⟩,
  ⟨4072770,4321759⟩,
  ⟨4072680,4321673⟩,
  ⟨4072589,4321587⟩,
  ⟨4072499,4321501⟩,
  ⟨4072408,4321416⟩
]

theorem screenB564600Block05120_05152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary05152 screenB564600Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5120 screenB564600Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05152_05184 : List CellEndpoint := [
  ⟨4072318,4321330⟩,
  ⟨4072228,4321244⟩,
  ⟨4072137,4321159⟩,
  ⟨4072047,4321073⟩,
  ⟨4071956,4320988⟩,
  ⟨4071866,4320902⟩,
  ⟨4071776,4320817⟩,
  ⟨4071686,4320731⟩,
  ⟨4071595,4320645⟩,
  ⟨4071505,4320560⟩,
  ⟨4071415,4320474⟩,
  ⟨4071325,4320389⟩,
  ⟨4071234,4320303⟩,
  ⟨4071144,4320218⟩,
  ⟨4071054,4320133⟩,
  ⟨4070964,4320047⟩,
  ⟨4070874,4319962⟩,
  ⟨4070784,4319876⟩,
  ⟨4070693,4319791⟩,
  ⟨4070603,4319706⟩,
  ⟨4070513,4319620⟩,
  ⟨4070423,4319535⟩,
  ⟨4070333,4319450⟩,
  ⟨4070243,4319364⟩,
  ⟨4070153,4319279⟩,
  ⟨4070063,4319194⟩,
  ⟨4069973,4319109⟩,
  ⟨4069883,4319023⟩,
  ⟨4069793,4318938⟩,
  ⟨4069703,4318853⟩,
  ⟨4069613,4318768⟩,
  ⟨4069523,4318682⟩
]

theorem screenB564600Block05152_05184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05152 screenB564600Boundary05184 screenB564600Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5152 screenB564600Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05184_05216 : List CellEndpoint := [
  ⟨4069433,4318597⟩,
  ⟨4069344,4318512⟩,
  ⟨4069254,4318427⟩,
  ⟨4069164,4318342⟩,
  ⟨4069074,4318257⟩,
  ⟨4068984,4318172⟩,
  ⟨4068894,4318087⟩,
  ⟨4068805,4318001⟩,
  ⟨4068715,4317916⟩,
  ⟨4068625,4317831⟩,
  ⟨4068535,4317746⟩,
  ⟨4068446,4317661⟩,
  ⟨4068356,4317576⟩,
  ⟨4068266,4317491⟩,
  ⟨4068177,4317406⟩,
  ⟨4068087,4317321⟩,
  ⟨4067997,4317237⟩,
  ⟨4067908,4317152⟩,
  ⟨4067818,4317067⟩,
  ⟨4067728,4316982⟩,
  ⟨4067639,4316897⟩,
  ⟨4067549,4316812⟩,
  ⟨4067460,4316727⟩,
  ⟨4067370,4316642⟩,
  ⟨4067281,4316558⟩,
  ⟨4067191,4316473⟩,
  ⟨4067102,4316388⟩,
  ⟨4067012,4316303⟩,
  ⟨4066923,4316219⟩,
  ⟨4066833,4316134⟩,
  ⟨4066744,4316049⟩,
  ⟨4066654,4315964⟩
]

theorem screenB564600Block05184_05216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05184 screenB564600Boundary05216 screenB564600Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5184 screenB564600Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05216_05248 : List CellEndpoint := [
  ⟨4066565,4315880⟩,
  ⟨4066476,4315795⟩,
  ⟨4066386,4315710⟩,
  ⟨4066297,4315626⟩,
  ⟨4066207,4315541⟩,
  ⟨4066118,4315456⟩,
  ⟨4066029,4315372⟩,
  ⟨4065940,4315287⟩,
  ⟨4065850,4315203⟩,
  ⟨4065761,4315118⟩,
  ⟨4065672,4315034⟩,
  ⟨4065583,4314949⟩,
  ⟨4065493,4314864⟩,
  ⟨4065404,4314780⟩,
  ⟨4065315,4314695⟩,
  ⟨4065226,4314611⟩,
  ⟨4065137,4314527⟩,
  ⟨4065047,4314442⟩,
  ⟨4064958,4314358⟩,
  ⟨4064869,4314273⟩,
  ⟨4064780,4314189⟩,
  ⟨4064691,4314104⟩,
  ⟨4064602,4314020⟩,
  ⟨4064513,4313936⟩,
  ⟨4064424,4313851⟩,
  ⟨4064335,4313767⟩,
  ⟨4064246,4313683⟩,
  ⟨4064157,4313598⟩,
  ⟨4064068,4313514⟩,
  ⟨4063979,4313430⟩,
  ⟨4063890,4313346⟩,
  ⟨4063801,4313261⟩
]

theorem screenB564600Block05216_05248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05216 screenB564600Boundary05248 screenB564600Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5216 screenB564600Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05248_05280 : List CellEndpoint := [
  ⟨4063712,4313177⟩,
  ⟨4063623,4313093⟩,
  ⟨4063534,4313009⟩,
  ⟨4063445,4312925⟩,
  ⟨4063357,4312840⟩,
  ⟨4063268,4312756⟩,
  ⟨4063179,4312672⟩,
  ⟨4063090,4312588⟩,
  ⟨4063001,4312504⟩,
  ⟨4062913,4312420⟩,
  ⟨4062824,4312336⟩,
  ⟨4062735,4312252⟩,
  ⟨4062646,4312168⟩,
  ⟨4062558,4312083⟩,
  ⟨4062469,4311999⟩,
  ⟨4062380,4311915⟩,
  ⟨4062292,4311831⟩,
  ⟨4062203,4311747⟩,
  ⟨4062114,4311664⟩,
  ⟨4062026,4311580⟩,
  ⟨4061937,4311496⟩,
  ⟨4061848,4311412⟩,
  ⟨4061760,4311328⟩,
  ⟨4061671,4311244⟩,
  ⟨4061583,4311160⟩,
  ⟨4061494,4311076⟩,
  ⟨4061406,4310992⟩,
  ⟨4061317,4310908⟩,
  ⟨4061229,4310825⟩,
  ⟨4061140,4310741⟩,
  ⟨4061052,4310657⟩,
  ⟨4060963,4310573⟩
]

theorem screenB564600Block05248_05280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05248 screenB564600Boundary05280 screenB564600Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5248 screenB564600Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05280_05312 : List CellEndpoint := [
  ⟨4060875,4310489⟩,
  ⟨4060786,4310406⟩,
  ⟨4060698,4310322⟩,
  ⟨4060610,4310238⟩,
  ⟨4060521,4310155⟩,
  ⟨4060433,4310071⟩,
  ⟨4060345,4309987⟩,
  ⟨4060256,4309904⟩,
  ⟨4060168,4309820⟩,
  ⟨4060080,4309736⟩,
  ⟨4059991,4309653⟩,
  ⟨4059903,4309569⟩,
  ⟨4059815,4309485⟩,
  ⟨4059727,4309402⟩,
  ⟨4059638,4309318⟩,
  ⟨4059550,4309235⟩,
  ⟨4059462,4309151⟩,
  ⟨4059374,4309068⟩,
  ⟨4059286,4308984⟩,
  ⟨4059197,4308901⟩,
  ⟨4059109,4308817⟩,
  ⟨4059021,4308734⟩,
  ⟨4058933,4308650⟩,
  ⟨4058845,4308567⟩,
  ⟨4058757,4308483⟩,
  ⟨4058669,4308400⟩,
  ⟨4058581,4308317⟩,
  ⟨4058493,4308233⟩,
  ⟨4058405,4308150⟩,
  ⟨4058317,4308067⟩,
  ⟨4058229,4307983⟩,
  ⟨4058141,4307900⟩
]

theorem screenB564600Block05280_05312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05280 screenB564600Boundary05312 screenB564600Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5280 screenB564600Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05312_05344 : List CellEndpoint := [
  ⟨4058053,4307817⟩,
  ⟨4057965,4307733⟩,
  ⟨4057877,4307650⟩,
  ⟨4057789,4307567⟩,
  ⟨4057701,4307483⟩,
  ⟨4057613,4307400⟩,
  ⟨4057525,4307317⟩,
  ⟨4057438,4307234⟩,
  ⟨4057350,4307151⟩,
  ⟨4057262,4307067⟩,
  ⟨4057174,4306984⟩,
  ⟨4057086,4306901⟩,
  ⟨4056998,4306818⟩,
  ⟨4056911,4306735⟩,
  ⟨4056823,4306652⟩,
  ⟨4056735,4306569⟩,
  ⟨4056647,4306486⟩,
  ⟨4056560,4306403⟩,
  ⟨4056472,4306319⟩,
  ⟨4056384,4306236⟩,
  ⟨4056297,4306153⟩,
  ⟨4056209,4306070⟩,
  ⟨4056121,4305987⟩,
  ⟨4056034,4305904⟩,
  ⟨4055946,4305821⟩,
  ⟨4055859,4305738⟩,
  ⟨4055771,4305656⟩,
  ⟨4055684,4305573⟩,
  ⟨4055596,4305490⟩,
  ⟨4055508,4305407⟩,
  ⟨4055421,4305324⟩,
  ⟨4055333,4305241⟩
]

theorem screenB564600Block05312_05344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05312 screenB564600Boundary05344 screenB564600Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5312 screenB564600Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05344_05376 : List CellEndpoint := [
  ⟨4055246,4305158⟩,
  ⟨4055158,4305075⟩,
  ⟨4055071,4304993⟩,
  ⟨4054984,4304910⟩,
  ⟨4054896,4304827⟩,
  ⟨4054809,4304744⟩,
  ⟨4054721,4304661⟩,
  ⟨4054634,4304579⟩,
  ⟨4054547,4304496⟩,
  ⟨4054459,4304413⟩,
  ⟨4054372,4304330⟩,
  ⟨4054285,4304248⟩,
  ⟨4054197,4304165⟩,
  ⟨4054110,4304082⟩,
  ⟨4054023,4304000⟩,
  ⟨4053935,4303917⟩,
  ⟨4053848,4303834⟩,
  ⟨4053761,4303752⟩,
  ⟨4053674,4303669⟩,
  ⟨4053587,4303587⟩,
  ⟨4053499,4303504⟩,
  ⟨4053412,4303421⟩,
  ⟨4053325,4303339⟩,
  ⟨4053238,4303256⟩,
  ⟨4053151,4303174⟩,
  ⟨4053064,4303091⟩,
  ⟨4052976,4303009⟩,
  ⟨4052889,4302926⟩,
  ⟨4052802,4302844⟩,
  ⟨4052715,4302761⟩,
  ⟨4052628,4302679⟩,
  ⟨4052541,4302597⟩
]

theorem screenB564600Block05344_05376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05344 screenB564600Boundary05376 screenB564600Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5344 screenB564600Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05376_05408 : List CellEndpoint := [
  ⟨4052454,4302514⟩,
  ⟨4052367,4302432⟩,
  ⟨4052280,4302349⟩,
  ⟨4052193,4302267⟩,
  ⟨4052106,4302185⟩,
  ⟨4052019,4302102⟩,
  ⟨4051932,4302020⟩,
  ⟨4051845,4301938⟩,
  ⟨4051758,4301855⟩,
  ⟨4051672,4301773⟩,
  ⟨4051585,4301691⟩,
  ⟨4051498,4301609⟩,
  ⟨4051411,4301526⟩,
  ⟨4051324,4301444⟩,
  ⟨4051237,4301362⟩,
  ⟨4051151,4301280⟩,
  ⟨4051064,4301198⟩,
  ⟨4050977,4301115⟩,
  ⟨4050890,4301033⟩,
  ⟨4050803,4300951⟩,
  ⟨4050717,4300869⟩,
  ⟨4050630,4300787⟩,
  ⟨4050543,4300705⟩,
  ⟨4050457,4300623⟩,
  ⟨4050370,4300541⟩,
  ⟨4050283,4300459⟩,
  ⟨4050197,4300376⟩,
  ⟨4050110,4300294⟩,
  ⟨4050023,4300212⟩,
  ⟨4049937,4300130⟩,
  ⟨4049850,4300048⟩,
  ⟨4049764,4299966⟩
]

theorem screenB564600Block05376_05408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05376 screenB564600Boundary05408 screenB564600Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5376 screenB564600Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05408_05440 : List CellEndpoint := [
  ⟨4049677,4299884⟩,
  ⟨4049591,4299803⟩,
  ⟨4049504,4299721⟩,
  ⟨4049417,4299639⟩,
  ⟨4049331,4299557⟩,
  ⟨4049244,4299475⟩,
  ⟨4049158,4299393⟩,
  ⟨4049072,4299311⟩,
  ⟨4048985,4299229⟩,
  ⟨4048899,4299147⟩,
  ⟨4048812,4299066⟩,
  ⟨4048726,4298984⟩,
  ⟨4048639,4298902⟩,
  ⟨4048553,4298820⟩,
  ⟨4048467,4298738⟩,
  ⟨4048380,4298657⟩,
  ⟨4048294,4298575⟩,
  ⟨4048208,4298493⟩,
  ⟨4048121,4298411⟩,
  ⟨4048035,4298330⟩,
  ⟨4047949,4298248⟩,
  ⟨4047863,4298166⟩,
  ⟨4047776,4298085⟩,
  ⟨4047690,4298003⟩,
  ⟨4047604,4297921⟩,
  ⟨4047518,4297840⟩,
  ⟨4047431,4297758⟩,
  ⟨4047345,4297677⟩,
  ⟨4047259,4297595⟩,
  ⟨4047173,4297513⟩,
  ⟨4047087,4297432⟩,
  ⟨4047001,4297350⟩
]

theorem screenB564600Block05408_05440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05408 screenB564600Boundary05440 screenB564600Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5408 screenB564600Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05440_05472 : List CellEndpoint := [
  ⟨4046915,4297269⟩,
  ⟨4046829,4297187⟩,
  ⟨4046742,4297106⟩,
  ⟨4046656,4297024⟩,
  ⟨4046570,4296943⟩,
  ⟨4046484,4296861⟩,
  ⟨4046398,4296780⟩,
  ⟨4046312,4296698⟩,
  ⟨4046226,4296617⟩,
  ⟨4046140,4296536⟩,
  ⟨4046054,4296454⟩,
  ⟨4045968,4296373⟩,
  ⟨4045882,4296291⟩,
  ⟨4045797,4296210⟩,
  ⟨4045711,4296129⟩,
  ⟨4045625,4296047⟩,
  ⟨4045539,4295966⟩,
  ⟨4045453,4295885⟩,
  ⟨4045367,4295804⟩,
  ⟨4045281,4295722⟩,
  ⟨4045196,4295641⟩,
  ⟨4045110,4295560⟩,
  ⟨4045024,4295479⟩,
  ⟨4044938,4295397⟩,
  ⟨4044852,4295316⟩,
  ⟨4044767,4295235⟩,
  ⟨4044681,4295154⟩,
  ⟨4044595,4295073⟩,
  ⟨4044509,4294991⟩,
  ⟨4044424,4294910⟩,
  ⟨4044338,4294829⟩,
  ⟨4044252,4294748⟩
]

theorem screenB564600Block05440_05472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05440 screenB564600Boundary05472 screenB564600Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5440 screenB564600Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05472_05504 : List CellEndpoint := [
  ⟨4044167,4294667⟩,
  ⟨4044081,4294586⟩,
  ⟨4043995,4294505⟩,
  ⟨4043910,4294424⟩,
  ⟨4043824,4294343⟩,
  ⟨4043739,4294262⟩,
  ⟨4043653,4294181⟩,
  ⟨4043568,4294100⟩,
  ⟨4043482,4294019⟩,
  ⟨4043396,4293938⟩,
  ⟨4043311,4293857⟩,
  ⟨4043225,4293776⟩,
  ⟨4043140,4293695⟩,
  ⟨4043054,4293614⟩,
  ⟨4042969,4293533⟩,
  ⟨4042884,4293452⟩,
  ⟨4042798,4293371⟩,
  ⟨4042713,4293290⟩,
  ⟨4042627,4293209⟩,
  ⟨4042542,4293129⟩,
  ⟨4042457,4293048⟩,
  ⟨4042371,4292967⟩,
  ⟨4042286,4292886⟩,
  ⟨4042201,4292805⟩,
  ⟨4042115,4292725⟩,
  ⟨4042030,4292644⟩,
  ⟨4041945,4292563⟩,
  ⟨4041859,4292482⟩,
  ⟨4041774,4292402⟩,
  ⟨4041689,4292321⟩,
  ⟨4041604,4292240⟩,
  ⟨4041518,4292160⟩
]

theorem screenB564600Block05472_05504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05472 screenB564600Boundary05504 screenB564600Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5472 screenB564600Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05504_05536 : List CellEndpoint := [
  ⟨4041433,4292079⟩,
  ⟨4041348,4291998⟩,
  ⟨4041263,4291918⟩,
  ⟨4041178,4291837⟩,
  ⟨4041092,4291756⟩,
  ⟨4041007,4291676⟩,
  ⟨4040922,4291595⟩,
  ⟨4040837,4291515⟩,
  ⟨4040752,4291434⟩,
  ⟨4040667,4291353⟩,
  ⟨4040582,4291273⟩,
  ⟨4040497,4291192⟩,
  ⟨4040412,4291112⟩,
  ⟨4040327,4291031⟩,
  ⟨4040242,4290951⟩,
  ⟨4040157,4290870⟩,
  ⟨4040072,4290790⟩,
  ⟨4039987,4290710⟩,
  ⟨4039902,4290629⟩,
  ⟨4039817,4290549⟩,
  ⟨4039732,4290468⟩,
  ⟨4039647,4290388⟩,
  ⟨4039562,4290307⟩,
  ⟨4039477,4290227⟩,
  ⟨4039392,4290147⟩,
  ⟨4039307,4290066⟩,
  ⟨4039222,4289986⟩,
  ⟨4039138,4289906⟩,
  ⟨4039053,4289825⟩,
  ⟨4038968,4289745⟩,
  ⟨4038883,4289665⟩,
  ⟨4038798,4289585⟩
]

theorem screenB564600Block05504_05536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05504 screenB564600Boundary05536 screenB564600Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5504 screenB564600Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05536_05568 : List CellEndpoint := [
  ⟨4038714,4289504⟩,
  ⟨4038629,4289424⟩,
  ⟨4038544,4289344⟩,
  ⟨4038459,4289264⟩,
  ⟨4038375,4289184⟩,
  ⟨4038290,4289103⟩,
  ⟨4038205,4289023⟩,
  ⟨4038121,4288943⟩,
  ⟨4038036,4288863⟩,
  ⟨4037951,4288783⟩,
  ⟨4037867,4288703⟩,
  ⟨4037782,4288623⟩,
  ⟨4037697,4288542⟩,
  ⟨4037613,4288462⟩,
  ⟨4037528,4288382⟩,
  ⟨4037444,4288302⟩,
  ⟨4037359,4288222⟩,
  ⟨4037275,4288142⟩,
  ⟨4037190,4288062⟩,
  ⟨4037106,4287982⟩,
  ⟨4037021,4287902⟩,
  ⟨4036937,4287822⟩,
  ⟨4036852,4287742⟩,
  ⟨4036768,4287662⟩,
  ⟨4036683,4287582⟩,
  ⟨4036599,4287502⟩,
  ⟨4036514,4287423⟩,
  ⟨4036430,4287343⟩,
  ⟨4036346,4287263⟩,
  ⟨4036261,4287183⟩,
  ⟨4036177,4287103⟩,
  ⟨4036092,4287023⟩
]

theorem screenB564600Block05536_05568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05536 screenB564600Boundary05568 screenB564600Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5536 screenB564600Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05568_05600 : List CellEndpoint := [
  ⟨4036008,4286943⟩,
  ⟨4035924,4286864⟩,
  ⟨4035839,4286784⟩,
  ⟨4035755,4286704⟩,
  ⟨4035671,4286624⟩,
  ⟨4035587,4286544⟩,
  ⟨4035502,4286465⟩,
  ⟨4035418,4286385⟩,
  ⟨4035334,4286305⟩,
  ⟨4035250,4286226⟩,
  ⟨4035165,4286146⟩,
  ⟨4035081,4286066⟩,
  ⟨4034997,4285986⟩,
  ⟨4034913,4285907⟩,
  ⟨4034829,4285827⟩,
  ⟨4034745,4285747⟩,
  ⟨4034661,4285668⟩,
  ⟨4034576,4285588⟩,
  ⟨4034492,4285509⟩,
  ⟨4034408,4285429⟩,
  ⟨4034324,4285350⟩,
  ⟨4034240,4285270⟩,
  ⟨4034156,4285190⟩,
  ⟨4034072,4285111⟩,
  ⟨4033988,4285031⟩,
  ⟨4033904,4284952⟩,
  ⟨4033820,4284872⟩,
  ⟨4033736,4284793⟩,
  ⟨4033652,4284713⟩,
  ⟨4033568,4284634⟩,
  ⟨4033484,4284554⟩,
  ⟨4033400,4284475⟩
]

theorem screenB564600Block05568_05600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05568 screenB564600Boundary05600 screenB564600Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5568 screenB564600Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05600_05632 : List CellEndpoint := [
  ⟨4033316,4284396⟩,
  ⟨4033233,4284316⟩,
  ⟨4033149,4284237⟩,
  ⟨4033065,4284157⟩,
  ⟨4032981,4284078⟩,
  ⟨4032897,4283999⟩,
  ⟨4032813,4283919⟩,
  ⟨4032729,4283840⟩,
  ⟨4032646,4283761⟩,
  ⟨4032562,4283681⟩,
  ⟨4032478,4283602⟩,
  ⟨4032394,4283523⟩,
  ⟨4032311,4283444⟩,
  ⟨4032227,4283364⟩,
  ⟨4032143,4283285⟩,
  ⟨4032059,4283206⟩,
  ⟨4031976,4283127⟩,
  ⟨4031892,4283048⟩,
  ⟨4031808,4282968⟩,
  ⟨4031725,4282889⟩,
  ⟨4031641,4282810⟩,
  ⟨4031557,4282731⟩,
  ⟨4031474,4282652⟩,
  ⟨4031390,4282573⟩,
  ⟨4031307,4282493⟩,
  ⟨4031223,4282414⟩,
  ⟨4031140,4282335⟩,
  ⟨4031056,4282256⟩,
  ⟨4030972,4282177⟩,
  ⟨4030889,4282098⟩,
  ⟨4030805,4282019⟩,
  ⟨4030722,4281940⟩
]

theorem screenB564600Block05600_05632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05600 screenB564600Boundary05632 screenB564600Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5600 screenB564600Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05632_05664 : List CellEndpoint := [
  ⟨4030638,4281861⟩,
  ⟨4030555,4281782⟩,
  ⟨4030472,4281703⟩,
  ⟨4030388,4281624⟩,
  ⟨4030305,4281545⟩,
  ⟨4030221,4281466⟩,
  ⟨4030138,4281387⟩,
  ⟨4030054,4281308⟩,
  ⟨4029971,4281229⟩,
  ⟨4029888,4281151⟩,
  ⟨4029804,4281072⟩,
  ⟨4029721,4280993⟩,
  ⟨4029638,4280914⟩,
  ⟨4029554,4280835⟩,
  ⟨4029471,4280756⟩,
  ⟨4029388,4280677⟩,
  ⟨4029305,4280599⟩,
  ⟨4029221,4280520⟩,
  ⟨4029138,4280441⟩,
  ⟨4029055,4280362⟩,
  ⟨4028972,4280284⟩,
  ⟨4028888,4280205⟩,
  ⟨4028805,4280126⟩,
  ⟨4028722,4280047⟩,
  ⟨4028639,4279969⟩,
  ⟨4028556,4279890⟩,
  ⟨4028473,4279811⟩,
  ⟨4028389,4279733⟩,
  ⟨4028306,4279654⟩,
  ⟨4028223,4279575⟩,
  ⟨4028140,4279497⟩,
  ⟨4028057,4279418⟩
]

theorem screenB564600Block05632_05664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05632 screenB564600Boundary05664 screenB564600Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5632 screenB564600Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05664_05696 : List CellEndpoint := [
  ⟨4027974,4279339⟩,
  ⟨4027891,4279261⟩,
  ⟨4027808,4279182⟩,
  ⟨4027725,4279104⟩,
  ⟨4027642,4279025⟩,
  ⟨4027559,4278947⟩,
  ⟨4027476,4278868⟩,
  ⟨4027393,4278790⟩,
  ⟨4027310,4278711⟩,
  ⟨4027227,4278633⟩,
  ⟨4027144,4278554⟩,
  ⟨4027061,4278476⟩,
  ⟨4026978,4278397⟩,
  ⟨4026895,4278319⟩,
  ⟨4026812,4278240⟩,
  ⟨4026730,4278162⟩,
  ⟨4026647,4278084⟩,
  ⟨4026564,4278005⟩,
  ⟨4026481,4277927⟩,
  ⟨4026398,4277848⟩,
  ⟨4026315,4277770⟩,
  ⟨4026233,4277692⟩,
  ⟨4026150,4277613⟩,
  ⟨4026067,4277535⟩,
  ⟨4025984,4277457⟩,
  ⟨4025902,4277378⟩,
  ⟨4025819,4277300⟩,
  ⟨4025736,4277222⟩,
  ⟨4025654,4277144⟩,
  ⟨4025571,4277065⟩,
  ⟨4025488,4276987⟩,
  ⟨4025406,4276909⟩
]

theorem screenB564600Block05664_05696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05664 screenB564600Boundary05696 screenB564600Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5664 screenB564600Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05696_05728 : List CellEndpoint := [
  ⟨4025323,4276831⟩,
  ⟨4025240,4276753⟩,
  ⟨4025158,4276674⟩,
  ⟨4025075,4276596⟩,
  ⟨4024992,4276518⟩,
  ⟨4024910,4276440⟩,
  ⟨4024827,4276362⟩,
  ⟨4024745,4276284⟩,
  ⟨4024662,4276206⟩,
  ⟨4024580,4276127⟩,
  ⟨4024497,4276049⟩,
  ⟨4024415,4275971⟩,
  ⟨4024332,4275893⟩,
  ⟨4024250,4275815⟩,
  ⟨4024167,4275737⟩,
  ⟨4024085,4275659⟩,
  ⟨4024002,4275581⟩,
  ⟨4023920,4275503⟩,
  ⟨4023837,4275425⟩,
  ⟨4023755,4275347⟩,
  ⟨4023673,4275269⟩,
  ⟨4023590,4275191⟩,
  ⟨4023508,4275113⟩,
  ⟨4023426,4275035⟩,
  ⟨4023343,4274958⟩,
  ⟨4023261,4274880⟩,
  ⟨4023179,4274802⟩,
  ⟨4023096,4274724⟩,
  ⟨4023014,4274646⟩,
  ⟨4022932,4274568⟩,
  ⟨4022850,4274490⟩,
  ⟨4022767,4274413⟩
]

theorem screenB564600Block05696_05728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05696 screenB564600Boundary05728 screenB564600Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5696 screenB564600Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05728_05760 : List CellEndpoint := [
  ⟨4022685,4274335⟩,
  ⟨4022603,4274257⟩,
  ⟨4022521,4274179⟩,
  ⟨4022438,4274101⟩,
  ⟨4022356,4274024⟩,
  ⟨4022274,4273946⟩,
  ⟨4022192,4273868⟩,
  ⟨4022110,4273790⟩,
  ⟨4022028,4273713⟩,
  ⟨4021945,4273635⟩,
  ⟨4021863,4273557⟩,
  ⟨4021781,4273480⟩,
  ⟨4021699,4273402⟩,
  ⟨4021617,4273324⟩,
  ⟨4021535,4273247⟩,
  ⟨4021453,4273169⟩,
  ⟨4021371,4273091⟩,
  ⟨4021289,4273014⟩,
  ⟨4021207,4272936⟩,
  ⟨4021125,4272859⟩,
  ⟨4021043,4272781⟩,
  ⟨4020961,4272704⟩,
  ⟨4020879,4272626⟩,
  ⟨4020797,4272549⟩,
  ⟨4020715,4272471⟩,
  ⟨4020633,4272393⟩,
  ⟨4020551,4272316⟩,
  ⟨4020470,4272239⟩,
  ⟨4020388,4272161⟩,
  ⟨4020306,4272084⟩,
  ⟨4020224,4272006⟩,
  ⟨4020142,4271929⟩
]

theorem screenB564600Block05728_05760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05728 screenB564600Boundary05760 screenB564600Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5728 screenB564600Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05760_05792 : List CellEndpoint := [
  ⟨4020060,4271851⟩,
  ⟨4019978,4271774⟩,
  ⟨4019897,4271697⟩,
  ⟨4019815,4271619⟩,
  ⟨4019733,4271542⟩,
  ⟨4019651,4271464⟩,
  ⟨4019570,4271387⟩,
  ⟨4019488,4271310⟩,
  ⟨4019406,4271232⟩,
  ⟨4019324,4271155⟩,
  ⟨4019243,4271078⟩,
  ⟨4019161,4271001⟩,
  ⟨4019079,4270923⟩,
  ⟨4018998,4270846⟩,
  ⟨4018916,4270769⟩,
  ⟨4018834,4270691⟩,
  ⟨4018753,4270614⟩,
  ⟨4018671,4270537⟩,
  ⟨4018590,4270460⟩,
  ⟨4018508,4270383⟩,
  ⟨4018426,4270305⟩,
  ⟨4018345,4270228⟩,
  ⟨4018263,4270151⟩,
  ⟨4018182,4270074⟩,
  ⟨4018100,4269997⟩,
  ⟨4018019,4269920⟩,
  ⟨4017937,4269843⟩,
  ⟨4017856,4269766⟩,
  ⟨4017774,4269689⟩,
  ⟨4017693,4269611⟩,
  ⟨4017611,4269534⟩,
  ⟨4017530,4269457⟩
]

theorem screenB564600Block05760_05792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05760 screenB564600Boundary05792 screenB564600Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5760 screenB564600Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05792_05824 : List CellEndpoint := [
  ⟨4017448,4269380⟩,
  ⟨4017367,4269303⟩,
  ⟨4017286,4269226⟩,
  ⟨4017204,4269149⟩,
  ⟨4017123,4269072⟩,
  ⟨4017042,4268995⟩,
  ⟨4016960,4268918⟩,
  ⟨4016879,4268841⟩,
  ⟨4016798,4268765⟩,
  ⟨4016716,4268688⟩,
  ⟨4016635,4268611⟩,
  ⟨4016554,4268534⟩,
  ⟨4016472,4268457⟩,
  ⟨4016391,4268380⟩,
  ⟨4016310,4268303⟩,
  ⟨4016229,4268226⟩,
  ⟨4016147,4268149⟩,
  ⟨4016066,4268073⟩,
  ⟨4015985,4267996⟩,
  ⟨4015904,4267919⟩,
  ⟨4015823,4267842⟩,
  ⟨4015741,4267765⟩,
  ⟨4015660,4267689⟩,
  ⟨4015579,4267612⟩,
  ⟨4015498,4267535⟩,
  ⟨4015417,4267458⟩,
  ⟨4015336,4267382⟩,
  ⟨4015255,4267305⟩,
  ⟨4015174,4267228⟩,
  ⟨4015093,4267152⟩,
  ⟨4015012,4267075⟩,
  ⟨4014930,4266998⟩
]

theorem screenB564600Block05792_05824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05792 screenB564600Boundary05824 screenB564600Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5792 screenB564600Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05824_05856 : List CellEndpoint := [
  ⟨4014849,4266922⟩,
  ⟨4014768,4266845⟩,
  ⟨4014687,4266768⟩,
  ⟨4014606,4266692⟩,
  ⟨4014525,4266615⟩,
  ⟨4014444,4266539⟩,
  ⟨4014364,4266462⟩,
  ⟨4014283,4266385⟩,
  ⟨4014202,4266309⟩,
  ⟨4014121,4266232⟩,
  ⟨4014040,4266156⟩,
  ⟨4013959,4266079⟩,
  ⟨4013878,4266003⟩,
  ⟨4013797,4265926⟩,
  ⟨4013716,4265850⟩,
  ⟨4013636,4265773⟩,
  ⟨4013555,4265697⟩,
  ⟨4013474,4265620⟩,
  ⟨4013393,4265544⟩,
  ⟨4013312,4265468⟩,
  ⟨4013232,4265391⟩,
  ⟨4013151,4265315⟩,
  ⟨4013070,4265238⟩,
  ⟨4012989,4265162⟩,
  ⟨4012909,4265086⟩,
  ⟨4012828,4265009⟩,
  ⟨4012747,4264933⟩,
  ⟨4012666,4264857⟩,
  ⟨4012586,4264780⟩,
  ⟨4012505,4264704⟩,
  ⟨4012424,4264628⟩,
  ⟨4012344,4264551⟩
]

theorem screenB564600Block05824_05856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05824 screenB564600Boundary05856 screenB564600Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5824 screenB564600Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05856_05888 : List CellEndpoint := [
  ⟨4012263,4264475⟩,
  ⟨4012182,4264399⟩,
  ⟨4012102,4264323⟩,
  ⟨4012021,4264246⟩,
  ⟨4011941,4264170⟩,
  ⟨4011860,4264094⟩,
  ⟨4011780,4264018⟩,
  ⟨4011699,4263942⟩,
  ⟨4011618,4263865⟩,
  ⟨4011538,4263789⟩,
  ⟨4011457,4263713⟩,
  ⟨4011377,4263637⟩,
  ⟨4011296,4263561⟩,
  ⟨4011216,4263485⟩,
  ⟨4011136,4263409⟩,
  ⟨4011055,4263333⟩,
  ⟨4010975,4263257⟩,
  ⟨4010894,4263180⟩,
  ⟨4010814,4263104⟩,
  ⟨4010733,4263028⟩,
  ⟨4010653,4262952⟩,
  ⟨4010573,4262876⟩,
  ⟨4010492,4262800⟩,
  ⟨4010412,4262724⟩,
  ⟨4010332,4262648⟩,
  ⟨4010251,4262572⟩,
  ⟨4010171,4262496⟩,
  ⟨4010091,4262420⟩,
  ⟨4010010,4262344⟩,
  ⟨4009930,4262269⟩,
  ⟨4009850,4262193⟩,
  ⟨4009770,4262117⟩
]

theorem screenB564600Block05856_05888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05856 screenB564600Boundary05888 screenB564600Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5856 screenB564600Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05888_05920 : List CellEndpoint := [
  ⟨4009689,4262041⟩,
  ⟨4009609,4261965⟩,
  ⟨4009529,4261889⟩,
  ⟨4009449,4261813⟩,
  ⟨4009368,4261737⟩,
  ⟨4009288,4261662⟩,
  ⟨4009208,4261586⟩,
  ⟨4009128,4261510⟩,
  ⟨4009048,4261434⟩,
  ⟨4008968,4261358⟩,
  ⟨4008888,4261283⟩,
  ⟨4008807,4261207⟩,
  ⟨4008727,4261131⟩,
  ⟨4008647,4261055⟩,
  ⟨4008567,4260980⟩,
  ⟨4008487,4260904⟩,
  ⟨4008407,4260828⟩,
  ⟨4008327,4260752⟩,
  ⟨4008247,4260677⟩,
  ⟨4008167,4260601⟩,
  ⟨4008087,4260525⟩,
  ⟨4008007,4260450⟩,
  ⟨4007927,4260374⟩,
  ⟨4007847,4260298⟩,
  ⟨4007767,4260223⟩,
  ⟨4007687,4260147⟩,
  ⟨4007607,4260072⟩,
  ⟨4007527,4259996⟩,
  ⟨4007447,4259921⟩,
  ⟨4007368,4259845⟩,
  ⟨4007288,4259769⟩,
  ⟨4007208,4259694⟩
]

theorem screenB564600Block05888_05920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05888 screenB564600Boundary05920 screenB564600Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5888 screenB564600Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05920_05952 : List CellEndpoint := [
  ⟨4007128,4259618⟩,
  ⟨4007048,4259543⟩,
  ⟨4006968,4259467⟩,
  ⟨4006888,4259392⟩,
  ⟨4006809,4259316⟩,
  ⟨4006729,4259241⟩,
  ⟨4006649,4259165⟩,
  ⟨4006569,4259090⟩,
  ⟨4006490,4259015⟩,
  ⟨4006410,4258939⟩,
  ⟨4006330,4258864⟩,
  ⟨4006250,4258788⟩,
  ⟨4006171,4258713⟩,
  ⟨4006091,4258638⟩,
  ⟨4006011,4258562⟩,
  ⟨4005932,4258487⟩,
  ⟨4005852,4258412⟩,
  ⟨4005772,4258336⟩,
  ⟨4005693,4258261⟩,
  ⟨4005613,4258186⟩,
  ⟨4005533,4258110⟩,
  ⟨4005454,4258035⟩,
  ⟨4005374,4257960⟩,
  ⟨4005295,4257885⟩,
  ⟨4005215,4257809⟩,
  ⟨4005135,4257734⟩,
  ⟨4005056,4257659⟩,
  ⟨4004976,4257584⟩,
  ⟨4004897,4257508⟩,
  ⟨4004817,4257433⟩,
  ⟨4004738,4257358⟩,
  ⟨4004658,4257283⟩
]

theorem screenB564600Block05920_05952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05920 screenB564600Boundary05952 screenB564600Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5920 screenB564600Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05952_05984 : List CellEndpoint := [
  ⟨4004579,4257208⟩,
  ⟨4004499,4257133⟩,
  ⟨4004420,4257057⟩,
  ⟨4004340,4256982⟩,
  ⟨4004261,4256907⟩,
  ⟨4004182,4256832⟩,
  ⟨4004102,4256757⟩,
  ⟨4004023,4256682⟩,
  ⟨4003943,4256607⟩,
  ⟨4003864,4256532⟩,
  ⟨4003785,4256457⟩,
  ⟨4003705,4256382⟩,
  ⟨4003626,4256307⟩,
  ⟨4003547,4256232⟩,
  ⟨4003467,4256157⟩,
  ⟨4003388,4256082⟩,
  ⟨4003309,4256007⟩,
  ⟨4003230,4255932⟩,
  ⟨4003150,4255857⟩,
  ⟨4003071,4255782⟩,
  ⟨4002992,4255707⟩,
  ⟨4002913,4255632⟩,
  ⟨4002833,4255557⟩,
  ⟨4002754,4255482⟩,
  ⟨4002675,4255407⟩,
  ⟨4002596,4255333⟩,
  ⟨4002517,4255258⟩,
  ⟨4002437,4255183⟩,
  ⟨4002358,4255108⟩,
  ⟨4002279,4255033⟩,
  ⟨4002200,4254958⟩,
  ⟨4002121,4254884⟩
]

theorem screenB564600Block05952_05984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05952 screenB564600Boundary05984 screenB564600Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5952 screenB564600Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05984_06016 : List CellEndpoint := [
  ⟨4002042,4254809⟩,
  ⟨4001963,4254734⟩,
  ⟨4001884,4254659⟩,
  ⟨4001805,4254584⟩,
  ⟨4001726,4254510⟩,
  ⟨4001647,4254435⟩,
  ⟨4001568,4254360⟩,
  ⟨4001488,4254286⟩,
  ⟨4001409,4254211⟩,
  ⟨4001331,4254136⟩,
  ⟨4001252,4254061⟩,
  ⟨4001173,4253987⟩,
  ⟨4001094,4253912⟩,
  ⟨4001015,4253837⟩,
  ⟨4000936,4253763⟩,
  ⟨4000857,4253688⟩,
  ⟨4000778,4253614⟩,
  ⟨4000699,4253539⟩,
  ⟨4000620,4253464⟩,
  ⟨4000541,4253390⟩,
  ⟨4000462,4253315⟩,
  ⟨4000384,4253241⟩,
  ⟨4000305,4253166⟩,
  ⟨4000226,4253092⟩,
  ⟨4000147,4253017⟩,
  ⟨4000068,4252943⟩,
  ⟨3999989,4252868⟩,
  ⟨3999911,4252794⟩,
  ⟨3999832,4252719⟩,
  ⟨3999753,4252645⟩,
  ⟨3999674,4252570⟩,
  ⟨3999596,4252496⟩
]

theorem screenB564600Block05984_06016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05984 screenB564600Boundary06016 screenB564600Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 5984 screenB564600Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06016_06048 : List CellEndpoint := [
  ⟨3999517,4252421⟩,
  ⟨3999438,4252347⟩,
  ⟨3999360,4252273⟩,
  ⟨3999281,4252198⟩,
  ⟨3999202,4252124⟩,
  ⟨3999123,4252049⟩,
  ⟨3999045,4251975⟩,
  ⟨3998966,4251901⟩,
  ⟨3998888,4251826⟩,
  ⟨3998809,4251752⟩,
  ⟨3998730,4251678⟩,
  ⟨3998652,4251603⟩,
  ⟨3998573,4251529⟩,
  ⟨3998495,4251455⟩,
  ⟨3998416,4251380⟩,
  ⟨3998337,4251306⟩,
  ⟨3998259,4251232⟩,
  ⟨3998180,4251158⟩,
  ⟨3998102,4251084⟩,
  ⟨3998023,4251009⟩,
  ⟨3997945,4250935⟩,
  ⟨3997866,4250861⟩,
  ⟨3997788,4250787⟩,
  ⟨3997709,4250713⟩,
  ⟨3997631,4250638⟩,
  ⟨3997553,4250564⟩,
  ⟨3997474,4250490⟩,
  ⟨3997396,4250416⟩,
  ⟨3997317,4250342⟩,
  ⟨3997239,4250268⟩,
  ⟨3997161,4250194⟩,
  ⟨3997082,4250120⟩
]

theorem screenB564600Block06016_06048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06016 screenB564600Boundary06048 screenB564600Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6016 screenB564600Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06048_06080 : List CellEndpoint := [
  ⟨3997004,4250045⟩,
  ⟨3996925,4249971⟩,
  ⟨3996847,4249897⟩,
  ⟨3996769,4249823⟩,
  ⟨3996691,4249749⟩,
  ⟨3996612,4249675⟩,
  ⟨3996534,4249601⟩,
  ⟨3996456,4249527⟩,
  ⟨3996377,4249453⟩,
  ⟨3996299,4249379⟩,
  ⟨3996221,4249305⟩,
  ⟨3996143,4249231⟩,
  ⟨3996064,4249157⟩,
  ⟨3995986,4249083⟩,
  ⟨3995908,4249010⟩,
  ⟨3995830,4248936⟩,
  ⟨3995752,4248862⟩,
  ⟨3995674,4248788⟩,
  ⟨3995595,4248714⟩,
  ⟨3995517,4248640⟩,
  ⟨3995439,4248566⟩,
  ⟨3995361,4248492⟩,
  ⟨3995283,4248419⟩,
  ⟨3995205,4248345⟩,
  ⟨3995127,4248271⟩,
  ⟨3995049,4248197⟩,
  ⟨3994971,4248123⟩,
  ⟨3994893,4248050⟩,
  ⟨3994815,4247976⟩,
  ⟨3994737,4247902⟩,
  ⟨3994659,4247828⟩,
  ⟨3994581,4247755⟩
]

theorem screenB564600Block06048_06080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06048 screenB564600Boundary06080 screenB564600Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6048 screenB564600Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06080_06112 : List CellEndpoint := [
  ⟨3994503,4247681⟩,
  ⟨3994425,4247607⟩,
  ⟨3994347,4247533⟩,
  ⟨3994269,4247460⟩,
  ⟨3994191,4247386⟩,
  ⟨3994113,4247312⟩,
  ⟨3994035,4247239⟩,
  ⟨3993957,4247165⟩,
  ⟨3993879,4247091⟩,
  ⟨3993801,4247018⟩,
  ⟨3993723,4246944⟩,
  ⟨3993645,4246871⟩,
  ⟨3993568,4246797⟩,
  ⟨3993490,4246723⟩,
  ⟨3993412,4246650⟩,
  ⟨3993334,4246576⟩,
  ⟨3993256,4246503⟩,
  ⟨3993179,4246429⟩,
  ⟨3993101,4246356⟩,
  ⟨3993023,4246282⟩,
  ⟨3992945,4246209⟩,
  ⟨3992867,4246135⟩,
  ⟨3992790,4246062⟩,
  ⟨3992712,4245988⟩,
  ⟨3992634,4245915⟩,
  ⟨3992557,4245841⟩,
  ⟨3992479,4245768⟩,
  ⟨3992401,4245694⟩,
  ⟨3992324,4245621⟩,
  ⟨3992246,4245548⟩,
  ⟨3992168,4245474⟩,
  ⟨3992091,4245401⟩
]

theorem screenB564600Block06080_06112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06080 screenB564600Boundary06112 screenB564600Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6080 screenB564600Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06112_06144 : List CellEndpoint := [
  ⟨3992013,4245327⟩,
  ⟨3991935,4245254⟩,
  ⟨3991858,4245181⟩,
  ⟨3991780,4245107⟩,
  ⟨3991703,4245034⟩,
  ⟨3991625,4244961⟩,
  ⟨3991547,4244887⟩,
  ⟨3991470,4244814⟩,
  ⟨3991392,4244741⟩,
  ⟨3991315,4244668⟩,
  ⟨3991237,4244594⟩,
  ⟨3991160,4244521⟩,
  ⟨3991082,4244448⟩,
  ⟨3991005,4244375⟩,
  ⟨3990927,4244301⟩,
  ⟨3990850,4244228⟩,
  ⟨3990772,4244155⟩,
  ⟨3990695,4244082⟩,
  ⟨3990618,4244009⟩,
  ⟨3990540,4243935⟩,
  ⟨3990463,4243862⟩,
  ⟨3990385,4243789⟩,
  ⟨3990308,4243716⟩,
  ⟨3990231,4243643⟩,
  ⟨3990153,4243570⟩,
  ⟨3990076,4243497⟩,
  ⟨3989999,4243424⟩,
  ⟨3989921,4243350⟩,
  ⟨3989844,4243277⟩,
  ⟨3989767,4243204⟩,
  ⟨3989689,4243131⟩,
  ⟨3989612,4243058⟩
]

theorem screenB564600Block06112_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06112 screenB564600Boundary06144 screenB564600Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6112 screenB564600Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows05120_05184 : List CellEndpoint := screenB564600Rows05120_05152++screenB564600Rows05152_05184
theorem screenB564600Block05120_05184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary05184 screenB564600Rows05120_05184 :=
  screenB564600Block05120_05152.append screenB564600Block05152_05184

def screenB564600Rows05184_05248 : List CellEndpoint := screenB564600Rows05184_05216++screenB564600Rows05216_05248
theorem screenB564600Block05184_05248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05184 screenB564600Boundary05248 screenB564600Rows05184_05248 :=
  screenB564600Block05184_05216.append screenB564600Block05216_05248

def screenB564600Rows05120_05248 : List CellEndpoint := screenB564600Rows05120_05184++screenB564600Rows05184_05248
theorem screenB564600Block05120_05248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary05248 screenB564600Rows05120_05248 :=
  screenB564600Block05120_05184.append screenB564600Block05184_05248

def screenB564600Rows05248_05312 : List CellEndpoint := screenB564600Rows05248_05280++screenB564600Rows05280_05312
theorem screenB564600Block05248_05312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05248 screenB564600Boundary05312 screenB564600Rows05248_05312 :=
  screenB564600Block05248_05280.append screenB564600Block05280_05312

def screenB564600Rows05312_05376 : List CellEndpoint := screenB564600Rows05312_05344++screenB564600Rows05344_05376
theorem screenB564600Block05312_05376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05312 screenB564600Boundary05376 screenB564600Rows05312_05376 :=
  screenB564600Block05312_05344.append screenB564600Block05344_05376

def screenB564600Rows05248_05376 : List CellEndpoint := screenB564600Rows05248_05312++screenB564600Rows05312_05376
theorem screenB564600Block05248_05376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05248 screenB564600Boundary05376 screenB564600Rows05248_05376 :=
  screenB564600Block05248_05312.append screenB564600Block05312_05376

def screenB564600Rows05120_05376 : List CellEndpoint := screenB564600Rows05120_05248++screenB564600Rows05248_05376
theorem screenB564600Block05120_05376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary05376 screenB564600Rows05120_05376 :=
  screenB564600Block05120_05248.append screenB564600Block05248_05376

def screenB564600Rows05376_05440 : List CellEndpoint := screenB564600Rows05376_05408++screenB564600Rows05408_05440
theorem screenB564600Block05376_05440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05376 screenB564600Boundary05440 screenB564600Rows05376_05440 :=
  screenB564600Block05376_05408.append screenB564600Block05408_05440

def screenB564600Rows05440_05504 : List CellEndpoint := screenB564600Rows05440_05472++screenB564600Rows05472_05504
theorem screenB564600Block05440_05504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05440 screenB564600Boundary05504 screenB564600Rows05440_05504 :=
  screenB564600Block05440_05472.append screenB564600Block05472_05504

def screenB564600Rows05376_05504 : List CellEndpoint := screenB564600Rows05376_05440++screenB564600Rows05440_05504
theorem screenB564600Block05376_05504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05376 screenB564600Boundary05504 screenB564600Rows05376_05504 :=
  screenB564600Block05376_05440.append screenB564600Block05440_05504

def screenB564600Rows05504_05568 : List CellEndpoint := screenB564600Rows05504_05536++screenB564600Rows05536_05568
theorem screenB564600Block05504_05568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05504 screenB564600Boundary05568 screenB564600Rows05504_05568 :=
  screenB564600Block05504_05536.append screenB564600Block05536_05568

def screenB564600Rows05568_05632 : List CellEndpoint := screenB564600Rows05568_05600++screenB564600Rows05600_05632
theorem screenB564600Block05568_05632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05568 screenB564600Boundary05632 screenB564600Rows05568_05632 :=
  screenB564600Block05568_05600.append screenB564600Block05600_05632

def screenB564600Rows05504_05632 : List CellEndpoint := screenB564600Rows05504_05568++screenB564600Rows05568_05632
theorem screenB564600Block05504_05632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05504 screenB564600Boundary05632 screenB564600Rows05504_05632 :=
  screenB564600Block05504_05568.append screenB564600Block05568_05632

def screenB564600Rows05376_05632 : List CellEndpoint := screenB564600Rows05376_05504++screenB564600Rows05504_05632
theorem screenB564600Block05376_05632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05376 screenB564600Boundary05632 screenB564600Rows05376_05632 :=
  screenB564600Block05376_05504.append screenB564600Block05504_05632

def screenB564600Rows05120_05632 : List CellEndpoint := screenB564600Rows05120_05376++screenB564600Rows05376_05632
theorem screenB564600Block05120_05632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary05632 screenB564600Rows05120_05632 :=
  screenB564600Block05120_05376.append screenB564600Block05376_05632

def screenB564600Rows05632_05696 : List CellEndpoint := screenB564600Rows05632_05664++screenB564600Rows05664_05696
theorem screenB564600Block05632_05696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05632 screenB564600Boundary05696 screenB564600Rows05632_05696 :=
  screenB564600Block05632_05664.append screenB564600Block05664_05696

def screenB564600Rows05696_05760 : List CellEndpoint := screenB564600Rows05696_05728++screenB564600Rows05728_05760
theorem screenB564600Block05696_05760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05696 screenB564600Boundary05760 screenB564600Rows05696_05760 :=
  screenB564600Block05696_05728.append screenB564600Block05728_05760

def screenB564600Rows05632_05760 : List CellEndpoint := screenB564600Rows05632_05696++screenB564600Rows05696_05760
theorem screenB564600Block05632_05760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05632 screenB564600Boundary05760 screenB564600Rows05632_05760 :=
  screenB564600Block05632_05696.append screenB564600Block05696_05760

def screenB564600Rows05760_05824 : List CellEndpoint := screenB564600Rows05760_05792++screenB564600Rows05792_05824
theorem screenB564600Block05760_05824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05760 screenB564600Boundary05824 screenB564600Rows05760_05824 :=
  screenB564600Block05760_05792.append screenB564600Block05792_05824

def screenB564600Rows05824_05888 : List CellEndpoint := screenB564600Rows05824_05856++screenB564600Rows05856_05888
theorem screenB564600Block05824_05888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05824 screenB564600Boundary05888 screenB564600Rows05824_05888 :=
  screenB564600Block05824_05856.append screenB564600Block05856_05888

def screenB564600Rows05760_05888 : List CellEndpoint := screenB564600Rows05760_05824++screenB564600Rows05824_05888
theorem screenB564600Block05760_05888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05760 screenB564600Boundary05888 screenB564600Rows05760_05888 :=
  screenB564600Block05760_05824.append screenB564600Block05824_05888

def screenB564600Rows05632_05888 : List CellEndpoint := screenB564600Rows05632_05760++screenB564600Rows05760_05888
theorem screenB564600Block05632_05888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05632 screenB564600Boundary05888 screenB564600Rows05632_05888 :=
  screenB564600Block05632_05760.append screenB564600Block05760_05888

def screenB564600Rows05888_05952 : List CellEndpoint := screenB564600Rows05888_05920++screenB564600Rows05920_05952
theorem screenB564600Block05888_05952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05888 screenB564600Boundary05952 screenB564600Rows05888_05952 :=
  screenB564600Block05888_05920.append screenB564600Block05920_05952

def screenB564600Rows05952_06016 : List CellEndpoint := screenB564600Rows05952_05984++screenB564600Rows05984_06016
theorem screenB564600Block05952_06016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05952 screenB564600Boundary06016 screenB564600Rows05952_06016 :=
  screenB564600Block05952_05984.append screenB564600Block05984_06016

def screenB564600Rows05888_06016 : List CellEndpoint := screenB564600Rows05888_05952++screenB564600Rows05952_06016
theorem screenB564600Block05888_06016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05888 screenB564600Boundary06016 screenB564600Rows05888_06016 :=
  screenB564600Block05888_05952.append screenB564600Block05952_06016

def screenB564600Rows06016_06080 : List CellEndpoint := screenB564600Rows06016_06048++screenB564600Rows06048_06080
theorem screenB564600Block06016_06080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06016 screenB564600Boundary06080 screenB564600Rows06016_06080 :=
  screenB564600Block06016_06048.append screenB564600Block06048_06080

def screenB564600Rows06080_06144 : List CellEndpoint := screenB564600Rows06080_06112++screenB564600Rows06112_06144
theorem screenB564600Block06080_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06080 screenB564600Boundary06144 screenB564600Rows06080_06144 :=
  screenB564600Block06080_06112.append screenB564600Block06112_06144

def screenB564600Rows06016_06144 : List CellEndpoint := screenB564600Rows06016_06080++screenB564600Rows06080_06144
theorem screenB564600Block06016_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06016 screenB564600Boundary06144 screenB564600Rows06016_06144 :=
  screenB564600Block06016_06080.append screenB564600Block06080_06144

def screenB564600Rows05888_06144 : List CellEndpoint := screenB564600Rows05888_06016++screenB564600Rows06016_06144
theorem screenB564600Block05888_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05888 screenB564600Boundary06144 screenB564600Rows05888_06144 :=
  screenB564600Block05888_06016.append screenB564600Block06016_06144

def screenB564600Rows05632_06144 : List CellEndpoint := screenB564600Rows05632_05888++screenB564600Rows05888_06144
theorem screenB564600Block05632_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05632 screenB564600Boundary06144 screenB564600Rows05632_06144 :=
  screenB564600Block05632_05888.append screenB564600Block05888_06144

def screenB564600Rows05120_06144 : List CellEndpoint := screenB564600Rows05120_05632++screenB564600Rows05632_06144
theorem screenB564600Block05120_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary05120 screenB564600Boundary06144 screenB564600Rows05120_06144 :=
  screenB564600Block05120_05632.append screenB564600Block05632_06144

end V8.RealModel.ScreenGrid
