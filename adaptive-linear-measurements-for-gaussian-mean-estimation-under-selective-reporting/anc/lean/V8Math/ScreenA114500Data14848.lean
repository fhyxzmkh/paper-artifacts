import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows14848_14880 : List CellEndpoint := [
  ⟨3062903,3389518⟩,
  ⟨3062860,3389481⟩,
  ⟨3062818,3389444⟩,
  ⟨3062775,3389407⟩,
  ⟨3062732,3389370⟩,
  ⟨3062689,3389333⟩,
  ⟨3062646,3389296⟩,
  ⟨3062604,3389259⟩,
  ⟨3062561,3389222⟩,
  ⟨3062518,3389185⟩,
  ⟨3062475,3389148⟩,
  ⟨3062433,3389111⟩,
  ⟨3062390,3389075⟩,
  ⟨3062347,3389038⟩,
  ⟨3062304,3389001⟩,
  ⟨3062262,3388964⟩,
  ⟨3062219,3388927⟩,
  ⟨3062176,3388890⟩,
  ⟨3062133,3388853⟩,
  ⟨3062091,3388816⟩,
  ⟨3062048,3388779⟩,
  ⟨3062005,3388742⟩,
  ⟨3061963,3388706⟩,
  ⟨3061920,3388669⟩,
  ⟨3061877,3388632⟩,
  ⟨3061834,3388595⟩,
  ⟨3061792,3388558⟩,
  ⟨3061749,3388521⟩,
  ⟨3061706,3388484⟩,
  ⟨3061663,3388447⟩,
  ⟨3061621,3388411⟩,
  ⟨3061578,3388374⟩
]

theorem screenA114500Block14848_14880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14848 screenA114500Boundary14880 screenA114500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14848 screenA114500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14880_14912 : List CellEndpoint := [
  ⟨3061535,3388337⟩,
  ⟨3061493,3388300⟩,
  ⟨3061450,3388263⟩,
  ⟨3061407,3388226⟩,
  ⟨3061365,3388189⟩,
  ⟨3061322,3388153⟩,
  ⟨3061279,3388116⟩,
  ⟨3061236,3388079⟩,
  ⟨3061194,3388042⟩,
  ⟨3061151,3388005⟩,
  ⟨3061108,3387968⟩,
  ⟨3061066,3387931⟩,
  ⟨3061023,3387895⟩,
  ⟨3060980,3387858⟩,
  ⟨3060938,3387821⟩,
  ⟨3060895,3387784⟩,
  ⟨3060852,3387747⟩,
  ⟨3060810,3387710⟩,
  ⟨3060767,3387674⟩,
  ⟨3060724,3387637⟩,
  ⟨3060682,3387600⟩,
  ⟨3060639,3387563⟩,
  ⟨3060596,3387526⟩,
  ⟨3060554,3387490⟩,
  ⟨3060511,3387453⟩,
  ⟨3060468,3387416⟩,
  ⟨3060426,3387379⟩,
  ⟨3060383,3387342⟩,
  ⟨3060340,3387306⟩,
  ⟨3060298,3387269⟩,
  ⟨3060255,3387232⟩,
  ⟨3060212,3387195⟩
]

theorem screenA114500Block14880_14912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14880 screenA114500Boundary14912 screenA114500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14880 screenA114500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14912_14944 : List CellEndpoint := [
  ⟨3060170,3387158⟩,
  ⟨3060127,3387122⟩,
  ⟨3060084,3387085⟩,
  ⟨3060042,3387048⟩,
  ⟨3059999,3387011⟩,
  ⟨3059956,3386974⟩,
  ⟨3059914,3386938⟩,
  ⟨3059871,3386901⟩,
  ⟨3059829,3386864⟩,
  ⟨3059786,3386827⟩,
  ⟨3059743,3386790⟩,
  ⟨3059701,3386754⟩,
  ⟨3059658,3386717⟩,
  ⟨3059616,3386680⟩,
  ⟨3059573,3386643⟩,
  ⟨3059530,3386607⟩,
  ⟨3059488,3386570⟩,
  ⟨3059445,3386533⟩,
  ⟨3059402,3386496⟩,
  ⟨3059360,3386460⟩,
  ⟨3059317,3386423⟩,
  ⟨3059275,3386386⟩,
  ⟨3059232,3386349⟩,
  ⟨3059189,3386313⟩,
  ⟨3059147,3386276⟩,
  ⟨3059104,3386239⟩,
  ⟨3059062,3386202⟩,
  ⟨3059019,3386166⟩,
  ⟨3058977,3386129⟩,
  ⟨3058934,3386092⟩,
  ⟨3058891,3386055⟩,
  ⟨3058849,3386019⟩
]

theorem screenA114500Block14912_14944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14912 screenA114500Boundary14944 screenA114500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14912 screenA114500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14944_14976 : List CellEndpoint := [
  ⟨3058806,3385982⟩,
  ⟨3058764,3385945⟩,
  ⟨3058721,3385909⟩,
  ⟨3058678,3385872⟩,
  ⟨3058636,3385835⟩,
  ⟨3058593,3385798⟩,
  ⟨3058551,3385762⟩,
  ⟨3058508,3385725⟩,
  ⟨3058466,3385688⟩,
  ⟨3058423,3385652⟩,
  ⟨3058380,3385615⟩,
  ⟨3058338,3385578⟩,
  ⟨3058295,3385541⟩,
  ⟨3058253,3385505⟩,
  ⟨3058210,3385468⟩,
  ⟨3058168,3385431⟩,
  ⟨3058125,3385395⟩,
  ⟨3058083,3385358⟩,
  ⟨3058040,3385321⟩,
  ⟨3057997,3385285⟩,
  ⟨3057955,3385248⟩,
  ⟨3057912,3385211⟩,
  ⟨3057870,3385175⟩,
  ⟨3057827,3385138⟩,
  ⟨3057785,3385101⟩,
  ⟨3057742,3385064⟩,
  ⟨3057700,3385028⟩,
  ⟨3057657,3384991⟩,
  ⟨3057615,3384954⟩,
  ⟨3057572,3384918⟩,
  ⟨3057530,3384881⟩,
  ⟨3057487,3384844⟩
]

theorem screenA114500Block14944_14976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14944 screenA114500Boundary14976 screenA114500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14944 screenA114500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14976_15008 : List CellEndpoint := [
  ⟨3057445,3384808⟩,
  ⟨3057402,3384771⟩,
  ⟨3057360,3384734⟩,
  ⟨3057317,3384698⟩,
  ⟨3057275,3384661⟩,
  ⟨3057232,3384625⟩,
  ⟨3057190,3384588⟩,
  ⟨3057147,3384551⟩,
  ⟨3057105,3384515⟩,
  ⟨3057062,3384478⟩,
  ⟨3057020,3384441⟩,
  ⟨3056977,3384405⟩,
  ⟨3056935,3384368⟩,
  ⟨3056892,3384331⟩,
  ⟨3056850,3384295⟩,
  ⟨3056807,3384258⟩,
  ⟨3056765,3384222⟩,
  ⟨3056722,3384185⟩,
  ⟨3056680,3384148⟩,
  ⟨3056637,3384112⟩,
  ⟨3056595,3384075⟩,
  ⟨3056552,3384038⟩,
  ⟨3056510,3384002⟩,
  ⟨3056467,3383965⟩,
  ⟨3056425,3383929⟩,
  ⟨3056382,3383892⟩,
  ⟨3056340,3383855⟩,
  ⟨3056297,3383819⟩,
  ⟨3056255,3383782⟩,
  ⟨3056212,3383746⟩,
  ⟨3056170,3383709⟩,
  ⟨3056128,3383672⟩
]

theorem screenA114500Block14976_15008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14976 screenA114500Boundary15008 screenA114500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14976 screenA114500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15008_15040 : List CellEndpoint := [
  ⟨3056085,3383636⟩,
  ⟨3056043,3383599⟩,
  ⟨3056000,3383563⟩,
  ⟨3055958,3383526⟩,
  ⟨3055915,3383489⟩,
  ⟨3055873,3383453⟩,
  ⟨3055830,3383416⟩,
  ⟨3055788,3383380⟩,
  ⟨3055746,3383343⟩,
  ⟨3055703,3383307⟩,
  ⟨3055661,3383270⟩,
  ⟨3055618,3383233⟩,
  ⟨3055576,3383197⟩,
  ⟨3055533,3383160⟩,
  ⟨3055491,3383124⟩,
  ⟨3055448,3383087⟩,
  ⟨3055406,3383051⟩,
  ⟨3055364,3383014⟩,
  ⟨3055321,3382977⟩,
  ⟨3055279,3382941⟩,
  ⟨3055236,3382904⟩,
  ⟨3055194,3382868⟩,
  ⟨3055152,3382831⟩,
  ⟨3055109,3382795⟩,
  ⟨3055067,3382758⟩,
  ⟨3055024,3382722⟩,
  ⟨3054982,3382685⟩,
  ⟨3054940,3382649⟩,
  ⟨3054897,3382612⟩,
  ⟨3054855,3382575⟩,
  ⟨3054812,3382539⟩,
  ⟨3054770,3382502⟩
]

theorem screenA114500Block15008_15040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15008 screenA114500Boundary15040 screenA114500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15008 screenA114500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15040_15072 : List CellEndpoint := [
  ⟨3054728,3382466⟩,
  ⟨3054685,3382429⟩,
  ⟨3054643,3382393⟩,
  ⟨3054600,3382356⟩,
  ⟨3054558,3382320⟩,
  ⟨3054516,3382283⟩,
  ⟨3054473,3382247⟩,
  ⟨3054431,3382210⟩,
  ⟨3054389,3382174⟩,
  ⟨3054346,3382137⟩,
  ⟨3054304,3382101⟩,
  ⟨3054261,3382064⟩,
  ⟨3054219,3382028⟩,
  ⟨3054177,3381991⟩,
  ⟨3054134,3381955⟩,
  ⟨3054092,3381918⟩,
  ⟨3054050,3381882⟩,
  ⟨3054007,3381845⟩,
  ⟨3053965,3381809⟩,
  ⟨3053923,3381772⟩,
  ⟨3053880,3381736⟩,
  ⟨3053838,3381699⟩,
  ⟨3053796,3381663⟩,
  ⟨3053753,3381626⟩,
  ⟨3053711,3381590⟩,
  ⟨3053669,3381553⟩,
  ⟨3053626,3381517⟩,
  ⟨3053584,3381480⟩,
  ⟨3053542,3381444⟩,
  ⟨3053499,3381408⟩,
  ⟨3053457,3381371⟩,
  ⟨3053415,3381335⟩
]

theorem screenA114500Block15040_15072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15040 screenA114500Boundary15072 screenA114500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15040 screenA114500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15072_15104 : List CellEndpoint := [
  ⟨3053372,3381298⟩,
  ⟨3053330,3381262⟩,
  ⟨3053288,3381225⟩,
  ⟨3053245,3381189⟩,
  ⟨3053203,3381152⟩,
  ⟨3053161,3381116⟩,
  ⟨3053118,3381079⟩,
  ⟨3053076,3381043⟩,
  ⟨3053034,3381007⟩,
  ⟨3052991,3380970⟩,
  ⟨3052949,3380934⟩,
  ⟨3052907,3380897⟩,
  ⟨3052865,3380861⟩,
  ⟨3052822,3380824⟩,
  ⟨3052780,3380788⟩,
  ⟨3052738,3380752⟩,
  ⟨3052695,3380715⟩,
  ⟨3052653,3380679⟩,
  ⟨3052611,3380642⟩,
  ⟨3052569,3380606⟩,
  ⟨3052526,3380569⟩,
  ⟨3052484,3380533⟩,
  ⟨3052442,3380497⟩,
  ⟨3052399,3380460⟩,
  ⟨3052357,3380424⟩,
  ⟨3052315,3380387⟩,
  ⟨3052273,3380351⟩,
  ⟨3052230,3380315⟩,
  ⟨3052188,3380278⟩,
  ⟨3052146,3380242⟩,
  ⟨3052104,3380205⟩,
  ⟨3052061,3380169⟩
]

theorem screenA114500Block15072_15104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15072 screenA114500Boundary15104 screenA114500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15072 screenA114500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15104_15136 : List CellEndpoint := [
  ⟨3052019,3380133⟩,
  ⟨3051977,3380096⟩,
  ⟨3051935,3380060⟩,
  ⟨3051892,3380023⟩,
  ⟨3051850,3379987⟩,
  ⟨3051808,3379951⟩,
  ⟨3051766,3379914⟩,
  ⟨3051723,3379878⟩,
  ⟨3051681,3379841⟩,
  ⟨3051639,3379805⟩,
  ⟨3051597,3379769⟩,
  ⟨3051554,3379732⟩,
  ⟨3051512,3379696⟩,
  ⟨3051470,3379660⟩,
  ⟨3051428,3379623⟩,
  ⟨3051385,3379587⟩,
  ⟨3051343,3379551⟩,
  ⟨3051301,3379514⟩,
  ⟨3051259,3379478⟩,
  ⟨3051216,3379441⟩,
  ⟨3051174,3379405⟩,
  ⟨3051132,3379369⟩,
  ⟨3051090,3379332⟩,
  ⟨3051048,3379296⟩,
  ⟨3051005,3379260⟩,
  ⟨3050963,3379223⟩,
  ⟨3050921,3379187⟩,
  ⟨3050879,3379151⟩,
  ⟨3050836,3379114⟩,
  ⟨3050794,3379078⟩,
  ⟨3050752,3379042⟩,
  ⟨3050710,3379005⟩
]

theorem screenA114500Block15104_15136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15104 screenA114500Boundary15136 screenA114500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15104 screenA114500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15136_15168 : List CellEndpoint := [
  ⟨3050668,3378969⟩,
  ⟨3050625,3378933⟩,
  ⟨3050583,3378896⟩,
  ⟨3050541,3378860⟩,
  ⟨3050499,3378824⟩,
  ⟨3050457,3378787⟩,
  ⟨3050414,3378751⟩,
  ⟨3050372,3378715⟩,
  ⟨3050330,3378678⟩,
  ⟨3050288,3378642⟩,
  ⟨3050246,3378606⟩,
  ⟨3050204,3378570⟩,
  ⟨3050161,3378533⟩,
  ⟨3050119,3378497⟩,
  ⟨3050077,3378461⟩,
  ⟨3050035,3378424⟩,
  ⟨3049993,3378388⟩,
  ⟨3049950,3378352⟩,
  ⟨3049908,3378315⟩,
  ⟨3049866,3378279⟩,
  ⟨3049824,3378243⟩,
  ⟨3049782,3378207⟩,
  ⟨3049740,3378170⟩,
  ⟨3049698,3378134⟩,
  ⟨3049655,3378098⟩,
  ⟨3049613,3378062⟩,
  ⟨3049571,3378025⟩,
  ⟨3049529,3377989⟩,
  ⟨3049487,3377953⟩,
  ⟨3049445,3377916⟩,
  ⟨3049402,3377880⟩,
  ⟨3049360,3377844⟩
]

theorem screenA114500Block15136_15168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15136 screenA114500Boundary15168 screenA114500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15136 screenA114500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15168_15200 : List CellEndpoint := [
  ⟨3049318,3377808⟩,
  ⟨3049276,3377771⟩,
  ⟨3049234,3377735⟩,
  ⟨3049192,3377699⟩,
  ⟨3049150,3377663⟩,
  ⟨3049108,3377626⟩,
  ⟨3049065,3377590⟩,
  ⟨3049023,3377554⟩,
  ⟨3048981,3377518⟩,
  ⟨3048939,3377481⟩,
  ⟨3048897,3377445⟩,
  ⟨3048855,3377409⟩,
  ⟨3048813,3377373⟩,
  ⟨3048771,3377336⟩,
  ⟨3048728,3377300⟩,
  ⟨3048686,3377264⟩,
  ⟨3048644,3377228⟩,
  ⟨3048602,3377191⟩,
  ⟨3048560,3377155⟩,
  ⟨3048518,3377119⟩,
  ⟨3048476,3377083⟩,
  ⟨3048434,3377047⟩,
  ⟨3048392,3377010⟩,
  ⟨3048350,3376974⟩,
  ⟨3048307,3376938⟩,
  ⟨3048265,3376902⟩,
  ⟨3048223,3376866⟩,
  ⟨3048181,3376829⟩,
  ⟨3048139,3376793⟩,
  ⟨3048097,3376757⟩,
  ⟨3048055,3376721⟩,
  ⟨3048013,3376685⟩
]

theorem screenA114500Block15168_15200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15168 screenA114500Boundary15200 screenA114500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15168 screenA114500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15200_15232 : List CellEndpoint := [
  ⟨3047971,3376648⟩,
  ⟨3047929,3376612⟩,
  ⟨3047887,3376576⟩,
  ⟨3047845,3376540⟩,
  ⟨3047803,3376504⟩,
  ⟨3047760,3376467⟩,
  ⟨3047718,3376431⟩,
  ⟨3047676,3376395⟩,
  ⟨3047634,3376359⟩,
  ⟨3047592,3376323⟩,
  ⟨3047550,3376286⟩,
  ⟨3047508,3376250⟩,
  ⟨3047466,3376214⟩,
  ⟨3047424,3376178⟩,
  ⟨3047382,3376142⟩,
  ⟨3047340,3376106⟩,
  ⟨3047298,3376069⟩,
  ⟨3047256,3376033⟩,
  ⟨3047214,3375997⟩,
  ⟨3047172,3375961⟩,
  ⟨3047130,3375925⟩,
  ⟨3047088,3375889⟩,
  ⟨3047046,3375853⟩,
  ⟨3047004,3375816⟩,
  ⟨3046962,3375780⟩,
  ⟨3046920,3375744⟩,
  ⟨3046878,3375708⟩,
  ⟨3046836,3375672⟩,
  ⟨3046794,3375636⟩,
  ⟨3046752,3375600⟩,
  ⟨3046710,3375563⟩,
  ⟨3046668,3375527⟩
]

theorem screenA114500Block15200_15232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15200 screenA114500Boundary15232 screenA114500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15200 screenA114500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15232_15264 : List CellEndpoint := [
  ⟨3046626,3375491⟩,
  ⟨3046584,3375455⟩,
  ⟨3046542,3375419⟩,
  ⟨3046500,3375383⟩,
  ⟨3046458,3375347⟩,
  ⟨3046416,3375310⟩,
  ⟨3046374,3375274⟩,
  ⟨3046332,3375238⟩,
  ⟨3046290,3375202⟩,
  ⟨3046248,3375166⟩,
  ⟨3046206,3375130⟩,
  ⟨3046164,3375094⟩,
  ⟨3046122,3375058⟩,
  ⟨3046080,3375022⟩,
  ⟨3046038,3374985⟩,
  ⟨3045996,3374949⟩,
  ⟨3045954,3374913⟩,
  ⟨3045912,3374877⟩,
  ⟨3045870,3374841⟩,
  ⟨3045828,3374805⟩,
  ⟨3045786,3374769⟩,
  ⟨3045744,3374733⟩,
  ⟨3045702,3374697⟩,
  ⟨3045660,3374661⟩,
  ⟨3045618,3374625⟩,
  ⟨3045576,3374589⟩,
  ⟨3045534,3374552⟩,
  ⟨3045492,3374516⟩,
  ⟨3045450,3374480⟩,
  ⟨3045408,3374444⟩,
  ⟨3045366,3374408⟩,
  ⟨3045324,3374372⟩
]

theorem screenA114500Block15232_15264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15232 screenA114500Boundary15264 screenA114500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15232 screenA114500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15264_15296 : List CellEndpoint := [
  ⟨3045282,3374336⟩,
  ⟨3045240,3374300⟩,
  ⟨3045198,3374264⟩,
  ⟨3045156,3374228⟩,
  ⟨3045115,3374192⟩,
  ⟨3045073,3374156⟩,
  ⟨3045031,3374120⟩,
  ⟨3044989,3374084⟩,
  ⟨3044947,3374048⟩,
  ⟨3044905,3374011⟩,
  ⟨3044863,3373975⟩,
  ⟨3044821,3373939⟩,
  ⟨3044779,3373903⟩,
  ⟨3044737,3373867⟩,
  ⟨3044695,3373831⟩,
  ⟨3044653,3373795⟩,
  ⟨3044611,3373759⟩,
  ⟨3044569,3373723⟩,
  ⟨3044528,3373687⟩,
  ⟨3044486,3373651⟩,
  ⟨3044444,3373615⟩,
  ⟨3044402,3373579⟩,
  ⟨3044360,3373543⟩,
  ⟨3044318,3373507⟩,
  ⟨3044276,3373471⟩,
  ⟨3044234,3373435⟩,
  ⟨3044192,3373399⟩,
  ⟨3044150,3373363⟩,
  ⟨3044108,3373327⟩,
  ⟨3044067,3373291⟩,
  ⟨3044025,3373255⟩,
  ⟨3043983,3373219⟩
]

theorem screenA114500Block15264_15296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15264 screenA114500Boundary15296 screenA114500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15264 screenA114500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15296_15328 : List CellEndpoint := [
  ⟨3043941,3373183⟩,
  ⟨3043899,3373147⟩,
  ⟨3043857,3373111⟩,
  ⟨3043815,3373075⟩,
  ⟨3043773,3373039⟩,
  ⟨3043731,3373003⟩,
  ⟨3043690,3372967⟩,
  ⟨3043648,3372931⟩,
  ⟨3043606,3372895⟩,
  ⟨3043564,3372859⟩,
  ⟨3043522,3372823⟩,
  ⟨3043480,3372787⟩,
  ⟨3043438,3372751⟩,
  ⟨3043396,3372715⟩,
  ⟨3043355,3372679⟩,
  ⟨3043313,3372643⟩,
  ⟨3043271,3372607⟩,
  ⟨3043229,3372571⟩,
  ⟨3043187,3372535⟩,
  ⟨3043145,3372499⟩,
  ⟨3043103,3372463⟩,
  ⟨3043062,3372427⟩,
  ⟨3043020,3372391⟩,
  ⟨3042978,3372355⟩,
  ⟨3042936,3372320⟩,
  ⟨3042894,3372284⟩,
  ⟨3042852,3372248⟩,
  ⟨3042811,3372212⟩,
  ⟨3042769,3372176⟩,
  ⟨3042727,3372140⟩,
  ⟨3042685,3372104⟩,
  ⟨3042643,3372068⟩
]

theorem screenA114500Block15296_15328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15296 screenA114500Boundary15328 screenA114500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15296 screenA114500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15328_15360 : List CellEndpoint := [
  ⟨3042601,3372032⟩,
  ⟨3042560,3371996⟩,
  ⟨3042518,3371960⟩,
  ⟨3042476,3371924⟩,
  ⟨3042434,3371888⟩,
  ⟨3042392,3371852⟩,
  ⟨3042350,3371816⟩,
  ⟨3042309,3371780⟩,
  ⟨3042267,3371745⟩,
  ⟨3042225,3371709⟩,
  ⟨3042183,3371673⟩,
  ⟨3042141,3371637⟩,
  ⟨3042100,3371601⟩,
  ⟨3042058,3371565⟩,
  ⟨3042016,3371529⟩,
  ⟨3041974,3371493⟩,
  ⟨3041932,3371457⟩,
  ⟨3041891,3371421⟩,
  ⟨3041849,3371385⟩,
  ⟨3041807,3371350⟩,
  ⟨3041765,3371314⟩,
  ⟨3041723,3371278⟩,
  ⟨3041682,3371242⟩,
  ⟨3041640,3371206⟩,
  ⟨3041598,3371170⟩,
  ⟨3041556,3371134⟩,
  ⟨3041515,3371098⟩,
  ⟨3041473,3371062⟩,
  ⟨3041431,3371027⟩,
  ⟨3041389,3370991⟩,
  ⟨3041348,3370955⟩,
  ⟨3041306,3370919⟩
]

theorem screenA114500Block15328_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15328 screenA114500Boundary15360 screenA114500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15328 screenA114500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14848_14912 : List CellEndpoint := screenA114500Rows14848_14880++screenA114500Rows14880_14912
theorem screenA114500Block14848_14912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14848 screenA114500Boundary14912 screenA114500Rows14848_14912 :=
  screenA114500Block14848_14880.append screenA114500Block14880_14912

def screenA114500Rows14912_14976 : List CellEndpoint := screenA114500Rows14912_14944++screenA114500Rows14944_14976
theorem screenA114500Block14912_14976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14912 screenA114500Boundary14976 screenA114500Rows14912_14976 :=
  screenA114500Block14912_14944.append screenA114500Block14944_14976

def screenA114500Rows14848_14976 : List CellEndpoint := screenA114500Rows14848_14912++screenA114500Rows14912_14976
theorem screenA114500Block14848_14976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14848 screenA114500Boundary14976 screenA114500Rows14848_14976 :=
  screenA114500Block14848_14912.append screenA114500Block14912_14976

def screenA114500Rows14976_15040 : List CellEndpoint := screenA114500Rows14976_15008++screenA114500Rows15008_15040
theorem screenA114500Block14976_15040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14976 screenA114500Boundary15040 screenA114500Rows14976_15040 :=
  screenA114500Block14976_15008.append screenA114500Block15008_15040

def screenA114500Rows15040_15104 : List CellEndpoint := screenA114500Rows15040_15072++screenA114500Rows15072_15104
theorem screenA114500Block15040_15104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15040 screenA114500Boundary15104 screenA114500Rows15040_15104 :=
  screenA114500Block15040_15072.append screenA114500Block15072_15104

def screenA114500Rows14976_15104 : List CellEndpoint := screenA114500Rows14976_15040++screenA114500Rows15040_15104
theorem screenA114500Block14976_15104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14976 screenA114500Boundary15104 screenA114500Rows14976_15104 :=
  screenA114500Block14976_15040.append screenA114500Block15040_15104

def screenA114500Rows14848_15104 : List CellEndpoint := screenA114500Rows14848_14976++screenA114500Rows14976_15104
theorem screenA114500Block14848_15104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14848 screenA114500Boundary15104 screenA114500Rows14848_15104 :=
  screenA114500Block14848_14976.append screenA114500Block14976_15104

def screenA114500Rows15104_15168 : List CellEndpoint := screenA114500Rows15104_15136++screenA114500Rows15136_15168
theorem screenA114500Block15104_15168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15104 screenA114500Boundary15168 screenA114500Rows15104_15168 :=
  screenA114500Block15104_15136.append screenA114500Block15136_15168

def screenA114500Rows15168_15232 : List CellEndpoint := screenA114500Rows15168_15200++screenA114500Rows15200_15232
theorem screenA114500Block15168_15232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15168 screenA114500Boundary15232 screenA114500Rows15168_15232 :=
  screenA114500Block15168_15200.append screenA114500Block15200_15232

def screenA114500Rows15104_15232 : List CellEndpoint := screenA114500Rows15104_15168++screenA114500Rows15168_15232
theorem screenA114500Block15104_15232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15104 screenA114500Boundary15232 screenA114500Rows15104_15232 :=
  screenA114500Block15104_15168.append screenA114500Block15168_15232

def screenA114500Rows15232_15296 : List CellEndpoint := screenA114500Rows15232_15264++screenA114500Rows15264_15296
theorem screenA114500Block15232_15296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15232 screenA114500Boundary15296 screenA114500Rows15232_15296 :=
  screenA114500Block15232_15264.append screenA114500Block15264_15296

def screenA114500Rows15296_15360 : List CellEndpoint := screenA114500Rows15296_15328++screenA114500Rows15328_15360
theorem screenA114500Block15296_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15296 screenA114500Boundary15360 screenA114500Rows15296_15360 :=
  screenA114500Block15296_15328.append screenA114500Block15328_15360

def screenA114500Rows15232_15360 : List CellEndpoint := screenA114500Rows15232_15296++screenA114500Rows15296_15360
theorem screenA114500Block15232_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15232 screenA114500Boundary15360 screenA114500Rows15232_15360 :=
  screenA114500Block15232_15296.append screenA114500Block15296_15360

def screenA114500Rows15104_15360 : List CellEndpoint := screenA114500Rows15104_15232++screenA114500Rows15232_15360
theorem screenA114500Block15104_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15104 screenA114500Boundary15360 screenA114500Rows15104_15360 :=
  screenA114500Block15104_15232.append screenA114500Block15232_15360

def screenA114500Rows14848_15360 : List CellEndpoint := screenA114500Rows14848_15104++screenA114500Rows15104_15360
theorem screenA114500Block14848_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14848 screenA114500Boundary15360 screenA114500Rows14848_15360 :=
  screenA114500Block14848_15104.append screenA114500Block15104_15360

end V8.RealModel.ScreenGrid
