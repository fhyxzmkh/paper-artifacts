import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows14848_14880 : List CellEndpoint := [
  ⟨3145955,3466814⟩,
  ⟨3145913,3466777⟩,
  ⟨3145872,3466741⟩,
  ⟨3145830,3466705⟩,
  ⟨3145788,3466669⟩,
  ⟨3145746,3466633⟩,
  ⟨3145704,3466596⟩,
  ⟨3145662,3466560⟩,
  ⟨3145620,3466524⟩,
  ⟨3145578,3466488⟩,
  ⟨3145537,3466452⟩,
  ⟨3145495,3466415⟩,
  ⟨3145453,3466379⟩,
  ⟨3145411,3466343⟩,
  ⟨3145369,3466307⟩,
  ⟨3145327,3466271⟩,
  ⟨3145285,3466235⟩,
  ⟨3145244,3466198⟩,
  ⟨3145202,3466162⟩,
  ⟨3145160,3466126⟩,
  ⟨3145118,3466090⟩,
  ⟨3145076,3466054⟩,
  ⟨3145034,3466018⟩,
  ⟨3144992,3465981⟩,
  ⟨3144951,3465945⟩,
  ⟨3144909,3465909⟩,
  ⟨3144867,3465873⟩,
  ⟨3144825,3465837⟩,
  ⟨3144783,3465801⟩,
  ⟨3144741,3465764⟩,
  ⟨3144700,3465728⟩,
  ⟨3144658,3465692⟩
]

theorem screenA148300Block14848_14880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14848 screenA148300Boundary14880 screenA148300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14848 screenA148300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14880_14912 : List CellEndpoint := [
  ⟨3144616,3465656⟩,
  ⟨3144574,3465620⟩,
  ⟨3144532,3465584⟩,
  ⟨3144490,3465548⟩,
  ⟨3144449,3465511⟩,
  ⟨3144407,3465475⟩,
  ⟨3144365,3465439⟩,
  ⟨3144323,3465403⟩,
  ⟨3144281,3465367⟩,
  ⟨3144239,3465331⟩,
  ⟨3144198,3465295⟩,
  ⟨3144156,3465259⟩,
  ⟨3144114,3465222⟩,
  ⟨3144072,3465186⟩,
  ⟨3144030,3465150⟩,
  ⟨3143989,3465114⟩,
  ⟨3143947,3465078⟩,
  ⟨3143905,3465042⟩,
  ⟨3143863,3465006⟩,
  ⟨3143821,3464970⟩,
  ⟨3143780,3464934⟩,
  ⟨3143738,3464898⟩,
  ⟨3143696,3464861⟩,
  ⟨3143654,3464825⟩,
  ⟨3143613,3464789⟩,
  ⟨3143571,3464753⟩,
  ⟨3143529,3464717⟩,
  ⟨3143487,3464681⟩,
  ⟨3143445,3464645⟩,
  ⟨3143404,3464609⟩,
  ⟨3143362,3464573⟩,
  ⟨3143320,3464537⟩
]

theorem screenA148300Block14880_14912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14880 screenA148300Boundary14912 screenA148300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14880 screenA148300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14912_14944 : List CellEndpoint := [
  ⟨3143278,3464501⟩,
  ⟨3143237,3464465⟩,
  ⟨3143195,3464428⟩,
  ⟨3143153,3464392⟩,
  ⟨3143111,3464356⟩,
  ⟨3143070,3464320⟩,
  ⟨3143028,3464284⟩,
  ⟨3142986,3464248⟩,
  ⟨3142944,3464212⟩,
  ⟨3142903,3464176⟩,
  ⟨3142861,3464140⟩,
  ⟨3142819,3464104⟩,
  ⟨3142777,3464068⟩,
  ⟨3142736,3464032⟩,
  ⟨3142694,3463996⟩,
  ⟨3142652,3463960⟩,
  ⟨3142610,3463924⟩,
  ⟨3142569,3463888⟩,
  ⟨3142527,3463852⟩,
  ⟨3142485,3463816⟩,
  ⟨3142443,3463780⟩,
  ⟨3142402,3463743⟩,
  ⟨3142360,3463707⟩,
  ⟨3142318,3463671⟩,
  ⟨3142277,3463635⟩,
  ⟨3142235,3463599⟩,
  ⟨3142193,3463563⟩,
  ⟨3142151,3463527⟩,
  ⟨3142110,3463491⟩,
  ⟨3142068,3463455⟩,
  ⟨3142026,3463419⟩,
  ⟨3141985,3463383⟩
]

theorem screenA148300Block14912_14944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14912 screenA148300Boundary14944 screenA148300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14912 screenA148300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14944_14976 : List CellEndpoint := [
  ⟨3141943,3463347⟩,
  ⟨3141901,3463311⟩,
  ⟨3141860,3463275⟩,
  ⟨3141818,3463239⟩,
  ⟨3141776,3463203⟩,
  ⟨3141735,3463167⟩,
  ⟨3141693,3463131⟩,
  ⟨3141651,3463095⟩,
  ⟨3141609,3463059⟩,
  ⟨3141568,3463023⟩,
  ⟨3141526,3462987⟩,
  ⟨3141484,3462951⟩,
  ⟨3141443,3462915⟩,
  ⟨3141401,3462879⟩,
  ⟨3141359,3462843⟩,
  ⟨3141318,3462807⟩,
  ⟨3141276,3462771⟩,
  ⟨3141234,3462735⟩,
  ⟨3141193,3462699⟩,
  ⟨3141151,3462664⟩,
  ⟨3141109,3462628⟩,
  ⟨3141068,3462592⟩,
  ⟨3141026,3462556⟩,
  ⟨3140984,3462520⟩,
  ⟨3140943,3462484⟩,
  ⟨3140901,3462448⟩,
  ⟨3140860,3462412⟩,
  ⟨3140818,3462376⟩,
  ⟨3140776,3462340⟩,
  ⟨3140735,3462304⟩,
  ⟨3140693,3462268⟩,
  ⟨3140651,3462232⟩
]

theorem screenA148300Block14944_14976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14944 screenA148300Boundary14976 screenA148300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14944 screenA148300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14976_15008 : List CellEndpoint := [
  ⟨3140610,3462196⟩,
  ⟨3140568,3462160⟩,
  ⟨3140526,3462124⟩,
  ⟨3140485,3462088⟩,
  ⟨3140443,3462052⟩,
  ⟨3140402,3462016⟩,
  ⟨3140360,3461981⟩,
  ⟨3140318,3461945⟩,
  ⟨3140277,3461909⟩,
  ⟨3140235,3461873⟩,
  ⟨3140193,3461837⟩,
  ⟨3140152,3461801⟩,
  ⟨3140110,3461765⟩,
  ⟨3140069,3461729⟩,
  ⟨3140027,3461693⟩,
  ⟨3139985,3461657⟩,
  ⟨3139944,3461621⟩,
  ⟨3139902,3461585⟩,
  ⟨3139861,3461550⟩,
  ⟨3139819,3461514⟩,
  ⟨3139777,3461478⟩,
  ⟨3139736,3461442⟩,
  ⟨3139694,3461406⟩,
  ⟨3139653,3461370⟩,
  ⟨3139611,3461334⟩,
  ⟨3139569,3461298⟩,
  ⟨3139528,3461262⟩,
  ⟨3139486,3461226⟩,
  ⟨3139445,3461191⟩,
  ⟨3139403,3461155⟩,
  ⟨3139362,3461119⟩,
  ⟨3139320,3461083⟩
]

theorem screenA148300Block14976_15008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14976 screenA148300Boundary15008 screenA148300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14976 screenA148300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15008_15040 : List CellEndpoint := [
  ⟨3139278,3461047⟩,
  ⟨3139237,3461011⟩,
  ⟨3139195,3460975⟩,
  ⟨3139154,3460939⟩,
  ⟨3139112,3460904⟩,
  ⟨3139071,3460868⟩,
  ⟨3139029,3460832⟩,
  ⟨3138987,3460796⟩,
  ⟨3138946,3460760⟩,
  ⟨3138904,3460724⟩,
  ⟨3138863,3460688⟩,
  ⟨3138821,3460653⟩,
  ⟨3138780,3460617⟩,
  ⟨3138738,3460581⟩,
  ⟨3138697,3460545⟩,
  ⟨3138655,3460509⟩,
  ⟨3138614,3460473⟩,
  ⟨3138572,3460438⟩,
  ⟨3138530,3460402⟩,
  ⟨3138489,3460366⟩,
  ⟨3138447,3460330⟩,
  ⟨3138406,3460294⟩,
  ⟨3138364,3460258⟩,
  ⟨3138323,3460223⟩,
  ⟨3138281,3460187⟩,
  ⟨3138240,3460151⟩,
  ⟨3138198,3460115⟩,
  ⟨3138157,3460079⟩,
  ⟨3138115,3460043⟩,
  ⟨3138074,3460008⟩,
  ⟨3138032,3459972⟩,
  ⟨3137991,3459936⟩
]

theorem screenA148300Block15008_15040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15008 screenA148300Boundary15040 screenA148300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15008 screenA148300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15040_15072 : List CellEndpoint := [
  ⟨3137949,3459900⟩,
  ⟨3137908,3459864⟩,
  ⟨3137866,3459829⟩,
  ⟨3137825,3459793⟩,
  ⟨3137783,3459757⟩,
  ⟨3137742,3459721⟩,
  ⟨3137700,3459685⟩,
  ⟨3137659,3459650⟩,
  ⟨3137617,3459614⟩,
  ⟨3137576,3459578⟩,
  ⟨3137534,3459542⟩,
  ⟨3137493,3459506⟩,
  ⟨3137451,3459471⟩,
  ⟨3137410,3459435⟩,
  ⟨3137368,3459399⟩,
  ⟨3137327,3459363⟩,
  ⟨3137285,3459327⟩,
  ⟨3137244,3459292⟩,
  ⟨3137202,3459256⟩,
  ⟨3137161,3459220⟩,
  ⟨3137119,3459184⟩,
  ⟨3137078,3459149⟩,
  ⟨3137037,3459113⟩,
  ⟨3136995,3459077⟩,
  ⟨3136954,3459041⟩,
  ⟨3136912,3459006⟩,
  ⟨3136871,3458970⟩,
  ⟨3136829,3458934⟩,
  ⟨3136788,3458898⟩,
  ⟨3136746,3458863⟩,
  ⟨3136705,3458827⟩,
  ⟨3136663,3458791⟩
]

theorem screenA148300Block15040_15072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15040 screenA148300Boundary15072 screenA148300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15040 screenA148300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15072_15104 : List CellEndpoint := [
  ⟨3136622,3458755⟩,
  ⟨3136581,3458720⟩,
  ⟨3136539,3458684⟩,
  ⟨3136498,3458648⟩,
  ⟨3136456,3458612⟩,
  ⟨3136415,3458577⟩,
  ⟨3136373,3458541⟩,
  ⟨3136332,3458505⟩,
  ⟨3136290,3458469⟩,
  ⟨3136249,3458434⟩,
  ⟨3136208,3458398⟩,
  ⟨3136166,3458362⟩,
  ⟨3136125,3458327⟩,
  ⟨3136083,3458291⟩,
  ⟨3136042,3458255⟩,
  ⟨3136001,3458219⟩,
  ⟨3135959,3458184⟩,
  ⟨3135918,3458148⟩,
  ⟨3135876,3458112⟩,
  ⟨3135835,3458077⟩,
  ⟨3135793,3458041⟩,
  ⟨3135752,3458005⟩,
  ⟨3135711,3457969⟩,
  ⟨3135669,3457934⟩,
  ⟨3135628,3457898⟩,
  ⟨3135586,3457862⟩,
  ⟨3135545,3457827⟩,
  ⟨3135504,3457791⟩,
  ⟨3135462,3457755⟩,
  ⟨3135421,3457720⟩,
  ⟨3135379,3457684⟩,
  ⟨3135338,3457648⟩
]

theorem screenA148300Block15072_15104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15072 screenA148300Boundary15104 screenA148300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15072 screenA148300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15104_15136 : List CellEndpoint := [
  ⟨3135297,3457613⟩,
  ⟨3135255,3457577⟩,
  ⟨3135214,3457541⟩,
  ⟨3135173,3457506⟩,
  ⟨3135131,3457470⟩,
  ⟨3135090,3457434⟩,
  ⟨3135048,3457399⟩,
  ⟨3135007,3457363⟩,
  ⟨3134966,3457327⟩,
  ⟨3134924,3457292⟩,
  ⟨3134883,3457256⟩,
  ⟨3134842,3457220⟩,
  ⟨3134800,3457185⟩,
  ⟨3134759,3457149⟩,
  ⟨3134718,3457113⟩,
  ⟨3134676,3457078⟩,
  ⟨3134635,3457042⟩,
  ⟨3134593,3457006⟩,
  ⟨3134552,3456971⟩,
  ⟨3134511,3456935⟩,
  ⟨3134469,3456899⟩,
  ⟨3134428,3456864⟩,
  ⟨3134387,3456828⟩,
  ⟨3134345,3456793⟩,
  ⟨3134304,3456757⟩,
  ⟨3134263,3456721⟩,
  ⟨3134221,3456686⟩,
  ⟨3134180,3456650⟩,
  ⟨3134139,3456614⟩,
  ⟨3134097,3456579⟩,
  ⟨3134056,3456543⟩,
  ⟨3134015,3456508⟩
]

theorem screenA148300Block15104_15136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15104 screenA148300Boundary15136 screenA148300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15104 screenA148300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15136_15168 : List CellEndpoint := [
  ⟨3133973,3456472⟩,
  ⟨3133932,3456436⟩,
  ⟨3133891,3456401⟩,
  ⟨3133850,3456365⟩,
  ⟨3133808,3456330⟩,
  ⟨3133767,3456294⟩,
  ⟨3133726,3456258⟩,
  ⟨3133684,3456223⟩,
  ⟨3133643,3456187⟩,
  ⟨3133602,3456152⟩,
  ⟨3133560,3456116⟩,
  ⟨3133519,3456080⟩,
  ⟨3133478,3456045⟩,
  ⟨3133436,3456009⟩,
  ⟨3133395,3455974⟩,
  ⟨3133354,3455938⟩,
  ⟨3133313,3455902⟩,
  ⟨3133271,3455867⟩,
  ⟨3133230,3455831⟩,
  ⟨3133189,3455796⟩,
  ⟨3133147,3455760⟩,
  ⟨3133106,3455725⟩,
  ⟨3133065,3455689⟩,
  ⟨3133024,3455653⟩,
  ⟨3132982,3455618⟩,
  ⟨3132941,3455582⟩,
  ⟨3132900,3455547⟩,
  ⟨3132859,3455511⟩,
  ⟨3132817,3455476⟩,
  ⟨3132776,3455440⟩,
  ⟨3132735,3455404⟩,
  ⟨3132694,3455369⟩
]

theorem screenA148300Block15136_15168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15136 screenA148300Boundary15168 screenA148300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15136 screenA148300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15168_15200 : List CellEndpoint := [
  ⟨3132652,3455333⟩,
  ⟨3132611,3455298⟩,
  ⟨3132570,3455262⟩,
  ⟨3132529,3455227⟩,
  ⟨3132487,3455191⟩,
  ⟨3132446,3455156⟩,
  ⟨3132405,3455120⟩,
  ⟨3132364,3455085⟩,
  ⟨3132322,3455049⟩,
  ⟨3132281,3455014⟩,
  ⟨3132240,3454978⟩,
  ⟨3132199,3454942⟩,
  ⟨3132157,3454907⟩,
  ⟨3132116,3454871⟩,
  ⟨3132075,3454836⟩,
  ⟨3132034,3454800⟩,
  ⟨3131993,3454765⟩,
  ⟨3131951,3454729⟩,
  ⟨3131910,3454694⟩,
  ⟨3131869,3454658⟩,
  ⟨3131828,3454623⟩,
  ⟨3131786,3454587⟩,
  ⟨3131745,3454552⟩,
  ⟨3131704,3454516⟩,
  ⟨3131663,3454481⟩,
  ⟨3131622,3454445⟩,
  ⟨3131580,3454410⟩,
  ⟨3131539,3454374⟩,
  ⟨3131498,3454339⟩,
  ⟨3131457,3454303⟩,
  ⟨3131416,3454268⟩,
  ⟨3131374,3454232⟩
]

theorem screenA148300Block15168_15200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15168 screenA148300Boundary15200 screenA148300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15168 screenA148300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15200_15232 : List CellEndpoint := [
  ⟨3131333,3454197⟩,
  ⟨3131292,3454161⟩,
  ⟨3131251,3454126⟩,
  ⟨3131210,3454090⟩,
  ⟨3131168,3454055⟩,
  ⟨3131127,3454020⟩,
  ⟨3131086,3453984⟩,
  ⟨3131045,3453949⟩,
  ⟨3131004,3453913⟩,
  ⟨3130963,3453878⟩,
  ⟨3130921,3453842⟩,
  ⟨3130880,3453807⟩,
  ⟨3130839,3453771⟩,
  ⟨3130798,3453736⟩,
  ⟨3130757,3453700⟩,
  ⟨3130716,3453665⟩,
  ⟨3130674,3453629⟩,
  ⟨3130633,3453594⟩,
  ⟨3130592,3453559⟩,
  ⟨3130551,3453523⟩,
  ⟨3130510,3453488⟩,
  ⟨3130469,3453452⟩,
  ⟨3130427,3453417⟩,
  ⟨3130386,3453381⟩,
  ⟨3130345,3453346⟩,
  ⟨3130304,3453310⟩,
  ⟨3130263,3453275⟩,
  ⟨3130222,3453240⟩,
  ⟨3130180,3453204⟩,
  ⟨3130139,3453169⟩,
  ⟨3130098,3453133⟩,
  ⟨3130057,3453098⟩
]

theorem screenA148300Block15200_15232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15200 screenA148300Boundary15232 screenA148300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15200 screenA148300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15232_15264 : List CellEndpoint := [
  ⟨3130016,3453062⟩,
  ⟨3129975,3453027⟩,
  ⟨3129934,3452992⟩,
  ⟨3129893,3452956⟩,
  ⟨3129851,3452921⟩,
  ⟨3129810,3452885⟩,
  ⟨3129769,3452850⟩,
  ⟨3129728,3452815⟩,
  ⟨3129687,3452779⟩,
  ⟨3129646,3452744⟩,
  ⟨3129605,3452708⟩,
  ⟨3129564,3452673⟩,
  ⟨3129522,3452638⟩,
  ⟨3129481,3452602⟩,
  ⟨3129440,3452567⟩,
  ⟨3129399,3452531⟩,
  ⟨3129358,3452496⟩,
  ⟨3129317,3452461⟩,
  ⟨3129276,3452425⟩,
  ⟨3129235,3452390⟩,
  ⟨3129194,3452354⟩,
  ⟨3129152,3452319⟩,
  ⟨3129111,3452284⟩,
  ⟨3129070,3452248⟩,
  ⟨3129029,3452213⟩,
  ⟨3128988,3452178⟩,
  ⟨3128947,3452142⟩,
  ⟨3128906,3452107⟩,
  ⟨3128865,3452072⟩,
  ⟨3128824,3452036⟩,
  ⟨3128783,3452001⟩,
  ⟨3128742,3451965⟩
]

theorem screenA148300Block15232_15264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15232 screenA148300Boundary15264 screenA148300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15232 screenA148300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15264_15296 : List CellEndpoint := [
  ⟨3128701,3451930⟩,
  ⟨3128659,3451895⟩,
  ⟨3128618,3451859⟩,
  ⟨3128577,3451824⟩,
  ⟨3128536,3451789⟩,
  ⟨3128495,3451753⟩,
  ⟨3128454,3451718⟩,
  ⟨3128413,3451683⟩,
  ⟨3128372,3451647⟩,
  ⟨3128331,3451612⟩,
  ⟨3128290,3451577⟩,
  ⟨3128249,3451541⟩,
  ⟨3128208,3451506⟩,
  ⟨3128167,3451471⟩,
  ⟨3128126,3451435⟩,
  ⟨3128085,3451400⟩,
  ⟨3128044,3451365⟩,
  ⟨3128003,3451329⟩,
  ⟨3127962,3451294⟩,
  ⟨3127921,3451259⟩,
  ⟨3127880,3451223⟩,
  ⟨3127839,3451188⟩,
  ⟨3127797,3451153⟩,
  ⟨3127756,3451117⟩,
  ⟨3127715,3451082⟩,
  ⟨3127674,3451047⟩,
  ⟨3127633,3451012⟩,
  ⟨3127592,3450976⟩,
  ⟨3127551,3450941⟩,
  ⟨3127510,3450906⟩,
  ⟨3127469,3450870⟩,
  ⟨3127428,3450835⟩
]

theorem screenA148300Block15264_15296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15264 screenA148300Boundary15296 screenA148300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15264 screenA148300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15296_15328 : List CellEndpoint := [
  ⟨3127387,3450800⟩,
  ⟨3127346,3450764⟩,
  ⟨3127305,3450729⟩,
  ⟨3127264,3450694⟩,
  ⟨3127223,3450659⟩,
  ⟨3127182,3450623⟩,
  ⟨3127141,3450588⟩,
  ⟨3127100,3450553⟩,
  ⟨3127059,3450518⟩,
  ⟨3127018,3450482⟩,
  ⟨3126977,3450447⟩,
  ⟨3126936,3450412⟩,
  ⟨3126895,3450376⟩,
  ⟨3126854,3450341⟩,
  ⟨3126813,3450306⟩,
  ⟨3126772,3450271⟩,
  ⟨3126731,3450235⟩,
  ⟨3126690,3450200⟩,
  ⟨3126649,3450165⟩,
  ⟨3126609,3450130⟩,
  ⟨3126568,3450094⟩,
  ⟨3126527,3450059⟩,
  ⟨3126486,3450024⟩,
  ⟨3126445,3449989⟩,
  ⟨3126404,3449953⟩,
  ⟨3126363,3449918⟩,
  ⟨3126322,3449883⟩,
  ⟨3126281,3449848⟩,
  ⟨3126240,3449812⟩,
  ⟨3126199,3449777⟩,
  ⟨3126158,3449742⟩,
  ⟨3126117,3449707⟩
]

theorem screenA148300Block15296_15328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15296 screenA148300Boundary15328 screenA148300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15296 screenA148300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15328_15360 : List CellEndpoint := [
  ⟨3126076,3449671⟩,
  ⟨3126035,3449636⟩,
  ⟨3125994,3449601⟩,
  ⟨3125953,3449566⟩,
  ⟨3125912,3449531⟩,
  ⟨3125871,3449495⟩,
  ⟨3125830,3449460⟩,
  ⟨3125789,3449425⟩,
  ⟨3125749,3449390⟩,
  ⟨3125708,3449355⟩,
  ⟨3125667,3449319⟩,
  ⟨3125626,3449284⟩,
  ⟨3125585,3449249⟩,
  ⟨3125544,3449214⟩,
  ⟨3125503,3449178⟩,
  ⟨3125462,3449143⟩,
  ⟨3125421,3449108⟩,
  ⟨3125380,3449073⟩,
  ⟨3125339,3449038⟩,
  ⟨3125298,3449003⟩,
  ⟨3125257,3448967⟩,
  ⟨3125217,3448932⟩,
  ⟨3125176,3448897⟩,
  ⟨3125135,3448862⟩,
  ⟨3125094,3448827⟩,
  ⟨3125053,3448791⟩,
  ⟨3125012,3448756⟩,
  ⟨3124971,3448721⟩,
  ⟨3124930,3448686⟩,
  ⟨3124889,3448651⟩,
  ⟨3124848,3448616⟩,
  ⟨3124808,3448580⟩
]

theorem screenA148300Block15328_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15328 screenA148300Boundary15360 screenA148300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15328 screenA148300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14848_14912 : List CellEndpoint := screenA148300Rows14848_14880++screenA148300Rows14880_14912
theorem screenA148300Block14848_14912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14848 screenA148300Boundary14912 screenA148300Rows14848_14912 :=
  screenA148300Block14848_14880.append screenA148300Block14880_14912

def screenA148300Rows14912_14976 : List CellEndpoint := screenA148300Rows14912_14944++screenA148300Rows14944_14976
theorem screenA148300Block14912_14976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14912 screenA148300Boundary14976 screenA148300Rows14912_14976 :=
  screenA148300Block14912_14944.append screenA148300Block14944_14976

def screenA148300Rows14848_14976 : List CellEndpoint := screenA148300Rows14848_14912++screenA148300Rows14912_14976
theorem screenA148300Block14848_14976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14848 screenA148300Boundary14976 screenA148300Rows14848_14976 :=
  screenA148300Block14848_14912.append screenA148300Block14912_14976

def screenA148300Rows14976_15040 : List CellEndpoint := screenA148300Rows14976_15008++screenA148300Rows15008_15040
theorem screenA148300Block14976_15040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14976 screenA148300Boundary15040 screenA148300Rows14976_15040 :=
  screenA148300Block14976_15008.append screenA148300Block15008_15040

def screenA148300Rows15040_15104 : List CellEndpoint := screenA148300Rows15040_15072++screenA148300Rows15072_15104
theorem screenA148300Block15040_15104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15040 screenA148300Boundary15104 screenA148300Rows15040_15104 :=
  screenA148300Block15040_15072.append screenA148300Block15072_15104

def screenA148300Rows14976_15104 : List CellEndpoint := screenA148300Rows14976_15040++screenA148300Rows15040_15104
theorem screenA148300Block14976_15104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14976 screenA148300Boundary15104 screenA148300Rows14976_15104 :=
  screenA148300Block14976_15040.append screenA148300Block15040_15104

def screenA148300Rows14848_15104 : List CellEndpoint := screenA148300Rows14848_14976++screenA148300Rows14976_15104
theorem screenA148300Block14848_15104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14848 screenA148300Boundary15104 screenA148300Rows14848_15104 :=
  screenA148300Block14848_14976.append screenA148300Block14976_15104

def screenA148300Rows15104_15168 : List CellEndpoint := screenA148300Rows15104_15136++screenA148300Rows15136_15168
theorem screenA148300Block15104_15168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15104 screenA148300Boundary15168 screenA148300Rows15104_15168 :=
  screenA148300Block15104_15136.append screenA148300Block15136_15168

def screenA148300Rows15168_15232 : List CellEndpoint := screenA148300Rows15168_15200++screenA148300Rows15200_15232
theorem screenA148300Block15168_15232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15168 screenA148300Boundary15232 screenA148300Rows15168_15232 :=
  screenA148300Block15168_15200.append screenA148300Block15200_15232

def screenA148300Rows15104_15232 : List CellEndpoint := screenA148300Rows15104_15168++screenA148300Rows15168_15232
theorem screenA148300Block15104_15232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15104 screenA148300Boundary15232 screenA148300Rows15104_15232 :=
  screenA148300Block15104_15168.append screenA148300Block15168_15232

def screenA148300Rows15232_15296 : List CellEndpoint := screenA148300Rows15232_15264++screenA148300Rows15264_15296
theorem screenA148300Block15232_15296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15232 screenA148300Boundary15296 screenA148300Rows15232_15296 :=
  screenA148300Block15232_15264.append screenA148300Block15264_15296

def screenA148300Rows15296_15360 : List CellEndpoint := screenA148300Rows15296_15328++screenA148300Rows15328_15360
theorem screenA148300Block15296_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15296 screenA148300Boundary15360 screenA148300Rows15296_15360 :=
  screenA148300Block15296_15328.append screenA148300Block15328_15360

def screenA148300Rows15232_15360 : List CellEndpoint := screenA148300Rows15232_15296++screenA148300Rows15296_15360
theorem screenA148300Block15232_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15232 screenA148300Boundary15360 screenA148300Rows15232_15360 :=
  screenA148300Block15232_15296.append screenA148300Block15296_15360

def screenA148300Rows15104_15360 : List CellEndpoint := screenA148300Rows15104_15232++screenA148300Rows15232_15360
theorem screenA148300Block15104_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15104 screenA148300Boundary15360 screenA148300Rows15104_15360 :=
  screenA148300Block15104_15232.append screenA148300Block15232_15360

def screenA148300Rows14848_15360 : List CellEndpoint := screenA148300Rows14848_15104++screenA148300Rows15104_15360
theorem screenA148300Block14848_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14848 screenA148300Boundary15360 screenA148300Rows14848_15360 :=
  screenA148300Block14848_15104.append screenA148300Block15104_15360

end V8.RealModel.ScreenGrid
