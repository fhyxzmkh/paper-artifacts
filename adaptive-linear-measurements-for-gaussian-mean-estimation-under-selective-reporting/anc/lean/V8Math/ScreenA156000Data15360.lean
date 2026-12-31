import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows15360_15392 : List CellEndpoint := [
  ⟨3140954,3462492⟩,
  ⟨3140913,3462457⟩,
  ⟨3140873,3462422⟩,
  ⟨3140832,3462387⟩,
  ⟨3140791,3462352⟩,
  ⟨3140751,3462317⟩,
  ⟨3140710,3462282⟩,
  ⟨3140670,3462247⟩,
  ⟨3140629,3462212⟩,
  ⟨3140588,3462177⟩,
  ⟨3140548,3462142⟩,
  ⟨3140507,3462107⟩,
  ⟨3140467,3462072⟩,
  ⟨3140426,3462037⟩,
  ⟨3140386,3462002⟩,
  ⟨3140345,3461967⟩,
  ⟨3140305,3461932⟩,
  ⟨3140264,3461897⟩,
  ⟨3140223,3461862⟩,
  ⟨3140183,3461827⟩,
  ⟨3140142,3461792⟩,
  ⟨3140102,3461757⟩,
  ⟨3140061,3461722⟩,
  ⟨3140021,3461687⟩,
  ⟨3139980,3461652⟩,
  ⟨3139940,3461617⟩,
  ⟨3139899,3461582⟩,
  ⟨3139858,3461547⟩,
  ⟨3139818,3461512⟩,
  ⟨3139777,3461477⟩,
  ⟨3139737,3461442⟩,
  ⟨3139696,3461407⟩
]

theorem screenA156000Block15360_15392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary15392 screenA156000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15360 screenA156000Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15392_15424 : List CellEndpoint := [
  ⟨3139656,3461372⟩,
  ⟨3139615,3461337⟩,
  ⟨3139575,3461302⟩,
  ⟨3139534,3461267⟩,
  ⟨3139494,3461232⟩,
  ⟨3139453,3461197⟩,
  ⟨3139413,3461162⟩,
  ⟨3139372,3461127⟩,
  ⟨3139332,3461092⟩,
  ⟨3139291,3461057⟩,
  ⟨3139251,3461022⟩,
  ⟨3139210,3460987⟩,
  ⟨3139170,3460952⟩,
  ⟨3139129,3460917⟩,
  ⟨3139089,3460882⟩,
  ⟨3139048,3460847⟩,
  ⟨3139008,3460813⟩,
  ⟨3138967,3460778⟩,
  ⟨3138927,3460743⟩,
  ⟨3138886,3460708⟩,
  ⟨3138846,3460673⟩,
  ⟨3138805,3460638⟩,
  ⟨3138765,3460603⟩,
  ⟨3138724,3460568⟩,
  ⟨3138684,3460533⟩,
  ⟨3138643,3460498⟩,
  ⟨3138603,3460463⟩,
  ⟨3138562,3460428⟩,
  ⟨3138522,3460393⟩,
  ⟨3138481,3460358⟩,
  ⟨3138441,3460323⟩,
  ⟨3138400,3460289⟩
]

theorem screenA156000Block15392_15424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15392 screenA156000Boundary15424 screenA156000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15392 screenA156000Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15424_15456 : List CellEndpoint := [
  ⟨3138360,3460254⟩,
  ⟨3138320,3460219⟩,
  ⟨3138279,3460184⟩,
  ⟨3138239,3460149⟩,
  ⟨3138198,3460114⟩,
  ⟨3138158,3460079⟩,
  ⟨3138117,3460044⟩,
  ⟨3138077,3460009⟩,
  ⟨3138036,3459974⟩,
  ⟨3137996,3459940⟩,
  ⟨3137955,3459905⟩,
  ⟨3137915,3459870⟩,
  ⟨3137875,3459835⟩,
  ⟨3137834,3459800⟩,
  ⟨3137794,3459765⟩,
  ⟨3137753,3459730⟩,
  ⟨3137713,3459695⟩,
  ⟨3137672,3459660⟩,
  ⟨3137632,3459626⟩,
  ⟨3137591,3459591⟩,
  ⟨3137551,3459556⟩,
  ⟨3137511,3459521⟩,
  ⟨3137470,3459486⟩,
  ⟨3137430,3459451⟩,
  ⟨3137389,3459416⟩,
  ⟨3137349,3459381⟩,
  ⟨3137309,3459347⟩,
  ⟨3137268,3459312⟩,
  ⟨3137228,3459277⟩,
  ⟨3137187,3459242⟩,
  ⟨3137147,3459207⟩,
  ⟨3137106,3459172⟩
]

theorem screenA156000Block15424_15456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15424 screenA156000Boundary15456 screenA156000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15424 screenA156000Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15456_15488 : List CellEndpoint := [
  ⟨3137066,3459137⟩,
  ⟨3137026,3459103⟩,
  ⟨3136985,3459068⟩,
  ⟨3136945,3459033⟩,
  ⟨3136904,3458998⟩,
  ⟨3136864,3458963⟩,
  ⟨3136824,3458928⟩,
  ⟨3136783,3458893⟩,
  ⟨3136743,3458859⟩,
  ⟨3136702,3458824⟩,
  ⟨3136662,3458789⟩,
  ⟨3136622,3458754⟩,
  ⟨3136581,3458719⟩,
  ⟨3136541,3458684⟩,
  ⟨3136501,3458650⟩,
  ⟨3136460,3458615⟩,
  ⟨3136420,3458580⟩,
  ⟨3136379,3458545⟩,
  ⟨3136339,3458510⟩,
  ⟨3136299,3458476⟩,
  ⟨3136258,3458441⟩,
  ⟨3136218,3458406⟩,
  ⟨3136178,3458371⟩,
  ⟨3136137,3458336⟩,
  ⟨3136097,3458302⟩,
  ⟨3136056,3458267⟩,
  ⟨3136016,3458232⟩,
  ⟨3135976,3458197⟩,
  ⟨3135935,3458162⟩,
  ⟨3135895,3458128⟩,
  ⟨3135855,3458093⟩,
  ⟨3135814,3458058⟩
]

theorem screenA156000Block15456_15488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15456 screenA156000Boundary15488 screenA156000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15456 screenA156000Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15488_15520 : List CellEndpoint := [
  ⟨3135774,3458023⟩,
  ⟨3135734,3457988⟩,
  ⟨3135693,3457954⟩,
  ⟨3135653,3457919⟩,
  ⟨3135613,3457884⟩,
  ⟨3135572,3457849⟩,
  ⟨3135532,3457814⟩,
  ⟨3135492,3457780⟩,
  ⟨3135451,3457745⟩,
  ⟨3135411,3457710⟩,
  ⟨3135371,3457675⟩,
  ⟨3135330,3457641⟩,
  ⟨3135290,3457606⟩,
  ⟨3135250,3457571⟩,
  ⟨3135209,3457536⟩,
  ⟨3135169,3457502⟩,
  ⟨3135129,3457467⟩,
  ⟨3135088,3457432⟩,
  ⟨3135048,3457397⟩,
  ⟨3135008,3457362⟩,
  ⟨3134967,3457328⟩,
  ⟨3134927,3457293⟩,
  ⟨3134887,3457258⟩,
  ⟨3134846,3457223⟩,
  ⟨3134806,3457189⟩,
  ⟨3134766,3457154⟩,
  ⟨3134726,3457119⟩,
  ⟨3134685,3457085⟩,
  ⟨3134645,3457050⟩,
  ⟨3134605,3457015⟩,
  ⟨3134564,3456980⟩,
  ⟨3134524,3456946⟩
]

theorem screenA156000Block15488_15520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15488 screenA156000Boundary15520 screenA156000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15488 screenA156000Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15520_15552 : List CellEndpoint := [
  ⟨3134484,3456911⟩,
  ⟨3134443,3456876⟩,
  ⟨3134403,3456841⟩,
  ⟨3134363,3456807⟩,
  ⟨3134323,3456772⟩,
  ⟨3134282,3456737⟩,
  ⟨3134242,3456703⟩,
  ⟨3134202,3456668⟩,
  ⟨3134162,3456633⟩,
  ⟨3134121,3456598⟩,
  ⟨3134081,3456564⟩,
  ⟨3134041,3456529⟩,
  ⟨3134000,3456494⟩,
  ⟨3133960,3456460⟩,
  ⟨3133920,3456425⟩,
  ⟨3133880,3456390⟩,
  ⟨3133839,3456355⟩,
  ⟨3133799,3456321⟩,
  ⟨3133759,3456286⟩,
  ⟨3133719,3456251⟩,
  ⟨3133678,3456217⟩,
  ⟨3133638,3456182⟩,
  ⟨3133598,3456147⟩,
  ⟨3133558,3456113⟩,
  ⟨3133517,3456078⟩,
  ⟨3133477,3456043⟩,
  ⟨3133437,3456009⟩,
  ⟨3133397,3455974⟩,
  ⟨3133356,3455939⟩,
  ⟨3133316,3455905⟩,
  ⟨3133276,3455870⟩,
  ⟨3133236,3455835⟩
]

theorem screenA156000Block15520_15552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15520 screenA156000Boundary15552 screenA156000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15520 screenA156000Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15552_15584 : List CellEndpoint := [
  ⟨3133196,3455801⟩,
  ⟨3133155,3455766⟩,
  ⟨3133115,3455731⟩,
  ⟨3133075,3455697⟩,
  ⟨3133035,3455662⟩,
  ⟨3132994,3455627⟩,
  ⟨3132954,3455593⟩,
  ⟨3132914,3455558⟩,
  ⟨3132874,3455523⟩,
  ⟨3132834,3455489⟩,
  ⟨3132793,3455454⟩,
  ⟨3132753,3455419⟩,
  ⟨3132713,3455385⟩,
  ⟨3132673,3455350⟩,
  ⟨3132633,3455315⟩,
  ⟨3132592,3455281⟩,
  ⟨3132552,3455246⟩,
  ⟨3132512,3455212⟩,
  ⟨3132472,3455177⟩,
  ⟨3132432,3455142⟩,
  ⟨3132391,3455108⟩,
  ⟨3132351,3455073⟩,
  ⟨3132311,3455038⟩,
  ⟨3132271,3455004⟩,
  ⟨3132231,3454969⟩,
  ⟨3132190,3454935⟩,
  ⟨3132150,3454900⟩,
  ⟨3132110,3454865⟩,
  ⟨3132070,3454831⟩,
  ⟨3132030,3454796⟩,
  ⟨3131990,3454761⟩,
  ⟨3131949,3454727⟩
]

theorem screenA156000Block15552_15584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15552 screenA156000Boundary15584 screenA156000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15552 screenA156000Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15584_15616 : List CellEndpoint := [
  ⟨3131909,3454692⟩,
  ⟨3131869,3454658⟩,
  ⟨3131829,3454623⟩,
  ⟨3131789,3454588⟩,
  ⟨3131749,3454554⟩,
  ⟨3131708,3454519⟩,
  ⟨3131668,3454485⟩,
  ⟨3131628,3454450⟩,
  ⟨3131588,3454415⟩,
  ⟨3131548,3454381⟩,
  ⟨3131508,3454346⟩,
  ⟨3131468,3454312⟩,
  ⟨3131427,3454277⟩,
  ⟨3131387,3454243⟩,
  ⟨3131347,3454208⟩,
  ⟨3131307,3454173⟩,
  ⟨3131267,3454139⟩,
  ⟨3131227,3454104⟩,
  ⟨3131187,3454070⟩,
  ⟨3131146,3454035⟩,
  ⟨3131106,3454001⟩,
  ⟨3131066,3453966⟩,
  ⟨3131026,3453931⟩,
  ⟨3130986,3453897⟩,
  ⟨3130946,3453862⟩,
  ⟨3130906,3453828⟩,
  ⟨3130866,3453793⟩,
  ⟨3130825,3453759⟩,
  ⟨3130785,3453724⟩,
  ⟨3130745,3453690⟩,
  ⟨3130705,3453655⟩,
  ⟨3130665,3453620⟩
]

theorem screenA156000Block15584_15616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15584 screenA156000Boundary15616 screenA156000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15584 screenA156000Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15616_15648 : List CellEndpoint := [
  ⟨3130625,3453586⟩,
  ⟨3130585,3453551⟩,
  ⟨3130545,3453517⟩,
  ⟨3130505,3453482⟩,
  ⟨3130464,3453448⟩,
  ⟨3130424,3453413⟩,
  ⟨3130384,3453379⟩,
  ⟨3130344,3453344⟩,
  ⟨3130304,3453310⟩,
  ⟨3130264,3453275⟩,
  ⟨3130224,3453241⟩,
  ⟨3130184,3453206⟩,
  ⟨3130144,3453172⟩,
  ⟨3130104,3453137⟩,
  ⟨3130063,3453102⟩,
  ⟨3130023,3453068⟩,
  ⟨3129983,3453033⟩,
  ⟨3129943,3452999⟩,
  ⟨3129903,3452964⟩,
  ⟨3129863,3452930⟩,
  ⟨3129823,3452895⟩,
  ⟨3129783,3452861⟩,
  ⟨3129743,3452826⟩,
  ⟨3129703,3452792⟩,
  ⟨3129663,3452757⟩,
  ⟨3129623,3452723⟩,
  ⟨3129583,3452688⟩,
  ⟨3129542,3452654⟩,
  ⟨3129502,3452619⟩,
  ⟨3129462,3452585⟩,
  ⟨3129422,3452550⟩,
  ⟨3129382,3452516⟩
]

theorem screenA156000Block15616_15648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15616 screenA156000Boundary15648 screenA156000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15616 screenA156000Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15648_15680 : List CellEndpoint := [
  ⟨3129342,3452481⟩,
  ⟨3129302,3452447⟩,
  ⟨3129262,3452413⟩,
  ⟨3129222,3452378⟩,
  ⟨3129182,3452344⟩,
  ⟨3129142,3452309⟩,
  ⟨3129102,3452275⟩,
  ⟨3129062,3452240⟩,
  ⟨3129022,3452206⟩,
  ⟨3128982,3452171⟩,
  ⟨3128942,3452137⟩,
  ⟨3128902,3452102⟩,
  ⟨3128862,3452068⟩,
  ⟨3128822,3452033⟩,
  ⟨3128782,3451999⟩,
  ⟨3128742,3451964⟩,
  ⟨3128702,3451930⟩,
  ⟨3128662,3451896⟩,
  ⟨3128621,3451861⟩,
  ⟨3128581,3451827⟩,
  ⟨3128541,3451792⟩,
  ⟨3128501,3451758⟩,
  ⟨3128461,3451723⟩,
  ⟨3128421,3451689⟩,
  ⟨3128381,3451654⟩,
  ⟨3128341,3451620⟩,
  ⟨3128301,3451586⟩,
  ⟨3128261,3451551⟩,
  ⟨3128221,3451517⟩,
  ⟨3128181,3451482⟩,
  ⟨3128141,3451448⟩,
  ⟨3128101,3451413⟩
]

theorem screenA156000Block15648_15680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15648 screenA156000Boundary15680 screenA156000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15648 screenA156000Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15680_15712 : List CellEndpoint := [
  ⟨3128061,3451379⟩,
  ⟨3128021,3451345⟩,
  ⟨3127981,3451310⟩,
  ⟨3127941,3451276⟩,
  ⟨3127901,3451241⟩,
  ⟨3127861,3451207⟩,
  ⟨3127821,3451173⟩,
  ⟨3127782,3451138⟩,
  ⟨3127742,3451104⟩,
  ⟨3127702,3451069⟩,
  ⟨3127662,3451035⟩,
  ⟨3127622,3451001⟩,
  ⟨3127582,3450966⟩,
  ⟨3127542,3450932⟩,
  ⟨3127502,3450897⟩,
  ⟨3127462,3450863⟩,
  ⟨3127422,3450829⟩,
  ⟨3127382,3450794⟩,
  ⟨3127342,3450760⟩,
  ⟨3127302,3450725⟩,
  ⟨3127262,3450691⟩,
  ⟨3127222,3450657⟩,
  ⟨3127182,3450622⟩,
  ⟨3127142,3450588⟩,
  ⟨3127102,3450553⟩,
  ⟨3127062,3450519⟩,
  ⟨3127022,3450485⟩,
  ⟨3126982,3450450⟩,
  ⟨3126942,3450416⟩,
  ⟨3126902,3450382⟩,
  ⟨3126862,3450347⟩,
  ⟨3126823,3450313⟩
]

theorem screenA156000Block15680_15712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15680 screenA156000Boundary15712 screenA156000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15680 screenA156000Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15712_15744 : List CellEndpoint := [
  ⟨3126783,3450279⟩,
  ⟨3126743,3450244⟩,
  ⟨3126703,3450210⟩,
  ⟨3126663,3450175⟩,
  ⟨3126623,3450141⟩,
  ⟨3126583,3450107⟩,
  ⟨3126543,3450072⟩,
  ⟨3126503,3450038⟩,
  ⟨3126463,3450004⟩,
  ⟨3126423,3449969⟩,
  ⟨3126383,3449935⟩,
  ⟨3126343,3449901⟩,
  ⟨3126304,3449866⟩,
  ⟨3126264,3449832⟩,
  ⟨3126224,3449798⟩,
  ⟨3126184,3449763⟩,
  ⟨3126144,3449729⟩,
  ⟨3126104,3449695⟩,
  ⟨3126064,3449660⟩,
  ⟨3126024,3449626⟩,
  ⟨3125984,3449592⟩,
  ⟨3125944,3449557⟩,
  ⟨3125905,3449523⟩,
  ⟨3125865,3449489⟩,
  ⟨3125825,3449454⟩,
  ⟨3125785,3449420⟩,
  ⟨3125745,3449386⟩,
  ⟨3125705,3449351⟩,
  ⟨3125665,3449317⟩,
  ⟨3125625,3449283⟩,
  ⟨3125585,3449249⟩,
  ⟨3125546,3449214⟩
]

theorem screenA156000Block15712_15744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15712 screenA156000Boundary15744 screenA156000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15712 screenA156000Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15744_15776 : List CellEndpoint := [
  ⟨3125506,3449180⟩,
  ⟨3125466,3449146⟩,
  ⟨3125426,3449111⟩,
  ⟨3125386,3449077⟩,
  ⟨3125346,3449043⟩,
  ⟨3125306,3449008⟩,
  ⟨3125266,3448974⟩,
  ⟨3125227,3448940⟩,
  ⟨3125187,3448906⟩,
  ⟨3125147,3448871⟩,
  ⟨3125107,3448837⟩,
  ⟨3125067,3448803⟩,
  ⟨3125027,3448768⟩,
  ⟨3124987,3448734⟩,
  ⟨3124948,3448700⟩,
  ⟨3124908,3448666⟩,
  ⟨3124868,3448631⟩,
  ⟨3124828,3448597⟩,
  ⟨3124788,3448563⟩,
  ⟨3124748,3448529⟩,
  ⟨3124709,3448494⟩,
  ⟨3124669,3448460⟩,
  ⟨3124629,3448426⟩,
  ⟨3124589,3448392⟩,
  ⟨3124549,3448357⟩,
  ⟨3124509,3448323⟩,
  ⟨3124470,3448289⟩,
  ⟨3124430,3448254⟩,
  ⟨3124390,3448220⟩,
  ⟨3124350,3448186⟩,
  ⟨3124310,3448152⟩,
  ⟨3124270,3448118⟩
]

theorem screenA156000Block15744_15776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15744 screenA156000Boundary15776 screenA156000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15744 screenA156000Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15776_15808 : List CellEndpoint := [
  ⟨3124231,3448083⟩,
  ⟨3124191,3448049⟩,
  ⟨3124151,3448015⟩,
  ⟨3124111,3447981⟩,
  ⟨3124071,3447946⟩,
  ⟨3124031,3447912⟩,
  ⟨3123992,3447878⟩,
  ⟨3123952,3447844⟩,
  ⟨3123912,3447809⟩,
  ⟨3123872,3447775⟩,
  ⟨3123832,3447741⟩,
  ⟨3123793,3447707⟩,
  ⟨3123753,3447673⟩,
  ⟨3123713,3447638⟩,
  ⟨3123673,3447604⟩,
  ⟨3123633,3447570⟩,
  ⟨3123594,3447536⟩,
  ⟨3123554,3447501⟩,
  ⟨3123514,3447467⟩,
  ⟨3123474,3447433⟩,
  ⟨3123434,3447399⟩,
  ⟨3123395,3447365⟩,
  ⟨3123355,3447330⟩,
  ⟨3123315,3447296⟩,
  ⟨3123275,3447262⟩,
  ⟨3123236,3447228⟩,
  ⟨3123196,3447194⟩,
  ⟨3123156,3447159⟩,
  ⟨3123116,3447125⟩,
  ⟨3123076,3447091⟩,
  ⟨3123037,3447057⟩,
  ⟨3122997,3447023⟩
]

theorem screenA156000Block15776_15808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15776 screenA156000Boundary15808 screenA156000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15776 screenA156000Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15808_15840 : List CellEndpoint := [
  ⟨3122957,3446989⟩,
  ⟨3122917,3446954⟩,
  ⟨3122878,3446920⟩,
  ⟨3122838,3446886⟩,
  ⟨3122798,3446852⟩,
  ⟨3122758,3446818⟩,
  ⟨3122719,3446783⟩,
  ⟨3122679,3446749⟩,
  ⟨3122639,3446715⟩,
  ⟨3122599,3446681⟩,
  ⟨3122560,3446647⟩,
  ⟨3122520,3446613⟩,
  ⟨3122480,3446578⟩,
  ⟨3122440,3446544⟩,
  ⟨3122401,3446510⟩,
  ⟨3122361,3446476⟩,
  ⟨3122321,3446442⟩,
  ⟨3122281,3446408⟩,
  ⟨3122242,3446374⟩,
  ⟨3122202,3446339⟩,
  ⟨3122162,3446305⟩,
  ⟨3122123,3446271⟩,
  ⟨3122083,3446237⟩,
  ⟨3122043,3446203⟩,
  ⟨3122003,3446169⟩,
  ⟨3121964,3446135⟩,
  ⟨3121924,3446100⟩,
  ⟨3121884,3446066⟩,
  ⟨3121845,3446032⟩,
  ⟨3121805,3445998⟩,
  ⟨3121765,3445964⟩,
  ⟨3121725,3445930⟩
]

theorem screenA156000Block15808_15840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15808 screenA156000Boundary15840 screenA156000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15808 screenA156000Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15840_15872 : List CellEndpoint := [
  ⟨3121686,3445896⟩,
  ⟨3121646,3445862⟩,
  ⟨3121606,3445827⟩,
  ⟨3121567,3445793⟩,
  ⟨3121527,3445759⟩,
  ⟨3121487,3445725⟩,
  ⟨3121447,3445691⟩,
  ⟨3121408,3445657⟩,
  ⟨3121368,3445623⟩,
  ⟨3121328,3445589⟩,
  ⟨3121289,3445555⟩,
  ⟨3121249,3445520⟩,
  ⟨3121209,3445486⟩,
  ⟨3121170,3445452⟩,
  ⟨3121130,3445418⟩,
  ⟨3121090,3445384⟩,
  ⟨3121051,3445350⟩,
  ⟨3121011,3445316⟩,
  ⟨3120971,3445282⟩,
  ⟨3120932,3445248⟩,
  ⟨3120892,3445214⟩,
  ⟨3120852,3445180⟩,
  ⟨3120813,3445145⟩,
  ⟨3120773,3445111⟩,
  ⟨3120733,3445077⟩,
  ⟨3120694,3445043⟩,
  ⟨3120654,3445009⟩,
  ⟨3120614,3444975⟩,
  ⟨3120575,3444941⟩,
  ⟨3120535,3444907⟩,
  ⟨3120495,3444873⟩,
  ⟨3120456,3444839⟩
]

theorem screenA156000Block15840_15872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15840 screenA156000Boundary15872 screenA156000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15840 screenA156000Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15360_15424 : List CellEndpoint := screenA156000Rows15360_15392++screenA156000Rows15392_15424
theorem screenA156000Block15360_15424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary15424 screenA156000Rows15360_15424 :=
  screenA156000Block15360_15392.append screenA156000Block15392_15424

def screenA156000Rows15424_15488 : List CellEndpoint := screenA156000Rows15424_15456++screenA156000Rows15456_15488
theorem screenA156000Block15424_15488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15424 screenA156000Boundary15488 screenA156000Rows15424_15488 :=
  screenA156000Block15424_15456.append screenA156000Block15456_15488

def screenA156000Rows15360_15488 : List CellEndpoint := screenA156000Rows15360_15424++screenA156000Rows15424_15488
theorem screenA156000Block15360_15488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary15488 screenA156000Rows15360_15488 :=
  screenA156000Block15360_15424.append screenA156000Block15424_15488

def screenA156000Rows15488_15552 : List CellEndpoint := screenA156000Rows15488_15520++screenA156000Rows15520_15552
theorem screenA156000Block15488_15552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15488 screenA156000Boundary15552 screenA156000Rows15488_15552 :=
  screenA156000Block15488_15520.append screenA156000Block15520_15552

def screenA156000Rows15552_15616 : List CellEndpoint := screenA156000Rows15552_15584++screenA156000Rows15584_15616
theorem screenA156000Block15552_15616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15552 screenA156000Boundary15616 screenA156000Rows15552_15616 :=
  screenA156000Block15552_15584.append screenA156000Block15584_15616

def screenA156000Rows15488_15616 : List CellEndpoint := screenA156000Rows15488_15552++screenA156000Rows15552_15616
theorem screenA156000Block15488_15616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15488 screenA156000Boundary15616 screenA156000Rows15488_15616 :=
  screenA156000Block15488_15552.append screenA156000Block15552_15616

def screenA156000Rows15360_15616 : List CellEndpoint := screenA156000Rows15360_15488++screenA156000Rows15488_15616
theorem screenA156000Block15360_15616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary15616 screenA156000Rows15360_15616 :=
  screenA156000Block15360_15488.append screenA156000Block15488_15616

def screenA156000Rows15616_15680 : List CellEndpoint := screenA156000Rows15616_15648++screenA156000Rows15648_15680
theorem screenA156000Block15616_15680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15616 screenA156000Boundary15680 screenA156000Rows15616_15680 :=
  screenA156000Block15616_15648.append screenA156000Block15648_15680

def screenA156000Rows15680_15744 : List CellEndpoint := screenA156000Rows15680_15712++screenA156000Rows15712_15744
theorem screenA156000Block15680_15744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15680 screenA156000Boundary15744 screenA156000Rows15680_15744 :=
  screenA156000Block15680_15712.append screenA156000Block15712_15744

def screenA156000Rows15616_15744 : List CellEndpoint := screenA156000Rows15616_15680++screenA156000Rows15680_15744
theorem screenA156000Block15616_15744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15616 screenA156000Boundary15744 screenA156000Rows15616_15744 :=
  screenA156000Block15616_15680.append screenA156000Block15680_15744

def screenA156000Rows15744_15808 : List CellEndpoint := screenA156000Rows15744_15776++screenA156000Rows15776_15808
theorem screenA156000Block15744_15808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15744 screenA156000Boundary15808 screenA156000Rows15744_15808 :=
  screenA156000Block15744_15776.append screenA156000Block15776_15808

def screenA156000Rows15808_15872 : List CellEndpoint := screenA156000Rows15808_15840++screenA156000Rows15840_15872
theorem screenA156000Block15808_15872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15808 screenA156000Boundary15872 screenA156000Rows15808_15872 :=
  screenA156000Block15808_15840.append screenA156000Block15840_15872

def screenA156000Rows15744_15872 : List CellEndpoint := screenA156000Rows15744_15808++screenA156000Rows15808_15872
theorem screenA156000Block15744_15872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15744 screenA156000Boundary15872 screenA156000Rows15744_15872 :=
  screenA156000Block15744_15808.append screenA156000Block15808_15872

def screenA156000Rows15616_15872 : List CellEndpoint := screenA156000Rows15616_15744++screenA156000Rows15744_15872
theorem screenA156000Block15616_15872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15616 screenA156000Boundary15872 screenA156000Rows15616_15872 :=
  screenA156000Block15616_15744.append screenA156000Block15744_15872

def screenA156000Rows15360_15872 : List CellEndpoint := screenA156000Rows15360_15616++screenA156000Rows15616_15872
theorem screenA156000Block15360_15872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary15872 screenA156000Rows15360_15872 :=
  screenA156000Block15360_15616.append screenA156000Block15616_15872

end V8.RealModel.ScreenGrid
