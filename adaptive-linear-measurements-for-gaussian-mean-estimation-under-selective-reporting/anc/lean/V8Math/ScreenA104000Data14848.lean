import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows14848_14880 : List CellEndpoint := [
  ⟨3031282,3362321⟩,
  ⟨3031238,3362284⟩,
  ⟨3031195,3362247⟩,
  ⟨3031152,3362210⟩,
  ⟨3031108,3362173⟩,
  ⟨3031065,3362135⟩,
  ⟨3031021,3362098⟩,
  ⟨3030978,3362061⟩,
  ⟨3030935,3362024⟩,
  ⟨3030891,3361987⟩,
  ⟨3030848,3361950⟩,
  ⟨3030804,3361912⟩,
  ⟨3030761,3361875⟩,
  ⟨3030718,3361838⟩,
  ⟨3030674,3361801⟩,
  ⟨3030631,3361764⟩,
  ⟨3030588,3361727⟩,
  ⟨3030544,3361689⟩,
  ⟨3030501,3361652⟩,
  ⟨3030457,3361615⟩,
  ⟨3030414,3361578⟩,
  ⟨3030371,3361541⟩,
  ⟨3030327,3361504⟩,
  ⟨3030284,3361467⟩,
  ⟨3030241,3361429⟩,
  ⟨3030197,3361392⟩,
  ⟨3030154,3361355⟩,
  ⟨3030111,3361318⟩,
  ⟨3030067,3361281⟩,
  ⟨3030024,3361244⟩,
  ⟨3029980,3361207⟩,
  ⟨3029937,3361170⟩
]

theorem screenA104000Block14848_14880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14848 screenA104000Boundary14880 screenA104000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14848 screenA104000Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14880_14912 : List CellEndpoint := [
  ⟨3029894,3361132⟩,
  ⟨3029850,3361095⟩,
  ⟨3029807,3361058⟩,
  ⟨3029764,3361021⟩,
  ⟨3029720,3360984⟩,
  ⟨3029677,3360947⟩,
  ⟨3029634,3360910⟩,
  ⟨3029590,3360873⟩,
  ⟨3029547,3360835⟩,
  ⟨3029504,3360798⟩,
  ⟨3029460,3360761⟩,
  ⟨3029417,3360724⟩,
  ⟨3029374,3360687⟩,
  ⟨3029330,3360650⟩,
  ⟨3029287,3360613⟩,
  ⟨3029244,3360576⟩,
  ⟨3029200,3360539⟩,
  ⟨3029157,3360502⟩,
  ⟨3029114,3360465⟩,
  ⟨3029071,3360427⟩,
  ⟨3029027,3360390⟩,
  ⟨3028984,3360353⟩,
  ⟨3028941,3360316⟩,
  ⟨3028897,3360279⟩,
  ⟨3028854,3360242⟩,
  ⟨3028811,3360205⟩,
  ⟨3028767,3360168⟩,
  ⟨3028724,3360131⟩,
  ⟨3028681,3360094⟩,
  ⟨3028638,3360057⟩,
  ⟨3028594,3360020⟩,
  ⟨3028551,3359983⟩
]

theorem screenA104000Block14880_14912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14880 screenA104000Boundary14912 screenA104000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14880 screenA104000Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14912_14944 : List CellEndpoint := [
  ⟨3028508,3359946⟩,
  ⟨3028465,3359909⟩,
  ⟨3028421,3359871⟩,
  ⟨3028378,3359834⟩,
  ⟨3028335,3359797⟩,
  ⟨3028291,3359760⟩,
  ⟨3028248,3359723⟩,
  ⟨3028205,3359686⟩,
  ⟨3028162,3359649⟩,
  ⟨3028118,3359612⟩,
  ⟨3028075,3359575⟩,
  ⟨3028032,3359538⟩,
  ⟨3027989,3359501⟩,
  ⟨3027945,3359464⟩,
  ⟨3027902,3359427⟩,
  ⟨3027859,3359390⟩,
  ⟨3027816,3359353⟩,
  ⟨3027772,3359316⟩,
  ⟨3027729,3359279⟩,
  ⟨3027686,3359242⟩,
  ⟨3027643,3359205⟩,
  ⟨3027599,3359168⟩,
  ⟨3027556,3359131⟩,
  ⟨3027513,3359094⟩,
  ⟨3027470,3359057⟩,
  ⟨3027427,3359020⟩,
  ⟨3027383,3358983⟩,
  ⟨3027340,3358946⟩,
  ⟨3027297,3358909⟩,
  ⟨3027254,3358872⟩,
  ⟨3027210,3358835⟩,
  ⟨3027167,3358798⟩
]

theorem screenA104000Block14912_14944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14912 screenA104000Boundary14944 screenA104000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14912 screenA104000Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14944_14976 : List CellEndpoint := [
  ⟨3027124,3358761⟩,
  ⟨3027081,3358724⟩,
  ⟨3027038,3358687⟩,
  ⟨3026994,3358650⟩,
  ⟨3026951,3358613⟩,
  ⟨3026908,3358576⟩,
  ⟨3026865,3358539⟩,
  ⟨3026822,3358502⟩,
  ⟨3026778,3358465⟩,
  ⟨3026735,3358428⟩,
  ⟨3026692,3358391⟩,
  ⟨3026649,3358354⟩,
  ⟨3026606,3358317⟩,
  ⟨3026562,3358280⟩,
  ⟨3026519,3358243⟩,
  ⟨3026476,3358206⟩,
  ⟨3026433,3358169⟩,
  ⟨3026390,3358132⟩,
  ⟨3026347,3358096⟩,
  ⟨3026303,3358059⟩,
  ⟨3026260,3358022⟩,
  ⟨3026217,3357985⟩,
  ⟨3026174,3357948⟩,
  ⟨3026131,3357911⟩,
  ⟨3026088,3357874⟩,
  ⟨3026044,3357837⟩,
  ⟨3026001,3357800⟩,
  ⟨3025958,3357763⟩,
  ⟨3025915,3357726⟩,
  ⟨3025872,3357689⟩,
  ⟨3025829,3357652⟩,
  ⟨3025786,3357615⟩
]

theorem screenA104000Block14944_14976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14944 screenA104000Boundary14976 screenA104000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14944 screenA104000Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14976_15008 : List CellEndpoint := [
  ⟨3025742,3357578⟩,
  ⟨3025699,3357542⟩,
  ⟨3025656,3357505⟩,
  ⟨3025613,3357468⟩,
  ⟨3025570,3357431⟩,
  ⟨3025527,3357394⟩,
  ⟨3025484,3357357⟩,
  ⟨3025440,3357320⟩,
  ⟨3025397,3357283⟩,
  ⟨3025354,3357246⟩,
  ⟨3025311,3357209⟩,
  ⟨3025268,3357172⟩,
  ⟨3025225,3357136⟩,
  ⟨3025182,3357099⟩,
  ⟨3025139,3357062⟩,
  ⟨3025095,3357025⟩,
  ⟨3025052,3356988⟩,
  ⟨3025009,3356951⟩,
  ⟨3024966,3356914⟩,
  ⟨3024923,3356877⟩,
  ⟨3024880,3356840⟩,
  ⟨3024837,3356804⟩,
  ⟨3024794,3356767⟩,
  ⟨3024751,3356730⟩,
  ⟨3024707,3356693⟩,
  ⟨3024664,3356656⟩,
  ⟨3024621,3356619⟩,
  ⟨3024578,3356582⟩,
  ⟨3024535,3356546⟩,
  ⟨3024492,3356509⟩,
  ⟨3024449,3356472⟩,
  ⟨3024406,3356435⟩
]

theorem screenA104000Block14976_15008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14976 screenA104000Boundary15008 screenA104000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14976 screenA104000Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15008_15040 : List CellEndpoint := [
  ⟨3024363,3356398⟩,
  ⟨3024320,3356361⟩,
  ⟨3024277,3356324⟩,
  ⟨3024233,3356288⟩,
  ⟨3024190,3356251⟩,
  ⟨3024147,3356214⟩,
  ⟨3024104,3356177⟩,
  ⟨3024061,3356140⟩,
  ⟨3024018,3356103⟩,
  ⟨3023975,3356067⟩,
  ⟨3023932,3356030⟩,
  ⟨3023889,3355993⟩,
  ⟨3023846,3355956⟩,
  ⟨3023803,3355919⟩,
  ⟨3023760,3355882⟩,
  ⟨3023717,3355846⟩,
  ⟨3023674,3355809⟩,
  ⟨3023631,3355772⟩,
  ⟨3023587,3355735⟩,
  ⟨3023544,3355698⟩,
  ⟨3023501,3355662⟩,
  ⟨3023458,3355625⟩,
  ⟨3023415,3355588⟩,
  ⟨3023372,3355551⟩,
  ⟨3023329,3355514⟩,
  ⟨3023286,3355477⟩,
  ⟨3023243,3355441⟩,
  ⟨3023200,3355404⟩,
  ⟨3023157,3355367⟩,
  ⟨3023114,3355330⟩,
  ⟨3023071,3355294⟩,
  ⟨3023028,3355257⟩
]

theorem screenA104000Block15008_15040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15008 screenA104000Boundary15040 screenA104000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15008 screenA104000Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15040_15072 : List CellEndpoint := [
  ⟨3022985,3355220⟩,
  ⟨3022942,3355183⟩,
  ⟨3022899,3355146⟩,
  ⟨3022856,3355110⟩,
  ⟨3022813,3355073⟩,
  ⟨3022770,3355036⟩,
  ⟨3022727,3354999⟩,
  ⟨3022684,3354963⟩,
  ⟨3022641,3354926⟩,
  ⟨3022598,3354889⟩,
  ⟨3022555,3354852⟩,
  ⟨3022512,3354815⟩,
  ⟨3022469,3354779⟩,
  ⟨3022426,3354742⟩,
  ⟨3022383,3354705⟩,
  ⟨3022340,3354668⟩,
  ⟨3022297,3354632⟩,
  ⟨3022254,3354595⟩,
  ⟨3022211,3354558⟩,
  ⟨3022168,3354521⟩,
  ⟨3022125,3354485⟩,
  ⟨3022082,3354448⟩,
  ⟨3022039,3354411⟩,
  ⟨3021996,3354374⟩,
  ⟨3021953,3354338⟩,
  ⟨3021910,3354301⟩,
  ⟨3021867,3354264⟩,
  ⟨3021824,3354228⟩,
  ⟨3021781,3354191⟩,
  ⟨3021738,3354154⟩,
  ⟨3021695,3354117⟩,
  ⟨3021652,3354081⟩
]

theorem screenA104000Block15040_15072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15040 screenA104000Boundary15072 screenA104000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15040 screenA104000Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15072_15104 : List CellEndpoint := [
  ⟨3021609,3354044⟩,
  ⟨3021566,3354007⟩,
  ⟨3021523,3353970⟩,
  ⟨3021481,3353934⟩,
  ⟨3021438,3353897⟩,
  ⟨3021395,3353860⟩,
  ⟨3021352,3353824⟩,
  ⟨3021309,3353787⟩,
  ⟨3021266,3353750⟩,
  ⟨3021223,3353714⟩,
  ⟨3021180,3353677⟩,
  ⟨3021137,3353640⟩,
  ⟨3021094,3353603⟩,
  ⟨3021051,3353567⟩,
  ⟨3021008,3353530⟩,
  ⟨3020965,3353493⟩,
  ⟨3020922,3353457⟩,
  ⟨3020879,3353420⟩,
  ⟨3020837,3353383⟩,
  ⟨3020794,3353347⟩,
  ⟨3020751,3353310⟩,
  ⟨3020708,3353273⟩,
  ⟨3020665,3353237⟩,
  ⟨3020622,3353200⟩,
  ⟨3020579,3353163⟩,
  ⟨3020536,3353127⟩,
  ⟨3020493,3353090⟩,
  ⟨3020450,3353053⟩,
  ⟨3020407,3353017⟩,
  ⟨3020365,3352980⟩,
  ⟨3020322,3352943⟩,
  ⟨3020279,3352907⟩
]

theorem screenA104000Block15072_15104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15072 screenA104000Boundary15104 screenA104000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15072 screenA104000Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15104_15136 : List CellEndpoint := [
  ⟨3020236,3352870⟩,
  ⟨3020193,3352833⟩,
  ⟨3020150,3352797⟩,
  ⟨3020107,3352760⟩,
  ⟨3020064,3352723⟩,
  ⟨3020021,3352687⟩,
  ⟨3019979,3352650⟩,
  ⟨3019936,3352614⟩,
  ⟨3019893,3352577⟩,
  ⟨3019850,3352540⟩,
  ⟨3019807,3352504⟩,
  ⟨3019764,3352467⟩,
  ⟨3019721,3352430⟩,
  ⟨3019678,3352394⟩,
  ⟨3019636,3352357⟩,
  ⟨3019593,3352321⟩,
  ⟨3019550,3352284⟩,
  ⟨3019507,3352247⟩,
  ⟨3019464,3352211⟩,
  ⟨3019421,3352174⟩,
  ⟨3019378,3352137⟩,
  ⟨3019336,3352101⟩,
  ⟨3019293,3352064⟩,
  ⟨3019250,3352028⟩,
  ⟨3019207,3351991⟩,
  ⟨3019164,3351954⟩,
  ⟨3019121,3351918⟩,
  ⟨3019078,3351881⟩,
  ⟨3019036,3351845⟩,
  ⟨3018993,3351808⟩,
  ⟨3018950,3351771⟩,
  ⟨3018907,3351735⟩
]

theorem screenA104000Block15104_15136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15104 screenA104000Boundary15136 screenA104000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15104 screenA104000Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15136_15168 : List CellEndpoint := [
  ⟨3018864,3351698⟩,
  ⟨3018821,3351662⟩,
  ⟨3018779,3351625⟩,
  ⟨3018736,3351589⟩,
  ⟨3018693,3351552⟩,
  ⟨3018650,3351515⟩,
  ⟨3018607,3351479⟩,
  ⟨3018565,3351442⟩,
  ⟨3018522,3351406⟩,
  ⟨3018479,3351369⟩,
  ⟨3018436,3351333⟩,
  ⟨3018393,3351296⟩,
  ⟨3018351,3351259⟩,
  ⟨3018308,3351223⟩,
  ⟨3018265,3351186⟩,
  ⟨3018222,3351150⟩,
  ⟨3018179,3351113⟩,
  ⟨3018137,3351077⟩,
  ⟨3018094,3351040⟩,
  ⟨3018051,3351004⟩,
  ⟨3018008,3350967⟩,
  ⟨3017965,3350930⟩,
  ⟨3017923,3350894⟩,
  ⟨3017880,3350857⟩,
  ⟨3017837,3350821⟩,
  ⟨3017794,3350784⟩,
  ⟨3017751,3350748⟩,
  ⟨3017709,3350711⟩,
  ⟨3017666,3350675⟩,
  ⟨3017623,3350638⟩,
  ⟨3017580,3350602⟩,
  ⟨3017538,3350565⟩
]

theorem screenA104000Block15136_15168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15136 screenA104000Boundary15168 screenA104000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15136 screenA104000Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15168_15200 : List CellEndpoint := [
  ⟨3017495,3350529⟩,
  ⟨3017452,3350492⟩,
  ⟨3017409,3350456⟩,
  ⟨3017367,3350419⟩,
  ⟨3017324,3350383⟩,
  ⟨3017281,3350346⟩,
  ⟨3017238,3350310⟩,
  ⟨3017195,3350273⟩,
  ⟨3017153,3350237⟩,
  ⟨3017110,3350200⟩,
  ⟨3017067,3350164⟩,
  ⟨3017024,3350127⟩,
  ⟨3016982,3350091⟩,
  ⟨3016939,3350054⟩,
  ⟨3016896,3350018⟩,
  ⟨3016853,3349981⟩,
  ⟨3016811,3349945⟩,
  ⟨3016768,3349908⟩,
  ⟨3016725,3349872⟩,
  ⟨3016683,3349835⟩,
  ⟨3016640,3349799⟩,
  ⟨3016597,3349762⟩,
  ⟨3016554,3349726⟩,
  ⟨3016512,3349689⟩,
  ⟨3016469,3349653⟩,
  ⟨3016426,3349616⟩,
  ⟨3016383,3349580⟩,
  ⟨3016341,3349543⟩,
  ⟨3016298,3349507⟩,
  ⟨3016255,3349470⟩,
  ⟨3016213,3349434⟩,
  ⟨3016170,3349398⟩
]

theorem screenA104000Block15168_15200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15168 screenA104000Boundary15200 screenA104000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15168 screenA104000Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15200_15232 : List CellEndpoint := [
  ⟨3016127,3349361⟩,
  ⟨3016085,3349325⟩,
  ⟨3016042,3349288⟩,
  ⟨3015999,3349252⟩,
  ⟨3015956,3349215⟩,
  ⟨3015914,3349179⟩,
  ⟨3015871,3349142⟩,
  ⟨3015828,3349106⟩,
  ⟨3015786,3349070⟩,
  ⟨3015743,3349033⟩,
  ⟨3015700,3348997⟩,
  ⟨3015658,3348960⟩,
  ⟨3015615,3348924⟩,
  ⟨3015572,3348887⟩,
  ⟨3015530,3348851⟩,
  ⟨3015487,3348815⟩,
  ⟨3015444,3348778⟩,
  ⟨3015402,3348742⟩,
  ⟨3015359,3348705⟩,
  ⟨3015316,3348669⟩,
  ⟨3015274,3348632⟩,
  ⟨3015231,3348596⟩,
  ⟨3015188,3348560⟩,
  ⟨3015146,3348523⟩,
  ⟨3015103,3348487⟩,
  ⟨3015060,3348450⟩,
  ⟨3015018,3348414⟩,
  ⟨3014975,3348378⟩,
  ⟨3014932,3348341⟩,
  ⟨3014890,3348305⟩,
  ⟨3014847,3348268⟩,
  ⟨3014804,3348232⟩
]

theorem screenA104000Block15200_15232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15200 screenA104000Boundary15232 screenA104000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15200 screenA104000Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15232_15264 : List CellEndpoint := [
  ⟨3014762,3348196⟩,
  ⟨3014719,3348159⟩,
  ⟨3014676,3348123⟩,
  ⟨3014634,3348087⟩,
  ⟨3014591,3348050⟩,
  ⟨3014548,3348014⟩,
  ⟨3014506,3347977⟩,
  ⟨3014463,3347941⟩,
  ⟨3014421,3347905⟩,
  ⟨3014378,3347868⟩,
  ⟨3014335,3347832⟩,
  ⟨3014293,3347796⟩,
  ⟨3014250,3347759⟩,
  ⟨3014207,3347723⟩,
  ⟨3014165,3347686⟩,
  ⟨3014122,3347650⟩,
  ⟨3014080,3347614⟩,
  ⟨3014037,3347577⟩,
  ⟨3013994,3347541⟩,
  ⟨3013952,3347505⟩,
  ⟨3013909,3347468⟩,
  ⟨3013867,3347432⟩,
  ⟨3013824,3347396⟩,
  ⟨3013781,3347359⟩,
  ⟨3013739,3347323⟩,
  ⟨3013696,3347287⟩,
  ⟨3013654,3347250⟩,
  ⟨3013611,3347214⟩,
  ⟨3013568,3347178⟩,
  ⟨3013526,3347141⟩,
  ⟨3013483,3347105⟩,
  ⟨3013441,3347069⟩
]

theorem screenA104000Block15232_15264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15232 screenA104000Boundary15264 screenA104000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15232 screenA104000Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15264_15296 : List CellEndpoint := [
  ⟨3013398,3347032⟩,
  ⟨3013356,3346996⟩,
  ⟨3013313,3346960⟩,
  ⟨3013270,3346923⟩,
  ⟨3013228,3346887⟩,
  ⟨3013185,3346851⟩,
  ⟨3013143,3346814⟩,
  ⟨3013100,3346778⟩,
  ⟨3013058,3346742⟩,
  ⟨3013015,3346706⟩,
  ⟨3012972,3346669⟩,
  ⟨3012930,3346633⟩,
  ⟨3012887,3346597⟩,
  ⟨3012845,3346560⟩,
  ⟨3012802,3346524⟩,
  ⟨3012760,3346488⟩,
  ⟨3012717,3346451⟩,
  ⟨3012675,3346415⟩,
  ⟨3012632,3346379⟩,
  ⟨3012589,3346343⟩,
  ⟨3012547,3346306⟩,
  ⟨3012504,3346270⟩,
  ⟨3012462,3346234⟩,
  ⟨3012419,3346197⟩,
  ⟨3012377,3346161⟩,
  ⟨3012334,3346125⟩,
  ⟨3012292,3346089⟩,
  ⟨3012249,3346052⟩,
  ⟨3012207,3346016⟩,
  ⟨3012164,3345980⟩,
  ⟨3012122,3345944⟩,
  ⟨3012079,3345907⟩
]

theorem screenA104000Block15264_15296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15264 screenA104000Boundary15296 screenA104000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15264 screenA104000Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15296_15328 : List CellEndpoint := [
  ⟨3012037,3345871⟩,
  ⟨3011994,3345835⟩,
  ⟨3011952,3345799⟩,
  ⟨3011909,3345762⟩,
  ⟨3011867,3345726⟩,
  ⟨3011824,3345690⟩,
  ⟨3011782,3345654⟩,
  ⟨3011739,3345617⟩,
  ⟨3011697,3345581⟩,
  ⟨3011654,3345545⟩,
  ⟨3011612,3345509⟩,
  ⟨3011569,3345472⟩,
  ⟨3011527,3345436⟩,
  ⟨3011484,3345400⟩,
  ⟨3011442,3345364⟩,
  ⟨3011399,3345327⟩,
  ⟨3011357,3345291⟩,
  ⟨3011314,3345255⟩,
  ⟨3011272,3345219⟩,
  ⟨3011229,3345183⟩,
  ⟨3011187,3345146⟩,
  ⟨3011144,3345110⟩,
  ⟨3011102,3345074⟩,
  ⟨3011059,3345038⟩,
  ⟨3011017,3345002⟩,
  ⟨3010974,3344965⟩,
  ⟨3010932,3344929⟩,
  ⟨3010889,3344893⟩,
  ⟨3010847,3344857⟩,
  ⟨3010804,3344820⟩,
  ⟨3010762,3344784⟩,
  ⟨3010720,3344748⟩
]

theorem screenA104000Block15296_15328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15296 screenA104000Boundary15328 screenA104000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15296 screenA104000Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15328_15360 : List CellEndpoint := [
  ⟨3010677,3344712⟩,
  ⟨3010635,3344676⟩,
  ⟨3010592,3344640⟩,
  ⟨3010550,3344603⟩,
  ⟨3010507,3344567⟩,
  ⟨3010465,3344531⟩,
  ⟨3010422,3344495⟩,
  ⟨3010380,3344459⟩,
  ⟨3010337,3344422⟩,
  ⟨3010295,3344386⟩,
  ⟨3010253,3344350⟩,
  ⟨3010210,3344314⟩,
  ⟨3010168,3344278⟩,
  ⟨3010125,3344242⟩,
  ⟨3010083,3344205⟩,
  ⟨3010040,3344169⟩,
  ⟨3009998,3344133⟩,
  ⟨3009956,3344097⟩,
  ⟨3009913,3344061⟩,
  ⟨3009871,3344025⟩,
  ⟨3009828,3343988⟩,
  ⟨3009786,3343952⟩,
  ⟨3009743,3343916⟩,
  ⟨3009701,3343880⟩,
  ⟨3009659,3343844⟩,
  ⟨3009616,3343808⟩,
  ⟨3009574,3343772⟩,
  ⟨3009531,3343735⟩,
  ⟨3009489,3343699⟩,
  ⟨3009446,3343663⟩,
  ⟨3009404,3343627⟩,
  ⟨3009362,3343591⟩
]

theorem screenA104000Block15328_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15328 screenA104000Boundary15360 screenA104000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15328 screenA104000Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14848_14912 : List CellEndpoint := screenA104000Rows14848_14880++screenA104000Rows14880_14912
theorem screenA104000Block14848_14912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14848 screenA104000Boundary14912 screenA104000Rows14848_14912 :=
  screenA104000Block14848_14880.append screenA104000Block14880_14912

def screenA104000Rows14912_14976 : List CellEndpoint := screenA104000Rows14912_14944++screenA104000Rows14944_14976
theorem screenA104000Block14912_14976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14912 screenA104000Boundary14976 screenA104000Rows14912_14976 :=
  screenA104000Block14912_14944.append screenA104000Block14944_14976

def screenA104000Rows14848_14976 : List CellEndpoint := screenA104000Rows14848_14912++screenA104000Rows14912_14976
theorem screenA104000Block14848_14976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14848 screenA104000Boundary14976 screenA104000Rows14848_14976 :=
  screenA104000Block14848_14912.append screenA104000Block14912_14976

def screenA104000Rows14976_15040 : List CellEndpoint := screenA104000Rows14976_15008++screenA104000Rows15008_15040
theorem screenA104000Block14976_15040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14976 screenA104000Boundary15040 screenA104000Rows14976_15040 :=
  screenA104000Block14976_15008.append screenA104000Block15008_15040

def screenA104000Rows15040_15104 : List CellEndpoint := screenA104000Rows15040_15072++screenA104000Rows15072_15104
theorem screenA104000Block15040_15104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15040 screenA104000Boundary15104 screenA104000Rows15040_15104 :=
  screenA104000Block15040_15072.append screenA104000Block15072_15104

def screenA104000Rows14976_15104 : List CellEndpoint := screenA104000Rows14976_15040++screenA104000Rows15040_15104
theorem screenA104000Block14976_15104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14976 screenA104000Boundary15104 screenA104000Rows14976_15104 :=
  screenA104000Block14976_15040.append screenA104000Block15040_15104

def screenA104000Rows14848_15104 : List CellEndpoint := screenA104000Rows14848_14976++screenA104000Rows14976_15104
theorem screenA104000Block14848_15104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14848 screenA104000Boundary15104 screenA104000Rows14848_15104 :=
  screenA104000Block14848_14976.append screenA104000Block14976_15104

def screenA104000Rows15104_15168 : List CellEndpoint := screenA104000Rows15104_15136++screenA104000Rows15136_15168
theorem screenA104000Block15104_15168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15104 screenA104000Boundary15168 screenA104000Rows15104_15168 :=
  screenA104000Block15104_15136.append screenA104000Block15136_15168

def screenA104000Rows15168_15232 : List CellEndpoint := screenA104000Rows15168_15200++screenA104000Rows15200_15232
theorem screenA104000Block15168_15232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15168 screenA104000Boundary15232 screenA104000Rows15168_15232 :=
  screenA104000Block15168_15200.append screenA104000Block15200_15232

def screenA104000Rows15104_15232 : List CellEndpoint := screenA104000Rows15104_15168++screenA104000Rows15168_15232
theorem screenA104000Block15104_15232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15104 screenA104000Boundary15232 screenA104000Rows15104_15232 :=
  screenA104000Block15104_15168.append screenA104000Block15168_15232

def screenA104000Rows15232_15296 : List CellEndpoint := screenA104000Rows15232_15264++screenA104000Rows15264_15296
theorem screenA104000Block15232_15296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15232 screenA104000Boundary15296 screenA104000Rows15232_15296 :=
  screenA104000Block15232_15264.append screenA104000Block15264_15296

def screenA104000Rows15296_15360 : List CellEndpoint := screenA104000Rows15296_15328++screenA104000Rows15328_15360
theorem screenA104000Block15296_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15296 screenA104000Boundary15360 screenA104000Rows15296_15360 :=
  screenA104000Block15296_15328.append screenA104000Block15328_15360

def screenA104000Rows15232_15360 : List CellEndpoint := screenA104000Rows15232_15296++screenA104000Rows15296_15360
theorem screenA104000Block15232_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15232 screenA104000Boundary15360 screenA104000Rows15232_15360 :=
  screenA104000Block15232_15296.append screenA104000Block15296_15360

def screenA104000Rows15104_15360 : List CellEndpoint := screenA104000Rows15104_15232++screenA104000Rows15232_15360
theorem screenA104000Block15104_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15104 screenA104000Boundary15360 screenA104000Rows15104_15360 :=
  screenA104000Block15104_15232.append screenA104000Block15232_15360

def screenA104000Rows14848_15360 : List CellEndpoint := screenA104000Rows14848_15104++screenA104000Rows15104_15360
theorem screenA104000Block14848_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14848 screenA104000Boundary15360 screenA104000Rows14848_15360 :=
  screenA104000Block14848_15104.append screenA104000Block15104_15360

end V8.RealModel.ScreenGrid
