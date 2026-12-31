import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows12800_12832 : List CellEndpoint := [
  ⟨3438009,3728928⟩,
  ⟨3437965,3728889⟩,
  ⟨3437922,3728849⟩,
  ⟨3437878,3728810⟩,
  ⟨3437835,3728770⟩,
  ⟨3437791,3728731⟩,
  ⟨3437747,3728692⟩,
  ⟨3437704,3728652⟩,
  ⟨3437660,3728613⟩,
  ⟨3437617,3728574⟩,
  ⟨3437573,3728534⟩,
  ⟨3437529,3728495⟩,
  ⟨3437486,3728456⟩,
  ⟨3437442,3728416⟩,
  ⟨3437399,3728377⟩,
  ⟨3437355,3728338⟩,
  ⟨3437312,3728298⟩,
  ⟨3437268,3728259⟩,
  ⟨3437224,3728220⟩,
  ⟨3437181,3728180⟩,
  ⟨3437137,3728141⟩,
  ⟨3437094,3728102⟩,
  ⟨3437050,3728062⟩,
  ⟨3437007,3728023⟩,
  ⟨3436963,3727984⟩,
  ⟨3436920,3727944⟩,
  ⟨3436876,3727905⟩,
  ⟨3436832,3727866⟩,
  ⟨3436789,3727826⟩,
  ⟨3436745,3727787⟩,
  ⟨3436702,3727748⟩,
  ⟨3436658,3727708⟩
]

theorem screenA294200Block12800_12832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12800 screenA294200Boundary12832 screenA294200Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12800 screenA294200Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12832_12864 : List CellEndpoint := [
  ⟨3436615,3727669⟩,
  ⟨3436571,3727630⟩,
  ⟨3436528,3727591⟩,
  ⟨3436484,3727551⟩,
  ⟨3436441,3727512⟩,
  ⟨3436397,3727473⟩,
  ⟨3436354,3727433⟩,
  ⟨3436310,3727394⟩,
  ⟨3436267,3727355⟩,
  ⟨3436223,3727316⟩,
  ⟨3436180,3727276⟩,
  ⟨3436136,3727237⟩,
  ⟨3436093,3727198⟩,
  ⟨3436049,3727159⟩,
  ⟨3436006,3727119⟩,
  ⟨3435962,3727080⟩,
  ⟨3435919,3727041⟩,
  ⟨3435875,3727002⟩,
  ⟨3435832,3726962⟩,
  ⟨3435788,3726923⟩,
  ⟨3435745,3726884⟩,
  ⟨3435701,3726845⟩,
  ⟨3435658,3726805⟩,
  ⟨3435614,3726766⟩,
  ⟨3435571,3726727⟩,
  ⟨3435527,3726688⟩,
  ⟨3435484,3726649⟩,
  ⟨3435441,3726609⟩,
  ⟨3435397,3726570⟩,
  ⟨3435354,3726531⟩,
  ⟨3435310,3726492⟩,
  ⟨3435267,3726452⟩
]

theorem screenA294200Block12832_12864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12832 screenA294200Boundary12864 screenA294200Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12832 screenA294200Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12864_12896 : List CellEndpoint := [
  ⟨3435223,3726413⟩,
  ⟨3435180,3726374⟩,
  ⟨3435136,3726335⟩,
  ⟨3435093,3726296⟩,
  ⟨3435050,3726256⟩,
  ⟨3435006,3726217⟩,
  ⟨3434963,3726178⟩,
  ⟨3434919,3726139⟩,
  ⟨3434876,3726100⟩,
  ⟨3434832,3726060⟩,
  ⟨3434789,3726021⟩,
  ⟨3434746,3725982⟩,
  ⟨3434702,3725943⟩,
  ⟨3434659,3725904⟩,
  ⟨3434615,3725865⟩,
  ⟨3434572,3725825⟩,
  ⟨3434529,3725786⟩,
  ⟨3434485,3725747⟩,
  ⟨3434442,3725708⟩,
  ⟨3434398,3725669⟩,
  ⟨3434355,3725630⟩,
  ⟨3434312,3725590⟩,
  ⟨3434268,3725551⟩,
  ⟨3434225,3725512⟩,
  ⟨3434181,3725473⟩,
  ⟨3434138,3725434⟩,
  ⟨3434095,3725395⟩,
  ⟨3434051,3725356⟩,
  ⟨3434008,3725316⟩,
  ⟨3433965,3725277⟩,
  ⟨3433921,3725238⟩,
  ⟨3433878,3725199⟩
]

theorem screenA294200Block12864_12896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12864 screenA294200Boundary12896 screenA294200Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12864 screenA294200Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12896_12928 : List CellEndpoint := [
  ⟨3433834,3725160⟩,
  ⟨3433791,3725121⟩,
  ⟨3433748,3725082⟩,
  ⟨3433704,3725043⟩,
  ⟨3433661,3725004⟩,
  ⟨3433618,3724964⟩,
  ⟨3433574,3724925⟩,
  ⟨3433531,3724886⟩,
  ⟨3433488,3724847⟩,
  ⟨3433444,3724808⟩,
  ⟨3433401,3724769⟩,
  ⟨3433358,3724730⟩,
  ⟨3433314,3724691⟩,
  ⟨3433271,3724652⟩,
  ⟨3433228,3724613⟩,
  ⟨3433184,3724573⟩,
  ⟨3433141,3724534⟩,
  ⟨3433098,3724495⟩,
  ⟨3433054,3724456⟩,
  ⟨3433011,3724417⟩,
  ⟨3432968,3724378⟩,
  ⟨3432925,3724339⟩,
  ⟨3432881,3724300⟩,
  ⟨3432838,3724261⟩,
  ⟨3432795,3724222⟩,
  ⟨3432751,3724183⟩,
  ⟨3432708,3724144⟩,
  ⟨3432665,3724105⟩,
  ⟨3432621,3724066⟩,
  ⟨3432578,3724027⟩,
  ⟨3432535,3723988⟩,
  ⟨3432492,3723949⟩
]

theorem screenA294200Block12896_12928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12896 screenA294200Boundary12928 screenA294200Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12896 screenA294200Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12928_12960 : List CellEndpoint := [
  ⟨3432448,3723909⟩,
  ⟨3432405,3723870⟩,
  ⟨3432362,3723831⟩,
  ⟨3432319,3723792⟩,
  ⟨3432275,3723753⟩,
  ⟨3432232,3723714⟩,
  ⟨3432189,3723675⟩,
  ⟨3432146,3723636⟩,
  ⟨3432102,3723597⟩,
  ⟨3432059,3723558⟩,
  ⟨3432016,3723519⟩,
  ⟨3431973,3723480⟩,
  ⟨3431929,3723441⟩,
  ⟨3431886,3723402⟩,
  ⟨3431843,3723363⟩,
  ⟨3431800,3723324⟩,
  ⟨3431756,3723285⟩,
  ⟨3431713,3723246⟩,
  ⟨3431670,3723207⟩,
  ⟨3431627,3723168⟩,
  ⟨3431583,3723129⟩,
  ⟨3431540,3723090⟩,
  ⟨3431497,3723051⟩,
  ⟨3431454,3723012⟩,
  ⟨3431411,3722973⟩,
  ⟨3431367,3722934⟩,
  ⟨3431324,3722895⟩,
  ⟨3431281,3722856⟩,
  ⟨3431238,3722818⟩,
  ⟨3431194,3722779⟩,
  ⟨3431151,3722740⟩,
  ⟨3431108,3722701⟩
]

theorem screenA294200Block12928_12960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12928 screenA294200Boundary12960 screenA294200Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12928 screenA294200Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12960_12992 : List CellEndpoint := [
  ⟨3431065,3722662⟩,
  ⟨3431022,3722623⟩,
  ⟨3430978,3722584⟩,
  ⟨3430935,3722545⟩,
  ⟨3430892,3722506⟩,
  ⟨3430849,3722467⟩,
  ⟨3430806,3722428⟩,
  ⟨3430763,3722389⟩,
  ⟨3430719,3722350⟩,
  ⟨3430676,3722311⟩,
  ⟨3430633,3722272⟩,
  ⟨3430590,3722233⟩,
  ⟨3430547,3722194⟩,
  ⟨3430504,3722156⟩,
  ⟨3430460,3722117⟩,
  ⟨3430417,3722078⟩,
  ⟨3430374,3722039⟩,
  ⟨3430331,3722000⟩,
  ⟨3430288,3721961⟩,
  ⟨3430245,3721922⟩,
  ⟨3430201,3721883⟩,
  ⟨3430158,3721844⟩,
  ⟨3430115,3721805⟩,
  ⟨3430072,3721767⟩,
  ⟨3430029,3721728⟩,
  ⟨3429986,3721689⟩,
  ⟨3429943,3721650⟩,
  ⟨3429900,3721611⟩,
  ⟨3429856,3721572⟩,
  ⟨3429813,3721533⟩,
  ⟨3429770,3721494⟩,
  ⟨3429727,3721455⟩
]

theorem screenA294200Block12960_12992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12960 screenA294200Boundary12992 screenA294200Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12960 screenA294200Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12992_13024 : List CellEndpoint := [
  ⟨3429684,3721417⟩,
  ⟨3429641,3721378⟩,
  ⟨3429598,3721339⟩,
  ⟨3429555,3721300⟩,
  ⟨3429512,3721261⟩,
  ⟨3429468,3721222⟩,
  ⟨3429425,3721183⟩,
  ⟨3429382,3721145⟩,
  ⟨3429339,3721106⟩,
  ⟨3429296,3721067⟩,
  ⟨3429253,3721028⟩,
  ⟨3429210,3720989⟩,
  ⟨3429167,3720950⟩,
  ⟨3429124,3720912⟩,
  ⟨3429081,3720873⟩,
  ⟨3429038,3720834⟩,
  ⟨3428994,3720795⟩,
  ⟨3428951,3720756⟩,
  ⟨3428908,3720717⟩,
  ⟨3428865,3720679⟩,
  ⟨3428822,3720640⟩,
  ⟨3428779,3720601⟩,
  ⟨3428736,3720562⟩,
  ⟨3428693,3720523⟩,
  ⟨3428650,3720485⟩,
  ⟨3428607,3720446⟩,
  ⟨3428564,3720407⟩,
  ⟨3428521,3720368⟩,
  ⟨3428478,3720329⟩,
  ⟨3428435,3720291⟩,
  ⟨3428392,3720252⟩,
  ⟨3428349,3720213⟩
]

theorem screenA294200Block12992_13024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12992 screenA294200Boundary13024 screenA294200Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12992 screenA294200Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13024_13056 : List CellEndpoint := [
  ⟨3428306,3720174⟩,
  ⟨3428263,3720135⟩,
  ⟨3428220,3720097⟩,
  ⟨3428177,3720058⟩,
  ⟨3428134,3720019⟩,
  ⟨3428091,3719980⟩,
  ⟨3428048,3719942⟩,
  ⟨3428004,3719903⟩,
  ⟨3427961,3719864⟩,
  ⟨3427918,3719825⟩,
  ⟨3427875,3719787⟩,
  ⟨3427832,3719748⟩,
  ⟨3427789,3719709⟩,
  ⟨3427746,3719670⟩,
  ⟨3427703,3719632⟩,
  ⟨3427660,3719593⟩,
  ⟨3427617,3719554⟩,
  ⟨3427575,3719515⟩,
  ⟨3427532,3719477⟩,
  ⟨3427489,3719438⟩,
  ⟨3427446,3719399⟩,
  ⟨3427403,3719360⟩,
  ⟨3427360,3719322⟩,
  ⟨3427317,3719283⟩,
  ⟨3427274,3719244⟩,
  ⟨3427231,3719205⟩,
  ⟨3427188,3719167⟩,
  ⟨3427145,3719128⟩,
  ⟨3427102,3719089⟩,
  ⟨3427059,3719051⟩,
  ⟨3427016,3719012⟩,
  ⟨3426973,3718973⟩
]

theorem screenA294200Block13024_13056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13024 screenA294200Boundary13056 screenA294200Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13024 screenA294200Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13056_13088 : List CellEndpoint := [
  ⟨3426930,3718935⟩,
  ⟨3426887,3718896⟩,
  ⟨3426844,3718857⟩,
  ⟨3426801,3718818⟩,
  ⟨3426758,3718780⟩,
  ⟨3426715,3718741⟩,
  ⟨3426672,3718702⟩,
  ⟨3426629,3718664⟩,
  ⟨3426587,3718625⟩,
  ⟨3426544,3718586⟩,
  ⟨3426501,3718548⟩,
  ⟨3426458,3718509⟩,
  ⟨3426415,3718470⟩,
  ⟨3426372,3718432⟩,
  ⟨3426329,3718393⟩,
  ⟨3426286,3718354⟩,
  ⟨3426243,3718316⟩,
  ⟨3426200,3718277⟩,
  ⟨3426157,3718238⟩,
  ⟨3426114,3718200⟩,
  ⟨3426072,3718161⟩,
  ⟨3426029,3718122⟩,
  ⟨3425986,3718084⟩,
  ⟨3425943,3718045⟩,
  ⟨3425900,3718006⟩,
  ⟨3425857,3717968⟩,
  ⟨3425814,3717929⟩,
  ⟨3425771,3717891⟩,
  ⟨3425729,3717852⟩,
  ⟨3425686,3717813⟩,
  ⟨3425643,3717775⟩,
  ⟨3425600,3717736⟩
]

theorem screenA294200Block13056_13088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13056 screenA294200Boundary13088 screenA294200Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13056 screenA294200Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13088_13120 : List CellEndpoint := [
  ⟨3425557,3717697⟩,
  ⟨3425514,3717659⟩,
  ⟨3425471,3717620⟩,
  ⟨3425428,3717582⟩,
  ⟨3425386,3717543⟩,
  ⟨3425343,3717504⟩,
  ⟨3425300,3717466⟩,
  ⟨3425257,3717427⟩,
  ⟨3425214,3717389⟩,
  ⟨3425171,3717350⟩,
  ⟨3425129,3717311⟩,
  ⟨3425086,3717273⟩,
  ⟨3425043,3717234⟩,
  ⟨3425000,3717196⟩,
  ⟨3424957,3717157⟩,
  ⟨3424914,3717119⟩,
  ⟨3424872,3717080⟩,
  ⟨3424829,3717041⟩,
  ⟨3424786,3717003⟩,
  ⟨3424743,3716964⟩,
  ⟨3424700,3716926⟩,
  ⟨3424657,3716887⟩,
  ⟨3424615,3716849⟩,
  ⟨3424572,3716810⟩,
  ⟨3424529,3716771⟩,
  ⟨3424486,3716733⟩,
  ⟨3424443,3716694⟩,
  ⟨3424401,3716656⟩,
  ⟨3424358,3716617⟩,
  ⟨3424315,3716579⟩,
  ⟨3424272,3716540⟩,
  ⟨3424229,3716502⟩
]

theorem screenA294200Block13088_13120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13088 screenA294200Boundary13120 screenA294200Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13088 screenA294200Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13120_13152 : List CellEndpoint := [
  ⟨3424187,3716463⟩,
  ⟨3424144,3716425⟩,
  ⟨3424101,3716386⟩,
  ⟨3424058,3716348⟩,
  ⟨3424015,3716309⟩,
  ⟨3423973,3716270⟩,
  ⟨3423930,3716232⟩,
  ⟨3423887,3716193⟩,
  ⟨3423844,3716155⟩,
  ⟨3423802,3716116⟩,
  ⟨3423759,3716078⟩,
  ⟨3423716,3716039⟩,
  ⟨3423673,3716001⟩,
  ⟨3423631,3715962⟩,
  ⟨3423588,3715924⟩,
  ⟨3423545,3715885⟩,
  ⟨3423502,3715847⟩,
  ⟨3423460,3715808⟩,
  ⟨3423417,3715770⟩,
  ⟨3423374,3715731⟩,
  ⟨3423331,3715693⟩,
  ⟨3423289,3715654⟩,
  ⟨3423246,3715616⟩,
  ⟨3423203,3715578⟩,
  ⟨3423160,3715539⟩,
  ⟨3423118,3715501⟩,
  ⟨3423075,3715462⟩,
  ⟨3423032,3715424⟩,
  ⟨3422990,3715385⟩,
  ⟨3422947,3715347⟩,
  ⟨3422904,3715308⟩,
  ⟨3422861,3715270⟩
]

theorem screenA294200Block13120_13152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13120 screenA294200Boundary13152 screenA294200Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13120 screenA294200Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13152_13184 : List CellEndpoint := [
  ⟨3422819,3715231⟩,
  ⟨3422776,3715193⟩,
  ⟨3422733,3715154⟩,
  ⟨3422691,3715116⟩,
  ⟨3422648,3715078⟩,
  ⟨3422605,3715039⟩,
  ⟨3422563,3715001⟩,
  ⟨3422520,3714962⟩,
  ⟨3422477,3714924⟩,
  ⟨3422434,3714885⟩,
  ⟨3422392,3714847⟩,
  ⟨3422349,3714809⟩,
  ⟨3422306,3714770⟩,
  ⟨3422264,3714732⟩,
  ⟨3422221,3714693⟩,
  ⟨3422178,3714655⟩,
  ⟨3422136,3714616⟩,
  ⟨3422093,3714578⟩,
  ⟨3422050,3714540⟩,
  ⟨3422008,3714501⟩,
  ⟨3421965,3714463⟩,
  ⟨3421922,3714424⟩,
  ⟨3421880,3714386⟩,
  ⟨3421837,3714348⟩,
  ⟨3421794,3714309⟩,
  ⟨3421752,3714271⟩,
  ⟨3421709,3714233⟩,
  ⟨3421667,3714194⟩,
  ⟨3421624,3714156⟩,
  ⟨3421581,3714117⟩,
  ⟨3421539,3714079⟩,
  ⟨3421496,3714041⟩
]

theorem screenA294200Block13152_13184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13152 screenA294200Boundary13184 screenA294200Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13152 screenA294200Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13184_13216 : List CellEndpoint := [
  ⟨3421453,3714002⟩,
  ⟨3421411,3713964⟩,
  ⟨3421368,3713926⟩,
  ⟨3421326,3713887⟩,
  ⟨3421283,3713849⟩,
  ⟨3421240,3713810⟩,
  ⟨3421198,3713772⟩,
  ⟨3421155,3713734⟩,
  ⟨3421112,3713695⟩,
  ⟨3421070,3713657⟩,
  ⟨3421027,3713619⟩,
  ⟨3420985,3713580⟩,
  ⟨3420942,3713542⟩,
  ⟨3420899,3713504⟩,
  ⟨3420857,3713465⟩,
  ⟨3420814,3713427⟩,
  ⟨3420772,3713389⟩,
  ⟨3420729,3713350⟩,
  ⟨3420687,3713312⟩,
  ⟨3420644,3713274⟩,
  ⟨3420601,3713235⟩,
  ⟨3420559,3713197⟩,
  ⟨3420516,3713159⟩,
  ⟨3420474,3713120⟩,
  ⟨3420431,3713082⟩,
  ⟨3420388,3713044⟩,
  ⟨3420346,3713006⟩,
  ⟨3420303,3712967⟩,
  ⟨3420261,3712929⟩,
  ⟨3420218,3712891⟩,
  ⟨3420176,3712852⟩,
  ⟨3420133,3712814⟩
]

theorem screenA294200Block13184_13216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13184 screenA294200Boundary13216 screenA294200Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13184 screenA294200Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13216_13248 : List CellEndpoint := [
  ⟨3420091,3712776⟩,
  ⟨3420048,3712737⟩,
  ⟨3420006,3712699⟩,
  ⟨3419963,3712661⟩,
  ⟨3419920,3712623⟩,
  ⟨3419878,3712584⟩,
  ⟨3419835,3712546⟩,
  ⟨3419793,3712508⟩,
  ⟨3419750,3712470⟩,
  ⟨3419708,3712431⟩,
  ⟨3419665,3712393⟩,
  ⟨3419623,3712355⟩,
  ⟨3419580,3712317⟩,
  ⟨3419538,3712278⟩,
  ⟨3419495,3712240⟩,
  ⟨3419453,3712202⟩,
  ⟨3419410,3712164⟩,
  ⟨3419368,3712125⟩,
  ⟨3419325,3712087⟩,
  ⟨3419283,3712049⟩,
  ⟨3419240,3712011⟩,
  ⟨3419198,3711972⟩,
  ⟨3419155,3711934⟩,
  ⟨3419113,3711896⟩,
  ⟨3419070,3711858⟩,
  ⟨3419028,3711819⟩,
  ⟨3418985,3711781⟩,
  ⟨3418943,3711743⟩,
  ⟨3418900,3711705⟩,
  ⟨3418858,3711667⟩,
  ⟨3418815,3711628⟩,
  ⟨3418773,3711590⟩
]

theorem screenA294200Block13216_13248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13216 screenA294200Boundary13248 screenA294200Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13216 screenA294200Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13248_13280 : List CellEndpoint := [
  ⟨3418730,3711552⟩,
  ⟨3418688,3711514⟩,
  ⟨3418646,3711475⟩,
  ⟨3418603,3711437⟩,
  ⟨3418561,3711399⟩,
  ⟨3418518,3711361⟩,
  ⟨3418476,3711323⟩,
  ⟨3418433,3711285⟩,
  ⟨3418391,3711246⟩,
  ⟨3418348,3711208⟩,
  ⟨3418306,3711170⟩,
  ⟨3418264,3711132⟩,
  ⟨3418221,3711094⟩,
  ⟨3418179,3711055⟩,
  ⟨3418136,3711017⟩,
  ⟨3418094,3710979⟩,
  ⟨3418051,3710941⟩,
  ⟨3418009,3710903⟩,
  ⟨3417967,3710865⟩,
  ⟨3417924,3710826⟩,
  ⟨3417882,3710788⟩,
  ⟨3417839,3710750⟩,
  ⟨3417797,3710712⟩,
  ⟨3417754,3710674⟩,
  ⟨3417712,3710636⟩,
  ⟨3417670,3710598⟩,
  ⟨3417627,3710559⟩,
  ⟨3417585,3710521⟩,
  ⟨3417542,3710483⟩,
  ⟨3417500,3710445⟩,
  ⟨3417458,3710407⟩,
  ⟨3417415,3710369⟩
]

theorem screenA294200Block13248_13280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13248 screenA294200Boundary13280 screenA294200Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13248 screenA294200Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13280_13312 : List CellEndpoint := [
  ⟨3417373,3710331⟩,
  ⟨3417330,3710292⟩,
  ⟨3417288,3710254⟩,
  ⟨3417246,3710216⟩,
  ⟨3417203,3710178⟩,
  ⟨3417161,3710140⟩,
  ⟨3417119,3710102⟩,
  ⟨3417076,3710064⟩,
  ⟨3417034,3710026⟩,
  ⟨3416991,3709988⟩,
  ⟨3416949,3709949⟩,
  ⟨3416907,3709911⟩,
  ⟨3416864,3709873⟩,
  ⟨3416822,3709835⟩,
  ⟨3416780,3709797⟩,
  ⟨3416737,3709759⟩,
  ⟨3416695,3709721⟩,
  ⟨3416653,3709683⟩,
  ⟨3416610,3709645⟩,
  ⟨3416568,3709607⟩,
  ⟨3416526,3709569⟩,
  ⟨3416483,3709531⟩,
  ⟨3416441,3709492⟩,
  ⟨3416399,3709454⟩,
  ⟨3416356,3709416⟩,
  ⟨3416314,3709378⟩,
  ⟨3416272,3709340⟩,
  ⟨3416229,3709302⟩,
  ⟨3416187,3709264⟩,
  ⟨3416145,3709226⟩,
  ⟨3416102,3709188⟩,
  ⟨3416060,3709150⟩
]

theorem screenA294200Block13280_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13280 screenA294200Boundary13312 screenA294200Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13280 screenA294200Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12800_12864 : List CellEndpoint := screenA294200Rows12800_12832++screenA294200Rows12832_12864
theorem screenA294200Block12800_12864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12800 screenA294200Boundary12864 screenA294200Rows12800_12864 :=
  screenA294200Block12800_12832.append screenA294200Block12832_12864

def screenA294200Rows12864_12928 : List CellEndpoint := screenA294200Rows12864_12896++screenA294200Rows12896_12928
theorem screenA294200Block12864_12928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12864 screenA294200Boundary12928 screenA294200Rows12864_12928 :=
  screenA294200Block12864_12896.append screenA294200Block12896_12928

def screenA294200Rows12800_12928 : List CellEndpoint := screenA294200Rows12800_12864++screenA294200Rows12864_12928
theorem screenA294200Block12800_12928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12800 screenA294200Boundary12928 screenA294200Rows12800_12928 :=
  screenA294200Block12800_12864.append screenA294200Block12864_12928

def screenA294200Rows12928_12992 : List CellEndpoint := screenA294200Rows12928_12960++screenA294200Rows12960_12992
theorem screenA294200Block12928_12992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12928 screenA294200Boundary12992 screenA294200Rows12928_12992 :=
  screenA294200Block12928_12960.append screenA294200Block12960_12992

def screenA294200Rows12992_13056 : List CellEndpoint := screenA294200Rows12992_13024++screenA294200Rows13024_13056
theorem screenA294200Block12992_13056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12992 screenA294200Boundary13056 screenA294200Rows12992_13056 :=
  screenA294200Block12992_13024.append screenA294200Block13024_13056

def screenA294200Rows12928_13056 : List CellEndpoint := screenA294200Rows12928_12992++screenA294200Rows12992_13056
theorem screenA294200Block12928_13056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12928 screenA294200Boundary13056 screenA294200Rows12928_13056 :=
  screenA294200Block12928_12992.append screenA294200Block12992_13056

def screenA294200Rows12800_13056 : List CellEndpoint := screenA294200Rows12800_12928++screenA294200Rows12928_13056
theorem screenA294200Block12800_13056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12800 screenA294200Boundary13056 screenA294200Rows12800_13056 :=
  screenA294200Block12800_12928.append screenA294200Block12928_13056

def screenA294200Rows13056_13120 : List CellEndpoint := screenA294200Rows13056_13088++screenA294200Rows13088_13120
theorem screenA294200Block13056_13120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13056 screenA294200Boundary13120 screenA294200Rows13056_13120 :=
  screenA294200Block13056_13088.append screenA294200Block13088_13120

def screenA294200Rows13120_13184 : List CellEndpoint := screenA294200Rows13120_13152++screenA294200Rows13152_13184
theorem screenA294200Block13120_13184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13120 screenA294200Boundary13184 screenA294200Rows13120_13184 :=
  screenA294200Block13120_13152.append screenA294200Block13152_13184

def screenA294200Rows13056_13184 : List CellEndpoint := screenA294200Rows13056_13120++screenA294200Rows13120_13184
theorem screenA294200Block13056_13184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13056 screenA294200Boundary13184 screenA294200Rows13056_13184 :=
  screenA294200Block13056_13120.append screenA294200Block13120_13184

def screenA294200Rows13184_13248 : List CellEndpoint := screenA294200Rows13184_13216++screenA294200Rows13216_13248
theorem screenA294200Block13184_13248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13184 screenA294200Boundary13248 screenA294200Rows13184_13248 :=
  screenA294200Block13184_13216.append screenA294200Block13216_13248

def screenA294200Rows13248_13312 : List CellEndpoint := screenA294200Rows13248_13280++screenA294200Rows13280_13312
theorem screenA294200Block13248_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13248 screenA294200Boundary13312 screenA294200Rows13248_13312 :=
  screenA294200Block13248_13280.append screenA294200Block13280_13312

def screenA294200Rows13184_13312 : List CellEndpoint := screenA294200Rows13184_13248++screenA294200Rows13248_13312
theorem screenA294200Block13184_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13184 screenA294200Boundary13312 screenA294200Rows13184_13312 :=
  screenA294200Block13184_13248.append screenA294200Block13248_13312

def screenA294200Rows13056_13312 : List CellEndpoint := screenA294200Rows13056_13184++screenA294200Rows13184_13312
theorem screenA294200Block13056_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13056 screenA294200Boundary13312 screenA294200Rows13056_13312 :=
  screenA294200Block13056_13184.append screenA294200Block13184_13312

def screenA294200Rows12800_13312 : List CellEndpoint := screenA294200Rows12800_13056++screenA294200Rows13056_13312
theorem screenA294200Block12800_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12800 screenA294200Boundary13312 screenA294200Rows12800_13312 :=
  screenA294200Block12800_13056.append screenA294200Block13056_13312

end V8.RealModel.ScreenGrid
