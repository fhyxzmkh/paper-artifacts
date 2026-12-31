import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows09728_09760 : List CellEndpoint := [
  ⟨3613359,3890153⟩,
  ⟨3613305,3890103⟩,
  ⟨3613251,3890053⟩,
  ⟨3613197,3890003⟩,
  ⟨3613143,3889954⟩,
  ⟨3613089,3889904⟩,
  ⟨3613035,3889854⟩,
  ⟨3612981,3889804⟩,
  ⟨3612927,3889754⟩,
  ⟨3612873,3889704⟩,
  ⟨3612819,3889654⟩,
  ⟨3612765,3889605⟩,
  ⟨3612711,3889555⟩,
  ⟨3612657,3889505⟩,
  ⟨3612603,3889455⟩,
  ⟨3612549,3889405⟩,
  ⟨3612495,3889355⟩,
  ⟨3612441,3889306⟩,
  ⟨3612387,3889256⟩,
  ⟨3612333,3889206⟩,
  ⟨3612279,3889156⟩,
  ⟨3612225,3889106⟩,
  ⟨3612171,3889057⟩,
  ⟨3612117,3889007⟩,
  ⟨3612064,3888957⟩,
  ⟨3612010,3888907⟩,
  ⟨3611956,3888858⟩,
  ⟨3611902,3888808⟩,
  ⟨3611848,3888758⟩,
  ⟨3611794,3888708⟩,
  ⟨3611740,3888659⟩,
  ⟨3611686,3888609⟩
]

theorem screenA322300Block09728_09760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09728 screenA322300Boundary09760 screenA322300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9728 screenA322300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09760_09792 : List CellEndpoint := [
  ⟨3611632,3888559⟩,
  ⟨3611579,3888509⟩,
  ⟨3611525,3888460⟩,
  ⟨3611471,3888410⟩,
  ⟨3611417,3888360⟩,
  ⟨3611363,3888310⟩,
  ⟨3611309,3888261⟩,
  ⟨3611255,3888211⟩,
  ⟨3611202,3888161⟩,
  ⟨3611148,3888112⟩,
  ⟨3611094,3888062⟩,
  ⟨3611040,3888012⟩,
  ⟨3610986,3887962⟩,
  ⟨3610932,3887913⟩,
  ⟨3610879,3887863⟩,
  ⟨3610825,3887813⟩,
  ⟨3610771,3887764⟩,
  ⟨3610717,3887714⟩,
  ⟨3610663,3887664⟩,
  ⟨3610609,3887615⟩,
  ⟨3610556,3887565⟩,
  ⟨3610502,3887515⟩,
  ⟨3610448,3887466⟩,
  ⟨3610394,3887416⟩,
  ⟨3610340,3887366⟩,
  ⟨3610287,3887317⟩,
  ⟨3610233,3887267⟩,
  ⟨3610179,3887218⟩,
  ⟨3610125,3887168⟩,
  ⟨3610072,3887118⟩,
  ⟨3610018,3887069⟩,
  ⟨3609964,3887019⟩
]

theorem screenA322300Block09760_09792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09760 screenA322300Boundary09792 screenA322300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9760 screenA322300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09792_09824 : List CellEndpoint := [
  ⟨3609910,3886970⟩,
  ⟨3609857,3886920⟩,
  ⟨3609803,3886870⟩,
  ⟨3609749,3886821⟩,
  ⟨3609695,3886771⟩,
  ⟨3609642,3886722⟩,
  ⟨3609588,3886672⟩,
  ⟨3609534,3886622⟩,
  ⟨3609481,3886573⟩,
  ⟨3609427,3886523⟩,
  ⟨3609373,3886474⟩,
  ⟨3609319,3886424⟩,
  ⟨3609266,3886375⟩,
  ⟨3609212,3886325⟩,
  ⟨3609158,3886276⟩,
  ⟨3609105,3886226⟩,
  ⟨3609051,3886177⟩,
  ⟨3608997,3886127⟩,
  ⟨3608944,3886077⟩,
  ⟨3608890,3886028⟩,
  ⟨3608836,3885978⟩,
  ⟨3608783,3885929⟩,
  ⟨3608729,3885879⟩,
  ⟨3608675,3885830⟩,
  ⟨3608622,3885780⟩,
  ⟨3608568,3885731⟩,
  ⟨3608514,3885681⟩,
  ⟨3608461,3885632⟩,
  ⟨3608407,3885583⟩,
  ⟨3608354,3885533⟩,
  ⟨3608300,3885484⟩,
  ⟨3608246,3885434⟩
]

theorem screenA322300Block09792_09824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09792 screenA322300Boundary09824 screenA322300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9792 screenA322300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09824_09856 : List CellEndpoint := [
  ⟨3608193,3885385⟩,
  ⟨3608139,3885335⟩,
  ⟨3608086,3885286⟩,
  ⟨3608032,3885236⟩,
  ⟨3607978,3885187⟩,
  ⟨3607925,3885137⟩,
  ⟨3607871,3885088⟩,
  ⟨3607818,3885039⟩,
  ⟨3607764,3884989⟩,
  ⟨3607711,3884940⟩,
  ⟨3607657,3884890⟩,
  ⟨3607604,3884841⟩,
  ⟨3607550,3884791⟩,
  ⟨3607496,3884742⟩,
  ⟨3607443,3884693⟩,
  ⟨3607389,3884643⟩,
  ⟨3607336,3884594⟩,
  ⟨3607282,3884545⟩,
  ⟨3607229,3884495⟩,
  ⟨3607175,3884446⟩,
  ⟨3607122,3884396⟩,
  ⟨3607068,3884347⟩,
  ⟨3607015,3884298⟩,
  ⟨3606961,3884248⟩,
  ⟨3606908,3884199⟩,
  ⟨3606854,3884150⟩,
  ⟨3606801,3884100⟩,
  ⟨3606747,3884051⟩,
  ⟨3606694,3884002⟩,
  ⟨3606640,3883952⟩,
  ⟨3606587,3883903⟩,
  ⟨3606534,3883854⟩
]

theorem screenA322300Block09824_09856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09824 screenA322300Boundary09856 screenA322300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9824 screenA322300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09856_09888 : List CellEndpoint := [
  ⟨3606480,3883804⟩,
  ⟨3606427,3883755⟩,
  ⟨3606373,3883706⟩,
  ⟨3606320,3883656⟩,
  ⟨3606266,3883607⟩,
  ⟨3606213,3883558⟩,
  ⟨3606159,3883509⟩,
  ⟨3606106,3883459⟩,
  ⟨3606053,3883410⟩,
  ⟨3605999,3883361⟩,
  ⟨3605946,3883311⟩,
  ⟨3605892,3883262⟩,
  ⟨3605839,3883213⟩,
  ⟨3605786,3883164⟩,
  ⟨3605732,3883114⟩,
  ⟨3605679,3883065⟩,
  ⟨3605625,3883016⟩,
  ⟨3605572,3882967⟩,
  ⟨3605519,3882917⟩,
  ⟨3605465,3882868⟩,
  ⟨3605412,3882819⟩,
  ⟨3605359,3882770⟩,
  ⟨3605305,3882721⟩,
  ⟨3605252,3882671⟩,
  ⟨3605199,3882622⟩,
  ⟨3605145,3882573⟩,
  ⟨3605092,3882524⟩,
  ⟨3605039,3882474⟩,
  ⟨3604985,3882425⟩,
  ⟨3604932,3882376⟩,
  ⟨3604879,3882327⟩,
  ⟨3604825,3882278⟩
]

theorem screenA322300Block09856_09888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09856 screenA322300Boundary09888 screenA322300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9856 screenA322300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09888_09920 : List CellEndpoint := [
  ⟨3604772,3882229⟩,
  ⟨3604719,3882179⟩,
  ⟨3604665,3882130⟩,
  ⟨3604612,3882081⟩,
  ⟨3604559,3882032⟩,
  ⟨3604505,3881983⟩,
  ⟨3604452,3881934⟩,
  ⟨3604399,3881884⟩,
  ⟨3604345,3881835⟩,
  ⟨3604292,3881786⟩,
  ⟨3604239,3881737⟩,
  ⟨3604186,3881688⟩,
  ⟨3604132,3881639⟩,
  ⟨3604079,3881590⟩,
  ⟨3604026,3881541⟩,
  ⟨3603973,3881492⟩,
  ⟨3603919,3881442⟩,
  ⟨3603866,3881393⟩,
  ⟨3603813,3881344⟩,
  ⟨3603760,3881295⟩,
  ⟨3603706,3881246⟩,
  ⟨3603653,3881197⟩,
  ⟨3603600,3881148⟩,
  ⟨3603547,3881099⟩,
  ⟨3603493,3881050⟩,
  ⟨3603440,3881001⟩,
  ⟨3603387,3880952⟩,
  ⟨3603334,3880903⟩,
  ⟨3603281,3880854⟩,
  ⟨3603227,3880804⟩,
  ⟨3603174,3880755⟩,
  ⟨3603121,3880706⟩
]

theorem screenA322300Block09888_09920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09888 screenA322300Boundary09920 screenA322300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9888 screenA322300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09920_09952 : List CellEndpoint := [
  ⟨3603068,3880657⟩,
  ⟨3603015,3880608⟩,
  ⟨3602962,3880559⟩,
  ⟨3602908,3880510⟩,
  ⟨3602855,3880461⟩,
  ⟨3602802,3880412⟩,
  ⟨3602749,3880363⟩,
  ⟨3602696,3880314⟩,
  ⟨3602643,3880265⟩,
  ⟨3602589,3880216⟩,
  ⟨3602536,3880167⟩,
  ⟨3602483,3880118⟩,
  ⟨3602430,3880069⟩,
  ⟨3602377,3880020⟩,
  ⟨3602324,3879971⟩,
  ⟨3602271,3879922⟩,
  ⟨3602218,3879873⟩,
  ⟨3602164,3879824⟩,
  ⟨3602111,3879776⟩,
  ⟨3602058,3879727⟩,
  ⟨3602005,3879678⟩,
  ⟨3601952,3879629⟩,
  ⟨3601899,3879580⟩,
  ⟨3601846,3879531⟩,
  ⟨3601793,3879482⟩,
  ⟨3601740,3879433⟩,
  ⟨3601687,3879384⟩,
  ⟨3601634,3879335⟩,
  ⟨3601581,3879286⟩,
  ⟨3601528,3879237⟩,
  ⟨3601475,3879188⟩,
  ⟨3601421,3879139⟩
]

theorem screenA322300Block09920_09952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09920 screenA322300Boundary09952 screenA322300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9920 screenA322300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09952_09984 : List CellEndpoint := [
  ⟨3601368,3879091⟩,
  ⟨3601315,3879042⟩,
  ⟨3601262,3878993⟩,
  ⟨3601209,3878944⟩,
  ⟨3601156,3878895⟩,
  ⟨3601103,3878846⟩,
  ⟨3601050,3878797⟩,
  ⟨3600997,3878748⟩,
  ⟨3600944,3878700⟩,
  ⟨3600891,3878651⟩,
  ⟨3600838,3878602⟩,
  ⟨3600785,3878553⟩,
  ⟨3600732,3878504⟩,
  ⟨3600679,3878455⟩,
  ⟨3600626,3878407⟩,
  ⟨3600573,3878358⟩,
  ⟨3600520,3878309⟩,
  ⟨3600467,3878260⟩,
  ⟨3600415,3878211⟩,
  ⟨3600362,3878162⟩,
  ⟨3600309,3878114⟩,
  ⟨3600256,3878065⟩,
  ⟨3600203,3878016⟩,
  ⟨3600150,3877967⟩,
  ⟨3600097,3877918⟩,
  ⟨3600044,3877870⟩,
  ⟨3599991,3877821⟩,
  ⟨3599938,3877772⟩,
  ⟨3599885,3877723⟩,
  ⟨3599832,3877675⟩,
  ⟨3599779,3877626⟩,
  ⟨3599727,3877577⟩
]

theorem screenA322300Block09952_09984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09952 screenA322300Boundary09984 screenA322300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9952 screenA322300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09984_10016 : List CellEndpoint := [
  ⟨3599674,3877528⟩,
  ⟨3599621,3877480⟩,
  ⟨3599568,3877431⟩,
  ⟨3599515,3877382⟩,
  ⟨3599462,3877333⟩,
  ⟨3599409,3877285⟩,
  ⟨3599356,3877236⟩,
  ⟨3599304,3877187⟩,
  ⟨3599251,3877138⟩,
  ⟨3599198,3877090⟩,
  ⟨3599145,3877041⟩,
  ⟨3599092,3876992⟩,
  ⟨3599039,3876944⟩,
  ⟨3598986,3876895⟩,
  ⟨3598934,3876846⟩,
  ⟨3598881,3876798⟩,
  ⟨3598828,3876749⟩,
  ⟨3598775,3876700⟩,
  ⟨3598722,3876651⟩,
  ⟨3598669,3876603⟩,
  ⟨3598617,3876554⟩,
  ⟨3598564,3876505⟩,
  ⟨3598511,3876457⟩,
  ⟨3598458,3876408⟩,
  ⟨3598405,3876360⟩,
  ⟨3598353,3876311⟩,
  ⟨3598300,3876262⟩,
  ⟨3598247,3876214⟩,
  ⟨3598194,3876165⟩,
  ⟨3598141,3876116⟩,
  ⟨3598089,3876068⟩,
  ⟨3598036,3876019⟩
]

theorem screenA322300Block09984_10016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09984 screenA322300Boundary10016 screenA322300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9984 screenA322300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10016_10048 : List CellEndpoint := [
  ⟨3597983,3875970⟩,
  ⟨3597930,3875922⟩,
  ⟨3597878,3875873⟩,
  ⟨3597825,3875825⟩,
  ⟨3597772,3875776⟩,
  ⟨3597719,3875727⟩,
  ⟨3597667,3875679⟩,
  ⟨3597614,3875630⟩,
  ⟨3597561,3875582⟩,
  ⟨3597508,3875533⟩,
  ⟨3597456,3875485⟩,
  ⟨3597403,3875436⟩,
  ⟨3597350,3875387⟩,
  ⟨3597298,3875339⟩,
  ⟨3597245,3875290⟩,
  ⟨3597192,3875242⟩,
  ⟨3597139,3875193⟩,
  ⟨3597087,3875145⟩,
  ⟨3597034,3875096⟩,
  ⟨3596981,3875048⟩,
  ⟨3596929,3874999⟩,
  ⟨3596876,3874951⟩,
  ⟨3596823,3874902⟩,
  ⟨3596771,3874854⟩,
  ⟨3596718,3874805⟩,
  ⟨3596665,3874756⟩,
  ⟨3596613,3874708⟩,
  ⟨3596560,3874659⟩,
  ⟨3596507,3874611⟩,
  ⟨3596455,3874562⟩,
  ⟨3596402,3874514⟩,
  ⟨3596349,3874466⟩
]

theorem screenA322300Block10016_10048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10016 screenA322300Boundary10048 screenA322300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10016 screenA322300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10048_10080 : List CellEndpoint := [
  ⟨3596297,3874417⟩,
  ⟨3596244,3874369⟩,
  ⟨3596192,3874320⟩,
  ⟨3596139,3874272⟩,
  ⟨3596086,3874223⟩,
  ⟨3596034,3874175⟩,
  ⟨3595981,3874126⟩,
  ⟨3595929,3874078⟩,
  ⟨3595876,3874029⟩,
  ⟨3595823,3873981⟩,
  ⟨3595771,3873932⟩,
  ⟨3595718,3873884⟩,
  ⟨3595666,3873836⟩,
  ⟨3595613,3873787⟩,
  ⟨3595560,3873739⟩,
  ⟨3595508,3873690⟩,
  ⟨3595455,3873642⟩,
  ⟨3595403,3873594⟩,
  ⟨3595350,3873545⟩,
  ⟨3595298,3873497⟩,
  ⟨3595245,3873448⟩,
  ⟨3595193,3873400⟩,
  ⟨3595140,3873352⟩,
  ⟨3595088,3873303⟩,
  ⟨3595035,3873255⟩,
  ⟨3594982,3873206⟩,
  ⟨3594930,3873158⟩,
  ⟨3594877,3873110⟩,
  ⟨3594825,3873061⟩,
  ⟨3594772,3873013⟩,
  ⟨3594720,3872965⟩,
  ⟨3594667,3872916⟩
]

theorem screenA322300Block10048_10080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10048 screenA322300Boundary10080 screenA322300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10048 screenA322300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10080_10112 : List CellEndpoint := [
  ⟨3594615,3872868⟩,
  ⟨3594562,3872820⟩,
  ⟨3594510,3872771⟩,
  ⟨3594458,3872723⟩,
  ⟨3594405,3872675⟩,
  ⟨3594353,3872626⟩,
  ⟨3594300,3872578⟩,
  ⟨3594248,3872530⟩,
  ⟨3594195,3872481⟩,
  ⟨3594143,3872433⟩,
  ⟨3594090,3872385⟩,
  ⟨3594038,3872337⟩,
  ⟨3593985,3872288⟩,
  ⟨3593933,3872240⟩,
  ⟨3593881,3872192⟩,
  ⟨3593828,3872143⟩,
  ⟨3593776,3872095⟩,
  ⟨3593723,3872047⟩,
  ⟨3593671,3871999⟩,
  ⟨3593618,3871950⟩,
  ⟨3593566,3871902⟩,
  ⟨3593514,3871854⟩,
  ⟨3593461,3871806⟩,
  ⟨3593409,3871757⟩,
  ⟨3593356,3871709⟩,
  ⟨3593304,3871661⟩,
  ⟨3593252,3871613⟩,
  ⟨3593199,3871564⟩,
  ⟨3593147,3871516⟩,
  ⟨3593095,3871468⟩,
  ⟨3593042,3871420⟩,
  ⟨3592990,3871372⟩
]

theorem screenA322300Block10080_10112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10080 screenA322300Boundary10112 screenA322300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10080 screenA322300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10112_10144 : List CellEndpoint := [
  ⟨3592937,3871323⟩,
  ⟨3592885,3871275⟩,
  ⟨3592833,3871227⟩,
  ⟨3592780,3871179⟩,
  ⟨3592728,3871131⟩,
  ⟨3592676,3871082⟩,
  ⟨3592623,3871034⟩,
  ⟨3592571,3870986⟩,
  ⟨3592519,3870938⟩,
  ⟨3592466,3870890⟩,
  ⟨3592414,3870841⟩,
  ⟨3592362,3870793⟩,
  ⟨3592310,3870745⟩,
  ⟨3592257,3870697⟩,
  ⟨3592205,3870649⟩,
  ⟨3592153,3870601⟩,
  ⟨3592100,3870553⟩,
  ⟨3592048,3870504⟩,
  ⟨3591996,3870456⟩,
  ⟨3591943,3870408⟩,
  ⟨3591891,3870360⟩,
  ⟨3591839,3870312⟩,
  ⟨3591787,3870264⟩,
  ⟨3591734,3870216⟩,
  ⟨3591682,3870168⟩,
  ⟨3591630,3870120⟩,
  ⟨3591578,3870071⟩,
  ⟨3591525,3870023⟩,
  ⟨3591473,3869975⟩,
  ⟨3591421,3869927⟩,
  ⟨3591369,3869879⟩,
  ⟨3591316,3869831⟩
]

theorem screenA322300Block10112_10144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10112 screenA322300Boundary10144 screenA322300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10112 screenA322300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10144_10176 : List CellEndpoint := [
  ⟨3591264,3869783⟩,
  ⟨3591212,3869735⟩,
  ⟨3591160,3869687⟩,
  ⟨3591108,3869639⟩,
  ⟨3591055,3869591⟩,
  ⟨3591003,3869543⟩,
  ⟨3590951,3869495⟩,
  ⟨3590899,3869447⟩,
  ⟨3590847,3869399⟩,
  ⟨3590794,3869350⟩,
  ⟨3590742,3869302⟩,
  ⟨3590690,3869254⟩,
  ⟨3590638,3869206⟩,
  ⟨3590586,3869158⟩,
  ⟨3590533,3869110⟩,
  ⟨3590481,3869062⟩,
  ⟨3590429,3869014⟩,
  ⟨3590377,3868966⟩,
  ⟨3590325,3868918⟩,
  ⟨3590273,3868870⟩,
  ⟨3590221,3868822⟩,
  ⟨3590168,3868774⟩,
  ⟨3590116,3868726⟩,
  ⟨3590064,3868678⟩,
  ⟨3590012,3868630⟩,
  ⟨3589960,3868583⟩,
  ⟨3589908,3868535⟩,
  ⟨3589856,3868487⟩,
  ⟨3589804,3868439⟩,
  ⟨3589752,3868391⟩,
  ⟨3589699,3868343⟩,
  ⟨3589647,3868295⟩
]

theorem screenA322300Block10144_10176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10144 screenA322300Boundary10176 screenA322300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10144 screenA322300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10176_10208 : List CellEndpoint := [
  ⟨3589595,3868247⟩,
  ⟨3589543,3868199⟩,
  ⟨3589491,3868151⟩,
  ⟨3589439,3868103⟩,
  ⟨3589387,3868055⟩,
  ⟨3589335,3868007⟩,
  ⟨3589283,3867959⟩,
  ⟨3589231,3867911⟩,
  ⟨3589179,3867864⟩,
  ⟨3589127,3867816⟩,
  ⟨3589075,3867768⟩,
  ⟨3589023,3867720⟩,
  ⟨3588971,3867672⟩,
  ⟨3588919,3867624⟩,
  ⟨3588866,3867576⟩,
  ⟨3588814,3867528⟩,
  ⟨3588762,3867480⟩,
  ⟨3588710,3867433⟩,
  ⟨3588658,3867385⟩,
  ⟨3588606,3867337⟩,
  ⟨3588554,3867289⟩,
  ⟨3588502,3867241⟩,
  ⟨3588450,3867193⟩,
  ⟨3588398,3867145⟩,
  ⟨3588346,3867098⟩,
  ⟨3588294,3867050⟩,
  ⟨3588242,3867002⟩,
  ⟨3588190,3866954⟩,
  ⟨3588138,3866906⟩,
  ⟨3588086,3866859⟩,
  ⟨3588035,3866811⟩,
  ⟨3587983,3866763⟩
]

theorem screenA322300Block10176_10208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10176 screenA322300Boundary10208 screenA322300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10176 screenA322300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10208_10240 : List CellEndpoint := [
  ⟨3587931,3866715⟩,
  ⟨3587879,3866667⟩,
  ⟨3587827,3866619⟩,
  ⟨3587775,3866572⟩,
  ⟨3587723,3866524⟩,
  ⟨3587671,3866476⟩,
  ⟨3587619,3866428⟩,
  ⟨3587567,3866381⟩,
  ⟨3587515,3866333⟩,
  ⟨3587463,3866285⟩,
  ⟨3587411,3866237⟩,
  ⟨3587359,3866190⟩,
  ⟨3587307,3866142⟩,
  ⟨3587255,3866094⟩,
  ⟨3587204,3866046⟩,
  ⟨3587152,3865999⟩,
  ⟨3587100,3865951⟩,
  ⟨3587048,3865903⟩,
  ⟨3586996,3865855⟩,
  ⟨3586944,3865808⟩,
  ⟨3586892,3865760⟩,
  ⟨3586840,3865712⟩,
  ⟨3586788,3865664⟩,
  ⟨3586737,3865617⟩,
  ⟨3586685,3865569⟩,
  ⟨3586633,3865521⟩,
  ⟨3586581,3865474⟩,
  ⟨3586529,3865426⟩,
  ⟨3586477,3865378⟩,
  ⟨3586425,3865331⟩,
  ⟨3586374,3865283⟩,
  ⟨3586322,3865235⟩
]

theorem screenA322300Block10208_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10208 screenA322300Boundary10240 screenA322300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10208 screenA322300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09728_09792 : List CellEndpoint := screenA322300Rows09728_09760++screenA322300Rows09760_09792
theorem screenA322300Block09728_09792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09728 screenA322300Boundary09792 screenA322300Rows09728_09792 :=
  screenA322300Block09728_09760.append screenA322300Block09760_09792

def screenA322300Rows09792_09856 : List CellEndpoint := screenA322300Rows09792_09824++screenA322300Rows09824_09856
theorem screenA322300Block09792_09856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09792 screenA322300Boundary09856 screenA322300Rows09792_09856 :=
  screenA322300Block09792_09824.append screenA322300Block09824_09856

def screenA322300Rows09728_09856 : List CellEndpoint := screenA322300Rows09728_09792++screenA322300Rows09792_09856
theorem screenA322300Block09728_09856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09728 screenA322300Boundary09856 screenA322300Rows09728_09856 :=
  screenA322300Block09728_09792.append screenA322300Block09792_09856

def screenA322300Rows09856_09920 : List CellEndpoint := screenA322300Rows09856_09888++screenA322300Rows09888_09920
theorem screenA322300Block09856_09920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09856 screenA322300Boundary09920 screenA322300Rows09856_09920 :=
  screenA322300Block09856_09888.append screenA322300Block09888_09920

def screenA322300Rows09920_09984 : List CellEndpoint := screenA322300Rows09920_09952++screenA322300Rows09952_09984
theorem screenA322300Block09920_09984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09920 screenA322300Boundary09984 screenA322300Rows09920_09984 :=
  screenA322300Block09920_09952.append screenA322300Block09952_09984

def screenA322300Rows09856_09984 : List CellEndpoint := screenA322300Rows09856_09920++screenA322300Rows09920_09984
theorem screenA322300Block09856_09984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09856 screenA322300Boundary09984 screenA322300Rows09856_09984 :=
  screenA322300Block09856_09920.append screenA322300Block09920_09984

def screenA322300Rows09728_09984 : List CellEndpoint := screenA322300Rows09728_09856++screenA322300Rows09856_09984
theorem screenA322300Block09728_09984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09728 screenA322300Boundary09984 screenA322300Rows09728_09984 :=
  screenA322300Block09728_09856.append screenA322300Block09856_09984

def screenA322300Rows09984_10048 : List CellEndpoint := screenA322300Rows09984_10016++screenA322300Rows10016_10048
theorem screenA322300Block09984_10048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09984 screenA322300Boundary10048 screenA322300Rows09984_10048 :=
  screenA322300Block09984_10016.append screenA322300Block10016_10048

def screenA322300Rows10048_10112 : List CellEndpoint := screenA322300Rows10048_10080++screenA322300Rows10080_10112
theorem screenA322300Block10048_10112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10048 screenA322300Boundary10112 screenA322300Rows10048_10112 :=
  screenA322300Block10048_10080.append screenA322300Block10080_10112

def screenA322300Rows09984_10112 : List CellEndpoint := screenA322300Rows09984_10048++screenA322300Rows10048_10112
theorem screenA322300Block09984_10112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09984 screenA322300Boundary10112 screenA322300Rows09984_10112 :=
  screenA322300Block09984_10048.append screenA322300Block10048_10112

def screenA322300Rows10112_10176 : List CellEndpoint := screenA322300Rows10112_10144++screenA322300Rows10144_10176
theorem screenA322300Block10112_10176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10112 screenA322300Boundary10176 screenA322300Rows10112_10176 :=
  screenA322300Block10112_10144.append screenA322300Block10144_10176

def screenA322300Rows10176_10240 : List CellEndpoint := screenA322300Rows10176_10208++screenA322300Rows10208_10240
theorem screenA322300Block10176_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10176 screenA322300Boundary10240 screenA322300Rows10176_10240 :=
  screenA322300Block10176_10208.append screenA322300Block10208_10240

def screenA322300Rows10112_10240 : List CellEndpoint := screenA322300Rows10112_10176++screenA322300Rows10176_10240
theorem screenA322300Block10112_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10112 screenA322300Boundary10240 screenA322300Rows10112_10240 :=
  screenA322300Block10112_10176.append screenA322300Block10176_10240

def screenA322300Rows09984_10240 : List CellEndpoint := screenA322300Rows09984_10112++screenA322300Rows10112_10240
theorem screenA322300Block09984_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09984 screenA322300Boundary10240 screenA322300Rows09984_10240 :=
  screenA322300Block09984_10112.append screenA322300Block10112_10240

def screenA322300Rows09728_10240 : List CellEndpoint := screenA322300Rows09728_09984++screenA322300Rows09984_10240
theorem screenA322300Block09728_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09728 screenA322300Boundary10240 screenA322300Rows09728_10240 :=
  screenA322300Block09728_09984.append screenA322300Block09984_10240

end V8.RealModel.ScreenGrid
