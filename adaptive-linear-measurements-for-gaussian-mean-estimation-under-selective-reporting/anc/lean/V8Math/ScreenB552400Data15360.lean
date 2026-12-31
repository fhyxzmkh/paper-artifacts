import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows15360_15392 : List CellEndpoint := [
  ⟨3516684,3806577⟩,
  ⟨3516647,3806544⟩,
  ⟨3516611,3806512⟩,
  ⟨3516575,3806480⟩,
  ⟨3516538,3806448⟩,
  ⟨3516502,3806415⟩,
  ⟨3516466,3806383⟩,
  ⟨3516430,3806351⟩,
  ⟨3516393,3806319⟩,
  ⟨3516357,3806287⟩,
  ⟨3516321,3806254⟩,
  ⟨3516285,3806222⟩,
  ⟨3516248,3806190⟩,
  ⟨3516212,3806158⟩,
  ⟨3516176,3806126⟩,
  ⟨3516140,3806093⟩,
  ⟨3516103,3806061⟩,
  ⟨3516067,3806029⟩,
  ⟨3516031,3805997⟩,
  ⟨3515995,3805965⟩,
  ⟨3515958,3805933⟩,
  ⟨3515922,3805900⟩,
  ⟨3515886,3805868⟩,
  ⟨3515850,3805836⟩,
  ⟨3515813,3805804⟩,
  ⟨3515777,3805772⟩,
  ⟨3515741,3805740⟩,
  ⟨3515705,3805707⟩,
  ⟨3515668,3805675⟩,
  ⟨3515632,3805643⟩,
  ⟨3515596,3805611⟩,
  ⟨3515560,3805579⟩
]

theorem screenB552400Block15360_15392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary15392 screenB552400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15360 screenB552400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15392_15424 : List CellEndpoint := [
  ⟨3515523,3805547⟩,
  ⟨3515487,3805514⟩,
  ⟨3515451,3805482⟩,
  ⟨3515415,3805450⟩,
  ⟨3515379,3805418⟩,
  ⟨3515342,3805386⟩,
  ⟨3515306,3805354⟩,
  ⟨3515270,3805321⟩,
  ⟨3515234,3805289⟩,
  ⟨3515197,3805257⟩,
  ⟨3515161,3805225⟩,
  ⟨3515125,3805193⟩,
  ⟨3515089,3805161⟩,
  ⟨3515053,3805129⟩,
  ⟨3515016,3805096⟩,
  ⟨3514980,3805064⟩,
  ⟨3514944,3805032⟩,
  ⟨3514908,3805000⟩,
  ⟨3514872,3804968⟩,
  ⟨3514835,3804936⟩,
  ⟨3514799,3804904⟩,
  ⟨3514763,3804872⟩,
  ⟨3514727,3804839⟩,
  ⟨3514691,3804807⟩,
  ⟨3514655,3804775⟩,
  ⟨3514618,3804743⟩,
  ⟨3514582,3804711⟩,
  ⟨3514546,3804679⟩,
  ⟨3514510,3804647⟩,
  ⟨3514474,3804615⟩,
  ⟨3514437,3804583⟩,
  ⟨3514401,3804551⟩
]

theorem screenB552400Block15392_15424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15392 screenB552400Boundary15424 screenB552400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15392 screenB552400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15424_15456 : List CellEndpoint := [
  ⟨3514365,3804518⟩,
  ⟨3514329,3804486⟩,
  ⟨3514293,3804454⟩,
  ⟨3514257,3804422⟩,
  ⟨3514220,3804390⟩,
  ⟨3514184,3804358⟩,
  ⟨3514148,3804326⟩,
  ⟨3514112,3804294⟩,
  ⟨3514076,3804262⟩,
  ⟨3514040,3804230⟩,
  ⟨3514004,3804198⟩,
  ⟨3513967,3804165⟩,
  ⟨3513931,3804133⟩,
  ⟨3513895,3804101⟩,
  ⟨3513859,3804069⟩,
  ⟨3513823,3804037⟩,
  ⟨3513787,3804005⟩,
  ⟨3513751,3803973⟩,
  ⟨3513714,3803941⟩,
  ⟨3513678,3803909⟩,
  ⟨3513642,3803877⟩,
  ⟨3513606,3803845⟩,
  ⟨3513570,3803813⟩,
  ⟨3513534,3803781⟩,
  ⟨3513498,3803749⟩,
  ⟨3513462,3803717⟩,
  ⟨3513425,3803684⟩,
  ⟨3513389,3803652⟩,
  ⟨3513353,3803620⟩,
  ⟨3513317,3803588⟩,
  ⟨3513281,3803556⟩,
  ⟨3513245,3803524⟩
]

theorem screenB552400Block15424_15456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15424 screenB552400Boundary15456 screenB552400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15424 screenB552400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15456_15488 : List CellEndpoint := [
  ⟨3513209,3803492⟩,
  ⟨3513173,3803460⟩,
  ⟨3513136,3803428⟩,
  ⟨3513100,3803396⟩,
  ⟨3513064,3803364⟩,
  ⟨3513028,3803332⟩,
  ⟨3512992,3803300⟩,
  ⟨3512956,3803268⟩,
  ⟨3512920,3803236⟩,
  ⟨3512884,3803204⟩,
  ⟨3512848,3803172⟩,
  ⟨3512812,3803140⟩,
  ⟨3512776,3803108⟩,
  ⟨3512739,3803076⟩,
  ⟨3512703,3803044⟩,
  ⟨3512667,3803012⟩,
  ⟨3512631,3802980⟩,
  ⟨3512595,3802948⟩,
  ⟨3512559,3802916⟩,
  ⟨3512523,3802884⟩,
  ⟨3512487,3802852⟩,
  ⟨3512451,3802820⟩,
  ⟨3512415,3802788⟩,
  ⟨3512379,3802756⟩,
  ⟨3512343,3802724⟩,
  ⟨3512307,3802692⟩,
  ⟨3512271,3802660⟩,
  ⟨3512235,3802628⟩,
  ⟨3512198,3802596⟩,
  ⟨3512162,3802564⟩,
  ⟨3512126,3802532⟩,
  ⟨3512090,3802500⟩
]

theorem screenB552400Block15456_15488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15456 screenB552400Boundary15488 screenB552400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15456 screenB552400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15488_15520 : List CellEndpoint := [
  ⟨3512054,3802468⟩,
  ⟨3512018,3802436⟩,
  ⟨3511982,3802404⟩,
  ⟨3511946,3802372⟩,
  ⟨3511910,3802340⟩,
  ⟨3511874,3802308⟩,
  ⟨3511838,3802276⟩,
  ⟨3511802,3802244⟩,
  ⟨3511766,3802212⟩,
  ⟨3511730,3802180⟩,
  ⟨3511694,3802148⟩,
  ⟨3511658,3802116⟩,
  ⟨3511622,3802084⟩,
  ⟨3511586,3802052⟩,
  ⟨3511550,3802020⟩,
  ⟨3511514,3801988⟩,
  ⟨3511478,3801956⟩,
  ⟨3511442,3801924⟩,
  ⟨3511406,3801892⟩,
  ⟨3511370,3801860⟩,
  ⟨3511334,3801829⟩,
  ⟨3511298,3801797⟩,
  ⟨3511262,3801765⟩,
  ⟨3511226,3801733⟩,
  ⟨3511190,3801701⟩,
  ⟨3511154,3801669⟩,
  ⟨3511118,3801637⟩,
  ⟨3511082,3801605⟩,
  ⟨3511046,3801573⟩,
  ⟨3511010,3801541⟩,
  ⟨3510974,3801509⟩,
  ⟨3510938,3801477⟩
]

theorem screenB552400Block15488_15520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15488 screenB552400Boundary15520 screenB552400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15488 screenB552400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15520_15552 : List CellEndpoint := [
  ⟨3510902,3801445⟩,
  ⟨3510866,3801413⟩,
  ⟨3510830,3801381⟩,
  ⟨3510794,3801350⟩,
  ⟨3510758,3801318⟩,
  ⟨3510722,3801286⟩,
  ⟨3510686,3801254⟩,
  ⟨3510650,3801222⟩,
  ⟨3510614,3801190⟩,
  ⟨3510578,3801158⟩,
  ⟨3510542,3801126⟩,
  ⟨3510506,3801094⟩,
  ⟨3510470,3801062⟩,
  ⟨3510434,3801030⟩,
  ⟨3510398,3800999⟩,
  ⟨3510362,3800967⟩,
  ⟨3510326,3800935⟩,
  ⟨3510290,3800903⟩,
  ⟨3510254,3800871⟩,
  ⟨3510218,3800839⟩,
  ⟨3510182,3800807⟩,
  ⟨3510146,3800775⟩,
  ⟨3510110,3800743⟩,
  ⟨3510074,3800712⟩,
  ⟨3510038,3800680⟩,
  ⟨3510002,3800648⟩,
  ⟨3509966,3800616⟩,
  ⟨3509930,3800584⟩,
  ⟨3509894,3800552⟩,
  ⟨3509858,3800520⟩,
  ⟨3509822,3800488⟩,
  ⟨3509786,3800457⟩
]

theorem screenB552400Block15520_15552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15520 screenB552400Boundary15552 screenB552400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15520 screenB552400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15552_15584 : List CellEndpoint := [
  ⟨3509751,3800425⟩,
  ⟨3509715,3800393⟩,
  ⟨3509679,3800361⟩,
  ⟨3509643,3800329⟩,
  ⟨3509607,3800297⟩,
  ⟨3509571,3800265⟩,
  ⟨3509535,3800234⟩,
  ⟨3509499,3800202⟩,
  ⟨3509463,3800170⟩,
  ⟨3509427,3800138⟩,
  ⟨3509391,3800106⟩,
  ⟨3509355,3800074⟩,
  ⟨3509319,3800042⟩,
  ⟨3509283,3800011⟩,
  ⟨3509248,3799979⟩,
  ⟨3509212,3799947⟩,
  ⟨3509176,3799915⟩,
  ⟨3509140,3799883⟩,
  ⟨3509104,3799851⟩,
  ⟨3509068,3799820⟩,
  ⟨3509032,3799788⟩,
  ⟨3508996,3799756⟩,
  ⟨3508960,3799724⟩,
  ⟨3508924,3799692⟩,
  ⟨3508889,3799660⟩,
  ⟨3508853,3799629⟩,
  ⟨3508817,3799597⟩,
  ⟨3508781,3799565⟩,
  ⟨3508745,3799533⟩,
  ⟨3508709,3799501⟩,
  ⟨3508673,3799470⟩,
  ⟨3508637,3799438⟩
]

theorem screenB552400Block15552_15584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15552 screenB552400Boundary15584 screenB552400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15552 screenB552400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15584_15616 : List CellEndpoint := [
  ⟨3508601,3799406⟩,
  ⟨3508566,3799374⟩,
  ⟨3508530,3799342⟩,
  ⟨3508494,3799311⟩,
  ⟨3508458,3799279⟩,
  ⟨3508422,3799247⟩,
  ⟨3508386,3799215⟩,
  ⟨3508350,3799183⟩,
  ⟨3508314,3799152⟩,
  ⟨3508279,3799120⟩,
  ⟨3508243,3799088⟩,
  ⟨3508207,3799056⟩,
  ⟨3508171,3799024⟩,
  ⟨3508135,3798993⟩,
  ⟨3508099,3798961⟩,
  ⟨3508063,3798929⟩,
  ⟨3508028,3798897⟩,
  ⟨3507992,3798865⟩,
  ⟨3507956,3798834⟩,
  ⟨3507920,3798802⟩,
  ⟨3507884,3798770⟩,
  ⟨3507848,3798738⟩,
  ⟨3507812,3798707⟩,
  ⟨3507777,3798675⟩,
  ⟨3507741,3798643⟩,
  ⟨3507705,3798611⟩,
  ⟨3507669,3798580⟩,
  ⟨3507633,3798548⟩,
  ⟨3507597,3798516⟩,
  ⟨3507562,3798484⟩,
  ⟨3507526,3798452⟩,
  ⟨3507490,3798421⟩
]

theorem screenB552400Block15584_15616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15584 screenB552400Boundary15616 screenB552400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15584 screenB552400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15616_15648 : List CellEndpoint := [
  ⟨3507454,3798389⟩,
  ⟨3507418,3798357⟩,
  ⟨3507383,3798325⟩,
  ⟨3507347,3798294⟩,
  ⟨3507311,3798262⟩,
  ⟨3507275,3798230⟩,
  ⟨3507239,3798199⟩,
  ⟨3507203,3798167⟩,
  ⟨3507168,3798135⟩,
  ⟨3507132,3798103⟩,
  ⟨3507096,3798072⟩,
  ⟨3507060,3798040⟩,
  ⟨3507024,3798008⟩,
  ⟨3506989,3797976⟩,
  ⟨3506953,3797945⟩,
  ⟨3506917,3797913⟩,
  ⟨3506881,3797881⟩,
  ⟨3506845,3797849⟩,
  ⟨3506810,3797818⟩,
  ⟨3506774,3797786⟩,
  ⟨3506738,3797754⟩,
  ⟨3506702,3797723⟩,
  ⟨3506667,3797691⟩,
  ⟨3506631,3797659⟩,
  ⟨3506595,3797627⟩,
  ⟨3506559,3797596⟩,
  ⟨3506523,3797564⟩,
  ⟨3506488,3797532⟩,
  ⟨3506452,3797501⟩,
  ⟨3506416,3797469⟩,
  ⟨3506380,3797437⟩,
  ⟨3506345,3797406⟩
]

theorem screenB552400Block15616_15648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15616 screenB552400Boundary15648 screenB552400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15616 screenB552400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15648_15680 : List CellEndpoint := [
  ⟨3506309,3797374⟩,
  ⟨3506273,3797342⟩,
  ⟨3506237,3797311⟩,
  ⟨3506202,3797279⟩,
  ⟨3506166,3797247⟩,
  ⟨3506130,3797215⟩,
  ⟨3506094,3797184⟩,
  ⟨3506059,3797152⟩,
  ⟨3506023,3797120⟩,
  ⟨3505987,3797089⟩,
  ⟨3505951,3797057⟩,
  ⟨3505916,3797025⟩,
  ⟨3505880,3796994⟩,
  ⟨3505844,3796962⟩,
  ⟨3505808,3796930⟩,
  ⟨3505773,3796899⟩,
  ⟨3505737,3796867⟩,
  ⟨3505701,3796835⟩,
  ⟨3505665,3796804⟩,
  ⟨3505630,3796772⟩,
  ⟨3505594,3796740⟩,
  ⟨3505558,3796709⟩,
  ⟨3505522,3796677⟩,
  ⟨3505487,3796645⟩,
  ⟨3505451,3796614⟩,
  ⟨3505415,3796582⟩,
  ⟨3505379,3796550⟩,
  ⟨3505344,3796519⟩,
  ⟨3505308,3796487⟩,
  ⟨3505272,3796456⟩,
  ⟨3505237,3796424⟩,
  ⟨3505201,3796392⟩
]

theorem screenB552400Block15648_15680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15648 screenB552400Boundary15680 screenB552400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15648 screenB552400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15680_15712 : List CellEndpoint := [
  ⟨3505165,3796361⟩,
  ⟨3505129,3796329⟩,
  ⟨3505094,3796297⟩,
  ⟨3505058,3796266⟩,
  ⟨3505022,3796234⟩,
  ⟨3504987,3796202⟩,
  ⟨3504951,3796171⟩,
  ⟨3504915,3796139⟩,
  ⟨3504880,3796108⟩,
  ⟨3504844,3796076⟩,
  ⟨3504808,3796044⟩,
  ⟨3504772,3796013⟩,
  ⟨3504737,3795981⟩,
  ⟨3504701,3795950⟩,
  ⟨3504665,3795918⟩,
  ⟨3504630,3795886⟩,
  ⟨3504594,3795855⟩,
  ⟨3504558,3795823⟩,
  ⟨3504523,3795791⟩,
  ⟨3504487,3795760⟩,
  ⟨3504451,3795728⟩,
  ⟨3504416,3795697⟩,
  ⟨3504380,3795665⟩,
  ⟨3504344,3795633⟩,
  ⟨3504309,3795602⟩,
  ⟨3504273,3795570⟩,
  ⟨3504237,3795539⟩,
  ⟨3504202,3795507⟩,
  ⟨3504166,3795476⟩,
  ⟨3504130,3795444⟩,
  ⟨3504095,3795412⟩,
  ⟨3504059,3795381⟩
]

theorem screenB552400Block15680_15712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15680 screenB552400Boundary15712 screenB552400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15680 screenB552400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15712_15744 : List CellEndpoint := [
  ⟨3504023,3795349⟩,
  ⟨3503988,3795318⟩,
  ⟨3503952,3795286⟩,
  ⟨3503916,3795254⟩,
  ⟨3503881,3795223⟩,
  ⟨3503845,3795191⟩,
  ⟨3503809,3795160⟩,
  ⟨3503774,3795128⟩,
  ⟨3503738,3795097⟩,
  ⟨3503703,3795065⟩,
  ⟨3503667,3795034⟩,
  ⟨3503631,3795002⟩,
  ⟨3503596,3794970⟩,
  ⟨3503560,3794939⟩,
  ⟨3503524,3794907⟩,
  ⟨3503489,3794876⟩,
  ⟨3503453,3794844⟩,
  ⟨3503417,3794813⟩,
  ⟨3503382,3794781⟩,
  ⟨3503346,3794750⟩,
  ⟨3503311,3794718⟩,
  ⟨3503275,3794686⟩,
  ⟨3503239,3794655⟩,
  ⟨3503204,3794623⟩,
  ⟨3503168,3794592⟩,
  ⟨3503133,3794560⟩,
  ⟨3503097,3794529⟩,
  ⟨3503061,3794497⟩,
  ⟨3503026,3794466⟩,
  ⟨3502990,3794434⟩,
  ⟨3502955,3794403⟩,
  ⟨3502919,3794371⟩
]

theorem screenB552400Block15712_15744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15712 screenB552400Boundary15744 screenB552400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15712 screenB552400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15744_15776 : List CellEndpoint := [
  ⟨3502883,3794340⟩,
  ⟨3502848,3794308⟩,
  ⟨3502812,3794277⟩,
  ⟨3502777,3794245⟩,
  ⟨3502741,3794214⟩,
  ⟨3502705,3794182⟩,
  ⟨3502670,3794150⟩,
  ⟨3502634,3794119⟩,
  ⟨3502599,3794087⟩,
  ⟨3502563,3794056⟩,
  ⟨3502527,3794024⟩,
  ⟨3502492,3793993⟩,
  ⟨3502456,3793961⟩,
  ⟨3502421,3793930⟩,
  ⟨3502385,3793898⟩,
  ⟨3502350,3793867⟩,
  ⟨3502314,3793835⟩,
  ⟨3502278,3793804⟩,
  ⟨3502243,3793772⟩,
  ⟨3502207,3793741⟩,
  ⟨3502172,3793709⟩,
  ⟨3502136,3793678⟩,
  ⟨3502101,3793647⟩,
  ⟨3502065,3793615⟩,
  ⟨3502029,3793584⟩,
  ⟨3501994,3793552⟩,
  ⟨3501958,3793521⟩,
  ⟨3501923,3793489⟩,
  ⟨3501887,3793458⟩,
  ⟨3501852,3793426⟩,
  ⟨3501816,3793395⟩,
  ⟨3501781,3793363⟩
]

theorem screenB552400Block15744_15776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15744 screenB552400Boundary15776 screenB552400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15744 screenB552400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15776_15808 : List CellEndpoint := [
  ⟨3501745,3793332⟩,
  ⟨3501710,3793300⟩,
  ⟨3501674,3793269⟩,
  ⟨3501638,3793237⟩,
  ⟨3501603,3793206⟩,
  ⟨3501567,3793174⟩,
  ⟨3501532,3793143⟩,
  ⟨3501496,3793112⟩,
  ⟨3501461,3793080⟩,
  ⟨3501425,3793049⟩,
  ⟨3501390,3793017⟩,
  ⟨3501354,3792986⟩,
  ⟨3501319,3792954⟩,
  ⟨3501283,3792923⟩,
  ⟨3501248,3792891⟩,
  ⟨3501212,3792860⟩,
  ⟨3501177,3792829⟩,
  ⟨3501141,3792797⟩,
  ⟨3501106,3792766⟩,
  ⟨3501070,3792734⟩,
  ⟨3501035,3792703⟩,
  ⟨3500999,3792671⟩,
  ⟨3500964,3792640⟩,
  ⟨3500928,3792609⟩,
  ⟨3500893,3792577⟩,
  ⟨3500857,3792546⟩,
  ⟨3500822,3792514⟩,
  ⟨3500786,3792483⟩,
  ⟨3500751,3792451⟩,
  ⟨3500715,3792420⟩,
  ⟨3500680,3792389⟩,
  ⟨3500644,3792357⟩
]

theorem screenB552400Block15776_15808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15776 screenB552400Boundary15808 screenB552400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15776 screenB552400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15808_15840 : List CellEndpoint := [
  ⟨3500609,3792326⟩,
  ⟨3500573,3792294⟩,
  ⟨3500538,3792263⟩,
  ⟨3500502,3792232⟩,
  ⟨3500467,3792200⟩,
  ⟨3500431,3792169⟩,
  ⟨3500396,3792137⟩,
  ⟨3500360,3792106⟩,
  ⟨3500325,3792075⟩,
  ⟨3500289,3792043⟩,
  ⟨3500254,3792012⟩,
  ⟨3500218,3791980⟩,
  ⟨3500183,3791949⟩,
  ⟨3500147,3791918⟩,
  ⟨3500112,3791886⟩,
  ⟨3500076,3791855⟩,
  ⟨3500041,3791823⟩,
  ⟨3500006,3791792⟩,
  ⟨3499970,3791761⟩,
  ⟨3499935,3791729⟩,
  ⟨3499899,3791698⟩,
  ⟨3499864,3791667⟩,
  ⟨3499828,3791635⟩,
  ⟨3499793,3791604⟩,
  ⟨3499757,3791572⟩,
  ⟨3499722,3791541⟩,
  ⟨3499686,3791510⟩,
  ⟨3499651,3791478⟩,
  ⟨3499616,3791447⟩,
  ⟨3499580,3791416⟩,
  ⟨3499545,3791384⟩,
  ⟨3499509,3791353⟩
]

theorem screenB552400Block15808_15840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15808 screenB552400Boundary15840 screenB552400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15808 screenB552400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15840_15872 : List CellEndpoint := [
  ⟨3499474,3791322⟩,
  ⟨3499438,3791290⟩,
  ⟨3499403,3791259⟩,
  ⟨3499368,3791228⟩,
  ⟨3499332,3791196⟩,
  ⟨3499297,3791165⟩,
  ⟨3499261,3791133⟩,
  ⟨3499226,3791102⟩,
  ⟨3499190,3791071⟩,
  ⟨3499155,3791039⟩,
  ⟨3499120,3791008⟩,
  ⟨3499084,3790977⟩,
  ⟨3499049,3790945⟩,
  ⟨3499013,3790914⟩,
  ⟨3498978,3790883⟩,
  ⟨3498943,3790851⟩,
  ⟨3498907,3790820⟩,
  ⟨3498872,3790789⟩,
  ⟨3498836,3790757⟩,
  ⟨3498801,3790726⟩,
  ⟨3498766,3790695⟩,
  ⟨3498730,3790664⟩,
  ⟨3498695,3790632⟩,
  ⟨3498659,3790601⟩,
  ⟨3498624,3790570⟩,
  ⟨3498589,3790538⟩,
  ⟨3498553,3790507⟩,
  ⟨3498518,3790476⟩,
  ⟨3498482,3790444⟩,
  ⟨3498447,3790413⟩,
  ⟨3498412,3790382⟩,
  ⟨3498376,3790350⟩
]

theorem screenB552400Block15840_15872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15840 screenB552400Boundary15872 screenB552400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15840 screenB552400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15872_15904 : List CellEndpoint := [
  ⟨3498341,3790319⟩,
  ⟨3498305,3790288⟩,
  ⟨3498270,3790257⟩,
  ⟨3498235,3790225⟩,
  ⟨3498199,3790194⟩,
  ⟨3498164,3790163⟩,
  ⟨3498129,3790131⟩,
  ⟨3498093,3790100⟩,
  ⟨3498058,3790069⟩,
  ⟨3498023,3790038⟩,
  ⟨3497987,3790006⟩,
  ⟨3497952,3789975⟩,
  ⟨3497916,3789944⟩,
  ⟨3497881,3789912⟩,
  ⟨3497846,3789881⟩,
  ⟨3497810,3789850⟩,
  ⟨3497775,3789819⟩,
  ⟨3497740,3789787⟩,
  ⟨3497704,3789756⟩,
  ⟨3497669,3789725⟩,
  ⟨3497634,3789694⟩,
  ⟨3497598,3789662⟩,
  ⟨3497563,3789631⟩,
  ⟨3497528,3789600⟩,
  ⟨3497492,3789569⟩,
  ⟨3497457,3789537⟩,
  ⟨3497422,3789506⟩,
  ⟨3497386,3789475⟩,
  ⟨3497351,3789443⟩,
  ⟨3497316,3789412⟩,
  ⟨3497280,3789381⟩,
  ⟨3497245,3789350⟩
]

theorem screenB552400Block15872_15904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15872 screenB552400Boundary15904 screenB552400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15872 screenB552400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15904_15936 : List CellEndpoint := [
  ⟨3497210,3789319⟩,
  ⟨3497174,3789287⟩,
  ⟨3497139,3789256⟩,
  ⟨3497104,3789225⟩,
  ⟨3497068,3789194⟩,
  ⟨3497033,3789162⟩,
  ⟨3496998,3789131⟩,
  ⟨3496963,3789100⟩,
  ⟨3496927,3789069⟩,
  ⟨3496892,3789037⟩,
  ⟨3496857,3789006⟩,
  ⟨3496821,3788975⟩,
  ⟨3496786,3788944⟩,
  ⟨3496751,3788913⟩,
  ⟨3496715,3788881⟩,
  ⟨3496680,3788850⟩,
  ⟨3496645,3788819⟩,
  ⟨3496610,3788788⟩,
  ⟨3496574,3788756⟩,
  ⟨3496539,3788725⟩,
  ⟨3496504,3788694⟩,
  ⟨3496468,3788663⟩,
  ⟨3496433,3788632⟩,
  ⟨3496398,3788600⟩,
  ⟨3496363,3788569⟩,
  ⟨3496327,3788538⟩,
  ⟨3496292,3788507⟩,
  ⟨3496257,3788476⟩,
  ⟨3496221,3788444⟩,
  ⟨3496186,3788413⟩,
  ⟨3496151,3788382⟩,
  ⟨3496116,3788351⟩
]

theorem screenB552400Block15904_15936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15904 screenB552400Boundary15936 screenB552400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15904 screenB552400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15936_15968 : List CellEndpoint := [
  ⟨3496080,3788320⟩,
  ⟨3496045,3788288⟩,
  ⟨3496010,3788257⟩,
  ⟨3495975,3788226⟩,
  ⟨3495939,3788195⟩,
  ⟨3495904,3788164⟩,
  ⟨3495869,3788133⟩,
  ⟨3495834,3788101⟩,
  ⟨3495798,3788070⟩,
  ⟨3495763,3788039⟩,
  ⟨3495728,3788008⟩,
  ⟨3495693,3787977⟩,
  ⟨3495657,3787946⟩,
  ⟨3495622,3787914⟩,
  ⟨3495587,3787883⟩,
  ⟨3495552,3787852⟩,
  ⟨3495516,3787821⟩,
  ⟨3495481,3787790⟩,
  ⟨3495446,3787759⟩,
  ⟨3495411,3787727⟩,
  ⟨3495375,3787696⟩,
  ⟨3495340,3787665⟩,
  ⟨3495305,3787634⟩,
  ⟨3495270,3787603⟩,
  ⟨3495235,3787572⟩,
  ⟨3495199,3787541⟩,
  ⟨3495164,3787509⟩,
  ⟨3495129,3787478⟩,
  ⟨3495094,3787447⟩,
  ⟨3495058,3787416⟩,
  ⟨3495023,3787385⟩,
  ⟨3494988,3787354⟩
]

theorem screenB552400Block15936_15968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15936 screenB552400Boundary15968 screenB552400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15936 screenB552400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15968_16000 : List CellEndpoint := [
  ⟨3494953,3787323⟩,
  ⟨3494918,3787291⟩,
  ⟨3494882,3787260⟩,
  ⟨3494847,3787229⟩,
  ⟨3494812,3787198⟩,
  ⟨3494777,3787167⟩,
  ⟨3494742,3787136⟩,
  ⟨3494706,3787105⟩,
  ⟨3494671,3787074⟩,
  ⟨3494636,3787042⟩,
  ⟨3494601,3787011⟩,
  ⟨3494565,3786980⟩,
  ⟨3494530,3786949⟩,
  ⟨3494495,3786918⟩,
  ⟨3494460,3786887⟩,
  ⟨3494425,3786856⟩,
  ⟨3494390,3786825⟩,
  ⟨3494354,3786794⟩,
  ⟨3494319,3786762⟩,
  ⟨3494284,3786731⟩,
  ⟨3494249,3786700⟩,
  ⟨3494214,3786669⟩,
  ⟨3494178,3786638⟩,
  ⟨3494143,3786607⟩,
  ⟨3494108,3786576⟩,
  ⟨3494073,3786545⟩,
  ⟨3494038,3786514⟩,
  ⟨3494003,3786483⟩,
  ⟨3493967,3786452⟩,
  ⟨3493932,3786420⟩,
  ⟨3493897,3786389⟩,
  ⟨3493862,3786358⟩
]

theorem screenB552400Block15968_16000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15968 screenB552400Boundary16000 screenB552400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 15968 screenB552400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16000_16032 : List CellEndpoint := [
  ⟨3493827,3786327⟩,
  ⟨3493792,3786296⟩,
  ⟨3493756,3786265⟩,
  ⟨3493721,3786234⟩,
  ⟨3493686,3786203⟩,
  ⟨3493651,3786172⟩,
  ⟨3493616,3786141⟩,
  ⟨3493581,3786110⟩,
  ⟨3493545,3786079⟩,
  ⟨3493510,3786048⟩,
  ⟨3493475,3786017⟩,
  ⟨3493440,3785986⟩,
  ⟨3493405,3785954⟩,
  ⟨3493370,3785923⟩,
  ⟨3493335,3785892⟩,
  ⟨3493299,3785861⟩,
  ⟨3493264,3785830⟩,
  ⟨3493229,3785799⟩,
  ⟨3493194,3785768⟩,
  ⟨3493159,3785737⟩,
  ⟨3493124,3785706⟩,
  ⟨3493089,3785675⟩,
  ⟨3493054,3785644⟩,
  ⟨3493018,3785613⟩,
  ⟨3492983,3785582⟩,
  ⟨3492948,3785551⟩,
  ⟨3492913,3785520⟩,
  ⟨3492878,3785489⟩,
  ⟨3492843,3785458⟩,
  ⟨3492808,3785427⟩,
  ⟨3492773,3785396⟩,
  ⟨3492738,3785365⟩
]

theorem screenB552400Block16000_16032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16000 screenB552400Boundary16032 screenB552400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16000 screenB552400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16032_16064 : List CellEndpoint := [
  ⟨3492702,3785334⟩,
  ⟨3492667,3785303⟩,
  ⟨3492632,3785272⟩,
  ⟨3492597,3785241⟩,
  ⟨3492562,3785210⟩,
  ⟨3492527,3785179⟩,
  ⟨3492492,3785148⟩,
  ⟨3492457,3785117⟩,
  ⟨3492422,3785086⟩,
  ⟨3492387,3785055⟩,
  ⟨3492351,3785024⟩,
  ⟨3492316,3784993⟩,
  ⟨3492281,3784962⟩,
  ⟨3492246,3784931⟩,
  ⟨3492211,3784900⟩,
  ⟨3492176,3784869⟩,
  ⟨3492141,3784838⟩,
  ⟨3492106,3784807⟩,
  ⟨3492071,3784776⟩,
  ⟨3492036,3784745⟩,
  ⟨3492001,3784714⟩,
  ⟨3491966,3784683⟩,
  ⟨3491931,3784652⟩,
  ⟨3491895,3784621⟩,
  ⟨3491860,3784590⟩,
  ⟨3491825,3784559⟩,
  ⟨3491790,3784528⟩,
  ⟨3491755,3784497⟩,
  ⟨3491720,3784466⟩,
  ⟨3491685,3784435⟩,
  ⟨3491650,3784404⟩,
  ⟨3491615,3784373⟩
]

theorem screenB552400Block16032_16064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16032 screenB552400Boundary16064 screenB552400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16032 screenB552400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16064_16096 : List CellEndpoint := [
  ⟨3491580,3784342⟩,
  ⟨3491545,3784311⟩,
  ⟨3491510,3784280⟩,
  ⟨3491475,3784249⟩,
  ⟨3491440,3784218⟩,
  ⟨3491405,3784187⟩,
  ⟨3491370,3784156⟩,
  ⟨3491335,3784125⟩,
  ⟨3491300,3784094⟩,
  ⟨3491265,3784063⟩,
  ⟨3491230,3784032⟩,
  ⟨3491195,3784001⟩,
  ⟨3491159,3783970⟩,
  ⟨3491124,3783939⟩,
  ⟨3491089,3783908⟩,
  ⟨3491054,3783878⟩,
  ⟨3491019,3783847⟩,
  ⟨3490984,3783816⟩,
  ⟨3490949,3783785⟩,
  ⟨3490914,3783754⟩,
  ⟨3490879,3783723⟩,
  ⟨3490844,3783692⟩,
  ⟨3490809,3783661⟩,
  ⟨3490774,3783630⟩,
  ⟨3490739,3783599⟩,
  ⟨3490704,3783568⟩,
  ⟨3490669,3783537⟩,
  ⟨3490634,3783506⟩,
  ⟨3490599,3783475⟩,
  ⟨3490564,3783445⟩,
  ⟨3490529,3783414⟩,
  ⟨3490494,3783383⟩
]

theorem screenB552400Block16064_16096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16064 screenB552400Boundary16096 screenB552400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16064 screenB552400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16096_16128 : List CellEndpoint := [
  ⟨3490459,3783352⟩,
  ⟨3490424,3783321⟩,
  ⟨3490389,3783290⟩,
  ⟨3490354,3783259⟩,
  ⟨3490319,3783228⟩,
  ⟨3490284,3783197⟩,
  ⟨3490249,3783166⟩,
  ⟨3490214,3783135⟩,
  ⟨3490179,3783105⟩,
  ⟨3490144,3783074⟩,
  ⟨3490109,3783043⟩,
  ⟨3490074,3783012⟩,
  ⟨3490039,3782981⟩,
  ⟨3490004,3782950⟩,
  ⟨3489969,3782919⟩,
  ⟨3489934,3782888⟩,
  ⟨3489900,3782857⟩,
  ⟨3489865,3782826⟩,
  ⟨3489830,3782796⟩,
  ⟨3489795,3782765⟩,
  ⟨3489760,3782734⟩,
  ⟨3489725,3782703⟩,
  ⟨3489690,3782672⟩,
  ⟨3489655,3782641⟩,
  ⟨3489620,3782610⟩,
  ⟨3489585,3782579⟩,
  ⟨3489550,3782549⟩,
  ⟨3489515,3782518⟩,
  ⟨3489480,3782487⟩,
  ⟨3489445,3782456⟩,
  ⟨3489410,3782425⟩,
  ⟨3489375,3782394⟩
]

theorem screenB552400Block16096_16128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16096 screenB552400Boundary16128 screenB552400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16096 screenB552400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16128_16160 : List CellEndpoint := [
  ⟨3489340,3782363⟩,
  ⟨3489305,3782333⟩,
  ⟨3489270,3782302⟩,
  ⟨3489235,3782271⟩,
  ⟨3489201,3782240⟩,
  ⟨3489166,3782209⟩,
  ⟨3489131,3782178⟩,
  ⟨3489096,3782147⟩,
  ⟨3489061,3782117⟩,
  ⟨3489026,3782086⟩,
  ⟨3488991,3782055⟩,
  ⟨3488956,3782024⟩,
  ⟨3488921,3781993⟩,
  ⟨3488886,3781962⟩,
  ⟨3488851,3781932⟩,
  ⟨3488816,3781901⟩,
  ⟨3488781,3781870⟩,
  ⟨3488746,3781839⟩,
  ⟨3488712,3781808⟩,
  ⟨3488677,3781777⟩,
  ⟨3488642,3781747⟩,
  ⟨3488607,3781716⟩,
  ⟨3488572,3781685⟩,
  ⟨3488537,3781654⟩,
  ⟨3488502,3781623⟩,
  ⟨3488467,3781592⟩,
  ⟨3488432,3781562⟩,
  ⟨3488397,3781531⟩,
  ⟨3488362,3781500⟩,
  ⟨3488328,3781469⟩,
  ⟨3488293,3781438⟩,
  ⟨3488258,3781408⟩
]

theorem screenB552400Block16128_16160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16128 screenB552400Boundary16160 screenB552400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16128 screenB552400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16160_16192 : List CellEndpoint := [
  ⟨3488223,3781377⟩,
  ⟨3488188,3781346⟩,
  ⟨3488153,3781315⟩,
  ⟨3488118,3781284⟩,
  ⟨3488083,3781254⟩,
  ⟨3488048,3781223⟩,
  ⟨3488014,3781192⟩,
  ⟨3487979,3781161⟩,
  ⟨3487944,3781130⟩,
  ⟨3487909,3781100⟩,
  ⟨3487874,3781069⟩,
  ⟨3487839,3781038⟩,
  ⟨3487804,3781007⟩,
  ⟨3487769,3780976⟩,
  ⟨3487735,3780946⟩,
  ⟨3487700,3780915⟩,
  ⟨3487665,3780884⟩,
  ⟨3487630,3780853⟩,
  ⟨3487595,3780823⟩,
  ⟨3487560,3780792⟩,
  ⟨3487525,3780761⟩,
  ⟨3487491,3780730⟩,
  ⟨3487456,3780700⟩,
  ⟨3487421,3780669⟩,
  ⟨3487386,3780638⟩,
  ⟨3487351,3780607⟩,
  ⟨3487316,3780576⟩,
  ⟨3487281,3780546⟩,
  ⟨3487247,3780515⟩,
  ⟨3487212,3780484⟩,
  ⟨3487177,3780453⟩,
  ⟨3487142,3780423⟩
]

theorem screenB552400Block16160_16192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16160 screenB552400Boundary16192 screenB552400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16160 screenB552400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16192_16224 : List CellEndpoint := [
  ⟨3487107,3780392⟩,
  ⟨3487072,3780361⟩,
  ⟨3487038,3780330⟩,
  ⟨3487003,3780300⟩,
  ⟨3486968,3780269⟩,
  ⟨3486933,3780238⟩,
  ⟨3486898,3780207⟩,
  ⟨3486863,3780177⟩,
  ⟨3486829,3780146⟩,
  ⟨3486794,3780115⟩,
  ⟨3486759,3780084⟩,
  ⟨3486724,3780054⟩,
  ⟨3486689,3780023⟩,
  ⟨3486654,3779992⟩,
  ⟨3486620,3779962⟩,
  ⟨3486585,3779931⟩,
  ⟨3486550,3779900⟩,
  ⟨3486515,3779869⟩,
  ⟨3486480,3779839⟩,
  ⟨3486446,3779808⟩,
  ⟨3486411,3779777⟩,
  ⟨3486376,3779747⟩,
  ⟨3486341,3779716⟩,
  ⟨3486306,3779685⟩,
  ⟨3486272,3779654⟩,
  ⟨3486237,3779624⟩,
  ⟨3486202,3779593⟩,
  ⟨3486167,3779562⟩,
  ⟨3486132,3779532⟩,
  ⟨3486098,3779501⟩,
  ⟨3486063,3779470⟩,
  ⟨3486028,3779439⟩
]

theorem screenB552400Block16192_16224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16192 screenB552400Boundary16224 screenB552400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16192 screenB552400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16224_16256 : List CellEndpoint := [
  ⟨3485993,3779409⟩,
  ⟨3485958,3779378⟩,
  ⟨3485924,3779347⟩,
  ⟨3485889,3779317⟩,
  ⟨3485854,3779286⟩,
  ⟨3485819,3779255⟩,
  ⟨3485784,3779225⟩,
  ⟨3485750,3779194⟩,
  ⟨3485715,3779163⟩,
  ⟨3485680,3779133⟩,
  ⟨3485645,3779102⟩,
  ⟨3485611,3779071⟩,
  ⟨3485576,3779040⟩,
  ⟨3485541,3779010⟩,
  ⟨3485506,3778979⟩,
  ⟨3485472,3778948⟩,
  ⟨3485437,3778918⟩,
  ⟨3485402,3778887⟩,
  ⟨3485367,3778856⟩,
  ⟨3485333,3778826⟩,
  ⟨3485298,3778795⟩,
  ⟨3485263,3778764⟩,
  ⟨3485228,3778734⟩,
  ⟨3485194,3778703⟩,
  ⟨3485159,3778672⟩,
  ⟨3485124,3778642⟩,
  ⟨3485089,3778611⟩,
  ⟨3485055,3778581⟩,
  ⟨3485020,3778550⟩,
  ⟨3484985,3778519⟩,
  ⟨3484950,3778489⟩,
  ⟨3484916,3778458⟩
]

theorem screenB552400Block16224_16256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16224 screenB552400Boundary16256 screenB552400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16224 screenB552400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16256_16288 : List CellEndpoint := [
  ⟨3484881,3778427⟩,
  ⟨3484846,3778397⟩,
  ⟨3484811,3778366⟩,
  ⟨3484777,3778335⟩,
  ⟨3484742,3778305⟩,
  ⟨3484707,3778274⟩,
  ⟨3484673,3778243⟩,
  ⟨3484638,3778213⟩,
  ⟨3484603,3778182⟩,
  ⟨3484568,3778152⟩,
  ⟨3484534,3778121⟩,
  ⟨3484499,3778090⟩,
  ⟨3484464,3778060⟩,
  ⟨3484430,3778029⟩,
  ⟨3484395,3777998⟩,
  ⟨3484360,3777968⟩,
  ⟨3484325,3777937⟩,
  ⟨3484291,3777907⟩,
  ⟨3484256,3777876⟩,
  ⟨3484221,3777845⟩,
  ⟨3484187,3777815⟩,
  ⟨3484152,3777784⟩,
  ⟨3484117,3777753⟩,
  ⟨3484083,3777723⟩,
  ⟨3484048,3777692⟩,
  ⟨3484013,3777662⟩,
  ⟨3483978,3777631⟩,
  ⟨3483944,3777600⟩,
  ⟨3483909,3777570⟩,
  ⟨3483874,3777539⟩,
  ⟨3483840,3777509⟩,
  ⟨3483805,3777478⟩
]

theorem screenB552400Block16256_16288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16256 screenB552400Boundary16288 screenB552400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16256 screenB552400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16288_16320 : List CellEndpoint := [
  ⟨3483770,3777447⟩,
  ⟨3483736,3777417⟩,
  ⟨3483701,3777386⟩,
  ⟨3483666,3777356⟩,
  ⟨3483632,3777325⟩,
  ⟨3483597,3777295⟩,
  ⟨3483562,3777264⟩,
  ⟨3483528,3777233⟩,
  ⟨3483493,3777203⟩,
  ⟨3483458,3777172⟩,
  ⟨3483424,3777142⟩,
  ⟨3483389,3777111⟩,
  ⟨3483354,3777081⟩,
  ⟨3483320,3777050⟩,
  ⟨3483285,3777019⟩,
  ⟨3483250,3776989⟩,
  ⟨3483216,3776958⟩,
  ⟨3483181,3776928⟩,
  ⟨3483146,3776897⟩,
  ⟨3483112,3776867⟩,
  ⟨3483077,3776836⟩,
  ⟨3483042,3776805⟩,
  ⟨3483008,3776775⟩,
  ⟨3482973,3776744⟩,
  ⟨3482939,3776714⟩,
  ⟨3482904,3776683⟩,
  ⟨3482869,3776653⟩,
  ⟨3482835,3776622⟩,
  ⟨3482800,3776592⟩,
  ⟨3482765,3776561⟩,
  ⟨3482731,3776531⟩,
  ⟨3482696,3776500⟩
]

theorem screenB552400Block16288_16320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16288 screenB552400Boundary16320 screenB552400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16288 screenB552400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16320_16352 : List CellEndpoint := [
  ⟨3482661,3776469⟩,
  ⟨3482627,3776439⟩,
  ⟨3482592,3776408⟩,
  ⟨3482558,3776378⟩,
  ⟨3482523,3776347⟩,
  ⟨3482488,3776317⟩,
  ⟨3482454,3776286⟩,
  ⟨3482419,3776256⟩,
  ⟨3482384,3776225⟩,
  ⟨3482350,3776195⟩,
  ⟨3482315,3776164⟩,
  ⟨3482281,3776134⟩,
  ⟨3482246,3776103⟩,
  ⟨3482211,3776073⟩,
  ⟨3482177,3776042⟩,
  ⟨3482142,3776012⟩,
  ⟨3482108,3775981⟩,
  ⟨3482073,3775951⟩,
  ⟨3482038,3775920⟩,
  ⟨3482004,3775889⟩,
  ⟨3481969,3775859⟩,
  ⟨3481935,3775828⟩,
  ⟨3481900,3775798⟩,
  ⟨3481865,3775767⟩,
  ⟨3481831,3775737⟩,
  ⟨3481796,3775706⟩,
  ⟨3481762,3775676⟩,
  ⟨3481727,3775645⟩,
  ⟨3481693,3775615⟩,
  ⟨3481658,3775585⟩,
  ⟨3481623,3775554⟩,
  ⟨3481589,3775524⟩
]

theorem screenB552400Block16320_16352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16320 screenB552400Boundary16352 screenB552400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16320 screenB552400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows16352_16384 : List CellEndpoint := [
  ⟨3481554,3775493⟩,
  ⟨3481520,3775463⟩,
  ⟨3481485,3775432⟩,
  ⟨3481450,3775402⟩,
  ⟨3481416,3775371⟩,
  ⟨3481381,3775341⟩,
  ⟨3481347,3775310⟩,
  ⟨3481312,3775280⟩,
  ⟨3481278,3775249⟩,
  ⟨3481243,3775219⟩,
  ⟨3481209,3775188⟩,
  ⟨3481174,3775158⟩,
  ⟨3481139,3775127⟩,
  ⟨3481105,3775097⟩,
  ⟨3481070,3775066⟩,
  ⟨3481036,3775036⟩,
  ⟨3481001,3775005⟩,
  ⟨3480967,3774975⟩,
  ⟨3480932,3774945⟩,
  ⟨3480898,3774914⟩,
  ⟨3480863,3774884⟩,
  ⟨3480828,3774853⟩,
  ⟨3480794,3774823⟩,
  ⟨3480759,3774792⟩,
  ⟨3480725,3774762⟩,
  ⟨3480690,3774731⟩,
  ⟨3480656,3774701⟩,
  ⟨3480621,3774671⟩,
  ⟨3480587,3774640⟩,
  ⟨3480552,3774610⟩,
  ⟨3480518,3774579⟩,
  ⟨3480483,3774549⟩
]

theorem screenB552400Block16352_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16352 screenB552400Boundary16384 screenB552400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 16352 screenB552400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows15360_15424 : List CellEndpoint := screenB552400Rows15360_15392++screenB552400Rows15392_15424
theorem screenB552400Block15360_15424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary15424 screenB552400Rows15360_15424 :=
  screenB552400Block15360_15392.append screenB552400Block15392_15424

def screenB552400Rows15424_15488 : List CellEndpoint := screenB552400Rows15424_15456++screenB552400Rows15456_15488
theorem screenB552400Block15424_15488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15424 screenB552400Boundary15488 screenB552400Rows15424_15488 :=
  screenB552400Block15424_15456.append screenB552400Block15456_15488

def screenB552400Rows15360_15488 : List CellEndpoint := screenB552400Rows15360_15424++screenB552400Rows15424_15488
theorem screenB552400Block15360_15488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary15488 screenB552400Rows15360_15488 :=
  screenB552400Block15360_15424.append screenB552400Block15424_15488

def screenB552400Rows15488_15552 : List CellEndpoint := screenB552400Rows15488_15520++screenB552400Rows15520_15552
theorem screenB552400Block15488_15552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15488 screenB552400Boundary15552 screenB552400Rows15488_15552 :=
  screenB552400Block15488_15520.append screenB552400Block15520_15552

def screenB552400Rows15552_15616 : List CellEndpoint := screenB552400Rows15552_15584++screenB552400Rows15584_15616
theorem screenB552400Block15552_15616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15552 screenB552400Boundary15616 screenB552400Rows15552_15616 :=
  screenB552400Block15552_15584.append screenB552400Block15584_15616

def screenB552400Rows15488_15616 : List CellEndpoint := screenB552400Rows15488_15552++screenB552400Rows15552_15616
theorem screenB552400Block15488_15616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15488 screenB552400Boundary15616 screenB552400Rows15488_15616 :=
  screenB552400Block15488_15552.append screenB552400Block15552_15616

def screenB552400Rows15360_15616 : List CellEndpoint := screenB552400Rows15360_15488++screenB552400Rows15488_15616
theorem screenB552400Block15360_15616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary15616 screenB552400Rows15360_15616 :=
  screenB552400Block15360_15488.append screenB552400Block15488_15616

def screenB552400Rows15616_15680 : List CellEndpoint := screenB552400Rows15616_15648++screenB552400Rows15648_15680
theorem screenB552400Block15616_15680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15616 screenB552400Boundary15680 screenB552400Rows15616_15680 :=
  screenB552400Block15616_15648.append screenB552400Block15648_15680

def screenB552400Rows15680_15744 : List CellEndpoint := screenB552400Rows15680_15712++screenB552400Rows15712_15744
theorem screenB552400Block15680_15744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15680 screenB552400Boundary15744 screenB552400Rows15680_15744 :=
  screenB552400Block15680_15712.append screenB552400Block15712_15744

def screenB552400Rows15616_15744 : List CellEndpoint := screenB552400Rows15616_15680++screenB552400Rows15680_15744
theorem screenB552400Block15616_15744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15616 screenB552400Boundary15744 screenB552400Rows15616_15744 :=
  screenB552400Block15616_15680.append screenB552400Block15680_15744

def screenB552400Rows15744_15808 : List CellEndpoint := screenB552400Rows15744_15776++screenB552400Rows15776_15808
theorem screenB552400Block15744_15808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15744 screenB552400Boundary15808 screenB552400Rows15744_15808 :=
  screenB552400Block15744_15776.append screenB552400Block15776_15808

def screenB552400Rows15808_15872 : List CellEndpoint := screenB552400Rows15808_15840++screenB552400Rows15840_15872
theorem screenB552400Block15808_15872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15808 screenB552400Boundary15872 screenB552400Rows15808_15872 :=
  screenB552400Block15808_15840.append screenB552400Block15840_15872

def screenB552400Rows15744_15872 : List CellEndpoint := screenB552400Rows15744_15808++screenB552400Rows15808_15872
theorem screenB552400Block15744_15872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15744 screenB552400Boundary15872 screenB552400Rows15744_15872 :=
  screenB552400Block15744_15808.append screenB552400Block15808_15872

def screenB552400Rows15616_15872 : List CellEndpoint := screenB552400Rows15616_15744++screenB552400Rows15744_15872
theorem screenB552400Block15616_15872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15616 screenB552400Boundary15872 screenB552400Rows15616_15872 :=
  screenB552400Block15616_15744.append screenB552400Block15744_15872

def screenB552400Rows15360_15872 : List CellEndpoint := screenB552400Rows15360_15616++screenB552400Rows15616_15872
theorem screenB552400Block15360_15872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary15872 screenB552400Rows15360_15872 :=
  screenB552400Block15360_15616.append screenB552400Block15616_15872

def screenB552400Rows15872_15936 : List CellEndpoint := screenB552400Rows15872_15904++screenB552400Rows15904_15936
theorem screenB552400Block15872_15936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15872 screenB552400Boundary15936 screenB552400Rows15872_15936 :=
  screenB552400Block15872_15904.append screenB552400Block15904_15936

def screenB552400Rows15936_16000 : List CellEndpoint := screenB552400Rows15936_15968++screenB552400Rows15968_16000
theorem screenB552400Block15936_16000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15936 screenB552400Boundary16000 screenB552400Rows15936_16000 :=
  screenB552400Block15936_15968.append screenB552400Block15968_16000

def screenB552400Rows15872_16000 : List CellEndpoint := screenB552400Rows15872_15936++screenB552400Rows15936_16000
theorem screenB552400Block15872_16000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15872 screenB552400Boundary16000 screenB552400Rows15872_16000 :=
  screenB552400Block15872_15936.append screenB552400Block15936_16000

def screenB552400Rows16000_16064 : List CellEndpoint := screenB552400Rows16000_16032++screenB552400Rows16032_16064
theorem screenB552400Block16000_16064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16000 screenB552400Boundary16064 screenB552400Rows16000_16064 :=
  screenB552400Block16000_16032.append screenB552400Block16032_16064

def screenB552400Rows16064_16128 : List CellEndpoint := screenB552400Rows16064_16096++screenB552400Rows16096_16128
theorem screenB552400Block16064_16128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16064 screenB552400Boundary16128 screenB552400Rows16064_16128 :=
  screenB552400Block16064_16096.append screenB552400Block16096_16128

def screenB552400Rows16000_16128 : List CellEndpoint := screenB552400Rows16000_16064++screenB552400Rows16064_16128
theorem screenB552400Block16000_16128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16000 screenB552400Boundary16128 screenB552400Rows16000_16128 :=
  screenB552400Block16000_16064.append screenB552400Block16064_16128

def screenB552400Rows15872_16128 : List CellEndpoint := screenB552400Rows15872_16000++screenB552400Rows16000_16128
theorem screenB552400Block15872_16128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15872 screenB552400Boundary16128 screenB552400Rows15872_16128 :=
  screenB552400Block15872_16000.append screenB552400Block16000_16128

def screenB552400Rows16128_16192 : List CellEndpoint := screenB552400Rows16128_16160++screenB552400Rows16160_16192
theorem screenB552400Block16128_16192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16128 screenB552400Boundary16192 screenB552400Rows16128_16192 :=
  screenB552400Block16128_16160.append screenB552400Block16160_16192

def screenB552400Rows16192_16256 : List CellEndpoint := screenB552400Rows16192_16224++screenB552400Rows16224_16256
theorem screenB552400Block16192_16256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16192 screenB552400Boundary16256 screenB552400Rows16192_16256 :=
  screenB552400Block16192_16224.append screenB552400Block16224_16256

def screenB552400Rows16128_16256 : List CellEndpoint := screenB552400Rows16128_16192++screenB552400Rows16192_16256
theorem screenB552400Block16128_16256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16128 screenB552400Boundary16256 screenB552400Rows16128_16256 :=
  screenB552400Block16128_16192.append screenB552400Block16192_16256

def screenB552400Rows16256_16320 : List CellEndpoint := screenB552400Rows16256_16288++screenB552400Rows16288_16320
theorem screenB552400Block16256_16320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16256 screenB552400Boundary16320 screenB552400Rows16256_16320 :=
  screenB552400Block16256_16288.append screenB552400Block16288_16320

def screenB552400Rows16320_16384 : List CellEndpoint := screenB552400Rows16320_16352++screenB552400Rows16352_16384
theorem screenB552400Block16320_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16320 screenB552400Boundary16384 screenB552400Rows16320_16384 :=
  screenB552400Block16320_16352.append screenB552400Block16352_16384

def screenB552400Rows16256_16384 : List CellEndpoint := screenB552400Rows16256_16320++screenB552400Rows16320_16384
theorem screenB552400Block16256_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16256 screenB552400Boundary16384 screenB552400Rows16256_16384 :=
  screenB552400Block16256_16320.append screenB552400Block16320_16384

def screenB552400Rows16128_16384 : List CellEndpoint := screenB552400Rows16128_16256++screenB552400Rows16256_16384
theorem screenB552400Block16128_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary16128 screenB552400Boundary16384 screenB552400Rows16128_16384 :=
  screenB552400Block16128_16256.append screenB552400Block16256_16384

def screenB552400Rows15872_16384 : List CellEndpoint := screenB552400Rows15872_16128++screenB552400Rows16128_16384
theorem screenB552400Block15872_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15872 screenB552400Boundary16384 screenB552400Rows15872_16384 :=
  screenB552400Block15872_16128.append screenB552400Block16128_16384

def screenB552400Rows15360_16384 : List CellEndpoint := screenB552400Rows15360_15872++screenB552400Rows15872_16384
theorem screenB552400Block15360_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary15360 screenB552400Boundary16384 screenB552400Rows15360_16384 :=
  screenB552400Block15360_15872.append screenB552400Block15872_16384

end V8.RealModel.ScreenGrid
