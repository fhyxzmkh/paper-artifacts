import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows15872_15904 : List CellEndpoint := [
  ⟨3031333,3362362⟩,
  ⟨3031292,3362328⟩,
  ⟨3031251,3362293⟩,
  ⟨3031211,3362258⟩,
  ⟨3031170,3362223⟩,
  ⟨3031130,3362189⟩,
  ⟨3031089,3362154⟩,
  ⟨3031048,3362119⟩,
  ⟨3031008,3362084⟩,
  ⟨3030967,3362049⟩,
  ⟨3030927,3362015⟩,
  ⟨3030886,3361980⟩,
  ⟨3030845,3361945⟩,
  ⟨3030805,3361910⟩,
  ⟨3030764,3361876⟩,
  ⟨3030724,3361841⟩,
  ⟨3030683,3361806⟩,
  ⟨3030642,3361771⟩,
  ⟨3030602,3361737⟩,
  ⟨3030561,3361702⟩,
  ⟨3030521,3361667⟩,
  ⟨3030480,3361632⟩,
  ⟨3030440,3361598⟩,
  ⟨3030399,3361563⟩,
  ⟨3030358,3361528⟩,
  ⟨3030318,3361493⟩,
  ⟨3030277,3361459⟩,
  ⟨3030237,3361424⟩,
  ⟨3030196,3361389⟩,
  ⟨3030156,3361354⟩,
  ⟨3030115,3361320⟩,
  ⟨3030075,3361285⟩
]

theorem screenA118500Block15872_15904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15872 screenA118500Boundary15904 screenA118500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15872 screenA118500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15904_15936 : List CellEndpoint := [
  ⟨3030034,3361250⟩,
  ⟨3029993,3361215⟩,
  ⟨3029953,3361181⟩,
  ⟨3029912,3361146⟩,
  ⟨3029872,3361111⟩,
  ⟨3029831,3361076⟩,
  ⟨3029791,3361042⟩,
  ⟨3029750,3361007⟩,
  ⟨3029710,3360972⟩,
  ⟨3029669,3360938⟩,
  ⟨3029629,3360903⟩,
  ⟨3029588,3360868⟩,
  ⟨3029547,3360833⟩,
  ⟨3029507,3360799⟩,
  ⟨3029466,3360764⟩,
  ⟨3029426,3360729⟩,
  ⟨3029385,3360695⟩,
  ⟨3029345,3360660⟩,
  ⟨3029304,3360625⟩,
  ⟨3029264,3360591⟩,
  ⟨3029223,3360556⟩,
  ⟨3029183,3360521⟩,
  ⟨3029142,3360486⟩,
  ⟨3029102,3360452⟩,
  ⟨3029061,3360417⟩,
  ⟨3029021,3360382⟩,
  ⟨3028980,3360348⟩,
  ⟨3028940,3360313⟩,
  ⟨3028899,3360278⟩,
  ⟨3028859,3360244⟩,
  ⟨3028818,3360209⟩,
  ⟨3028778,3360174⟩
]

theorem screenA118500Block15904_15936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15904 screenA118500Boundary15936 screenA118500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15904 screenA118500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15936_15968 : List CellEndpoint := [
  ⟨3028737,3360140⟩,
  ⟨3028697,3360105⟩,
  ⟨3028656,3360070⟩,
  ⟨3028616,3360036⟩,
  ⟨3028575,3360001⟩,
  ⟨3028535,3359966⟩,
  ⟨3028494,3359932⟩,
  ⟨3028454,3359897⟩,
  ⟨3028413,3359862⟩,
  ⟨3028373,3359828⟩,
  ⟨3028332,3359793⟩,
  ⟨3028292,3359758⟩,
  ⟨3028251,3359724⟩,
  ⟨3028211,3359689⟩,
  ⟨3028171,3359654⟩,
  ⟨3028130,3359620⟩,
  ⟨3028090,3359585⟩,
  ⟨3028049,3359551⟩,
  ⟨3028009,3359516⟩,
  ⟨3027968,3359481⟩,
  ⟨3027928,3359447⟩,
  ⟨3027887,3359412⟩,
  ⟨3027847,3359377⟩,
  ⟨3027806,3359343⟩,
  ⟨3027766,3359308⟩,
  ⟨3027726,3359273⟩,
  ⟨3027685,3359239⟩,
  ⟨3027645,3359204⟩,
  ⟨3027604,3359170⟩,
  ⟨3027564,3359135⟩,
  ⟨3027523,3359100⟩,
  ⟨3027483,3359066⟩
]

theorem screenA118500Block15936_15968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15936 screenA118500Boundary15968 screenA118500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15936 screenA118500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15968_16000 : List CellEndpoint := [
  ⟨3027442,3359031⟩,
  ⟨3027402,3358996⟩,
  ⟨3027362,3358962⟩,
  ⟨3027321,3358927⟩,
  ⟨3027281,3358893⟩,
  ⟨3027240,3358858⟩,
  ⟨3027200,3358823⟩,
  ⟨3027159,3358789⟩,
  ⟨3027119,3358754⟩,
  ⟨3027079,3358720⟩,
  ⟨3027038,3358685⟩,
  ⟨3026998,3358650⟩,
  ⟨3026957,3358616⟩,
  ⟨3026917,3358581⟩,
  ⟨3026877,3358547⟩,
  ⟨3026836,3358512⟩,
  ⟨3026796,3358478⟩,
  ⟨3026755,3358443⟩,
  ⟨3026715,3358408⟩,
  ⟨3026675,3358374⟩,
  ⟨3026634,3358339⟩,
  ⟨3026594,3358305⟩,
  ⟨3026553,3358270⟩,
  ⟨3026513,3358236⟩,
  ⟨3026473,3358201⟩,
  ⟨3026432,3358166⟩,
  ⟨3026392,3358132⟩,
  ⟨3026351,3358097⟩,
  ⟨3026311,3358063⟩,
  ⟨3026271,3358028⟩,
  ⟨3026230,3357994⟩,
  ⟨3026190,3357959⟩
]

theorem screenA118500Block15968_16000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15968 screenA118500Boundary16000 screenA118500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15968 screenA118500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16000_16032 : List CellEndpoint := [
  ⟨3026150,3357924⟩,
  ⟨3026109,3357890⟩,
  ⟨3026069,3357855⟩,
  ⟨3026028,3357821⟩,
  ⟨3025988,3357786⟩,
  ⟨3025948,3357752⟩,
  ⟨3025907,3357717⟩,
  ⟨3025867,3357683⟩,
  ⟨3025827,3357648⟩,
  ⟨3025786,3357614⟩,
  ⟨3025746,3357579⟩,
  ⟨3025706,3357545⟩,
  ⟨3025665,3357510⟩,
  ⟨3025625,3357475⟩,
  ⟨3025584,3357441⟩,
  ⟨3025544,3357406⟩,
  ⟨3025504,3357372⟩,
  ⟨3025463,3357337⟩,
  ⟨3025423,3357303⟩,
  ⟨3025383,3357268⟩,
  ⟨3025342,3357234⟩,
  ⟨3025302,3357199⟩,
  ⟨3025262,3357165⟩,
  ⟨3025221,3357130⟩,
  ⟨3025181,3357096⟩,
  ⟨3025141,3357061⟩,
  ⟨3025100,3357027⟩,
  ⟨3025060,3356992⟩,
  ⟨3025020,3356958⟩,
  ⟨3024979,3356923⟩,
  ⟨3024939,3356889⟩,
  ⟨3024899,3356854⟩
]

theorem screenA118500Block16000_16032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16000 screenA118500Boundary16032 screenA118500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16000 screenA118500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16032_16064 : List CellEndpoint := [
  ⟨3024858,3356820⟩,
  ⟨3024818,3356785⟩,
  ⟨3024778,3356751⟩,
  ⟨3024737,3356716⟩,
  ⟨3024697,3356682⟩,
  ⟨3024657,3356647⟩,
  ⟨3024616,3356613⟩,
  ⟨3024576,3356578⟩,
  ⟨3024536,3356544⟩,
  ⟨3024496,3356509⟩,
  ⟨3024455,3356475⟩,
  ⟨3024415,3356440⟩,
  ⟨3024375,3356406⟩,
  ⟨3024334,3356371⟩,
  ⟨3024294,3356337⟩,
  ⟨3024254,3356303⟩,
  ⟨3024213,3356268⟩,
  ⟨3024173,3356234⟩,
  ⟨3024133,3356199⟩,
  ⟨3024093,3356165⟩,
  ⟨3024052,3356130⟩,
  ⟨3024012,3356096⟩,
  ⟨3023972,3356061⟩,
  ⟨3023931,3356027⟩,
  ⟨3023891,3355992⟩,
  ⟨3023851,3355958⟩,
  ⟨3023811,3355924⟩,
  ⟨3023770,3355889⟩,
  ⟨3023730,3355855⟩,
  ⟨3023690,3355820⟩,
  ⟨3023649,3355786⟩,
  ⟨3023609,3355751⟩
]

theorem screenA118500Block16032_16064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16032 screenA118500Boundary16064 screenA118500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16032 screenA118500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16064_16096 : List CellEndpoint := [
  ⟨3023569,3355717⟩,
  ⟨3023529,3355682⟩,
  ⟨3023488,3355648⟩,
  ⟨3023448,3355614⟩,
  ⟨3023408,3355579⟩,
  ⟨3023368,3355545⟩,
  ⟨3023327,3355510⟩,
  ⟨3023287,3355476⟩,
  ⟨3023247,3355441⟩,
  ⟨3023207,3355407⟩,
  ⟨3023166,3355373⟩,
  ⟨3023126,3355338⟩,
  ⟨3023086,3355304⟩,
  ⟨3023046,3355269⟩,
  ⟨3023005,3355235⟩,
  ⟨3022965,3355201⟩,
  ⟨3022925,3355166⟩,
  ⟨3022885,3355132⟩,
  ⟨3022844,3355097⟩,
  ⟨3022804,3355063⟩,
  ⟨3022764,3355029⟩,
  ⟨3022724,3354994⟩,
  ⟨3022683,3354960⟩,
  ⟨3022643,3354925⟩,
  ⟨3022603,3354891⟩,
  ⟨3022563,3354857⟩,
  ⟨3022523,3354822⟩,
  ⟨3022482,3354788⟩,
  ⟨3022442,3354753⟩,
  ⟨3022402,3354719⟩,
  ⟨3022362,3354685⟩,
  ⟨3022321,3354650⟩
]

theorem screenA118500Block16064_16096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16064 screenA118500Boundary16096 screenA118500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16064 screenA118500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16096_16128 : List CellEndpoint := [
  ⟨3022281,3354616⟩,
  ⟨3022241,3354582⟩,
  ⟨3022201,3354547⟩,
  ⟨3022161,3354513⟩,
  ⟨3022120,3354478⟩,
  ⟨3022080,3354444⟩,
  ⟨3022040,3354410⟩,
  ⟨3022000,3354375⟩,
  ⟨3021960,3354341⟩,
  ⟨3021919,3354307⟩,
  ⟨3021879,3354272⟩,
  ⟨3021839,3354238⟩,
  ⟨3021799,3354204⟩,
  ⟨3021759,3354169⟩,
  ⟨3021718,3354135⟩,
  ⟨3021678,3354100⟩,
  ⟨3021638,3354066⟩,
  ⟨3021598,3354032⟩,
  ⟨3021558,3353997⟩,
  ⟨3021518,3353963⟩,
  ⟨3021477,3353929⟩,
  ⟨3021437,3353894⟩,
  ⟨3021397,3353860⟩,
  ⟨3021357,3353826⟩,
  ⟨3021317,3353791⟩,
  ⟨3021277,3353757⟩,
  ⟨3021236,3353723⟩,
  ⟨3021196,3353688⟩,
  ⟨3021156,3353654⟩,
  ⟨3021116,3353620⟩,
  ⟨3021076,3353585⟩,
  ⟨3021036,3353551⟩
]

theorem screenA118500Block16096_16128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16096 screenA118500Boundary16128 screenA118500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16096 screenA118500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16128_16160 : List CellEndpoint := [
  ⟨3020995,3353517⟩,
  ⟨3020955,3353482⟩,
  ⟨3020915,3353448⟩,
  ⟨3020875,3353414⟩,
  ⟨3020835,3353380⟩,
  ⟨3020795,3353345⟩,
  ⟨3020755,3353311⟩,
  ⟨3020714,3353277⟩,
  ⟨3020674,3353242⟩,
  ⟨3020634,3353208⟩,
  ⟨3020594,3353174⟩,
  ⟨3020554,3353139⟩,
  ⟨3020514,3353105⟩,
  ⟨3020474,3353071⟩,
  ⟨3020433,3353037⟩,
  ⟨3020393,3353002⟩,
  ⟨3020353,3352968⟩,
  ⟨3020313,3352934⟩,
  ⟨3020273,3352899⟩,
  ⟨3020233,3352865⟩,
  ⟨3020193,3352831⟩,
  ⟨3020153,3352797⟩,
  ⟨3020112,3352762⟩,
  ⟨3020072,3352728⟩,
  ⟨3020032,3352694⟩,
  ⟨3019992,3352659⟩,
  ⟨3019952,3352625⟩,
  ⟨3019912,3352591⟩,
  ⟨3019872,3352557⟩,
  ⟨3019832,3352522⟩,
  ⟨3019792,3352488⟩,
  ⟨3019751,3352454⟩
]

theorem screenA118500Block16128_16160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16128 screenA118500Boundary16160 screenA118500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16128 screenA118500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16160_16192 : List CellEndpoint := [
  ⟨3019711,3352420⟩,
  ⟨3019671,3352385⟩,
  ⟨3019631,3352351⟩,
  ⟨3019591,3352317⟩,
  ⟨3019551,3352283⟩,
  ⟨3019511,3352248⟩,
  ⟨3019471,3352214⟩,
  ⟨3019431,3352180⟩,
  ⟨3019391,3352146⟩,
  ⟨3019351,3352111⟩,
  ⟨3019310,3352077⟩,
  ⟨3019270,3352043⟩,
  ⟨3019230,3352009⟩,
  ⟨3019190,3351974⟩,
  ⟨3019150,3351940⟩,
  ⟨3019110,3351906⟩,
  ⟨3019070,3351872⟩,
  ⟨3019030,3351837⟩,
  ⟨3018990,3351803⟩,
  ⟨3018950,3351769⟩,
  ⟨3018910,3351735⟩,
  ⟨3018870,3351700⟩,
  ⟨3018830,3351666⟩,
  ⟨3018790,3351632⟩,
  ⟨3018750,3351598⟩,
  ⟨3018709,3351564⟩,
  ⟨3018669,3351529⟩,
  ⟨3018629,3351495⟩,
  ⟨3018589,3351461⟩,
  ⟨3018549,3351427⟩,
  ⟨3018509,3351393⟩,
  ⟨3018469,3351358⟩
]

theorem screenA118500Block16160_16192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16160 screenA118500Boundary16192 screenA118500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16160 screenA118500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16192_16224 : List CellEndpoint := [
  ⟨3018429,3351324⟩,
  ⟨3018389,3351290⟩,
  ⟨3018349,3351256⟩,
  ⟨3018309,3351222⟩,
  ⟨3018269,3351187⟩,
  ⟨3018229,3351153⟩,
  ⟨3018189,3351119⟩,
  ⟨3018149,3351085⟩,
  ⟨3018109,3351051⟩,
  ⟨3018069,3351016⟩,
  ⟨3018029,3350982⟩,
  ⟨3017989,3350948⟩,
  ⟨3017949,3350914⟩,
  ⟨3017909,3350880⟩,
  ⟨3017869,3350846⟩,
  ⟨3017829,3350811⟩,
  ⟨3017789,3350777⟩,
  ⟨3017749,3350743⟩,
  ⟨3017709,3350709⟩,
  ⟨3017669,3350675⟩,
  ⟨3017629,3350640⟩,
  ⟨3017589,3350606⟩,
  ⟨3017549,3350572⟩,
  ⟨3017509,3350538⟩,
  ⟨3017469,3350504⟩,
  ⟨3017429,3350470⟩,
  ⟨3017389,3350436⟩,
  ⟨3017349,3350401⟩,
  ⟨3017309,3350367⟩,
  ⟨3017269,3350333⟩,
  ⟨3017229,3350299⟩,
  ⟨3017189,3350265⟩
]

theorem screenA118500Block16192_16224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16192 screenA118500Boundary16224 screenA118500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16192 screenA118500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16224_16256 : List CellEndpoint := [
  ⟨3017149,3350231⟩,
  ⟨3017109,3350196⟩,
  ⟨3017069,3350162⟩,
  ⟨3017029,3350128⟩,
  ⟨3016989,3350094⟩,
  ⟨3016949,3350060⟩,
  ⟨3016909,3350026⟩,
  ⟨3016869,3349992⟩,
  ⟨3016829,3349958⟩,
  ⟨3016789,3349923⟩,
  ⟨3016749,3349889⟩,
  ⟨3016709,3349855⟩,
  ⟨3016669,3349821⟩,
  ⟨3016629,3349787⟩,
  ⟨3016589,3349753⟩,
  ⟨3016549,3349719⟩,
  ⟨3016509,3349685⟩,
  ⟨3016469,3349650⟩,
  ⟨3016429,3349616⟩,
  ⟨3016389,3349582⟩,
  ⟨3016349,3349548⟩,
  ⟨3016309,3349514⟩,
  ⟨3016269,3349480⟩,
  ⟨3016229,3349446⟩,
  ⟨3016189,3349412⟩,
  ⟨3016149,3349378⟩,
  ⟨3016109,3349343⟩,
  ⟨3016069,3349309⟩,
  ⟨3016029,3349275⟩,
  ⟨3015990,3349241⟩,
  ⟨3015950,3349207⟩,
  ⟨3015910,3349173⟩
]

theorem screenA118500Block16224_16256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16224 screenA118500Boundary16256 screenA118500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16224 screenA118500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16256_16288 : List CellEndpoint := [
  ⟨3015870,3349139⟩,
  ⟨3015830,3349105⟩,
  ⟨3015790,3349071⟩,
  ⟨3015750,3349037⟩,
  ⟨3015710,3349003⟩,
  ⟨3015670,3348969⟩,
  ⟨3015630,3348934⟩,
  ⟨3015590,3348900⟩,
  ⟨3015550,3348866⟩,
  ⟨3015510,3348832⟩,
  ⟨3015470,3348798⟩,
  ⟨3015431,3348764⟩,
  ⟨3015391,3348730⟩,
  ⟨3015351,3348696⟩,
  ⟨3015311,3348662⟩,
  ⟨3015271,3348628⟩,
  ⟨3015231,3348594⟩,
  ⟨3015191,3348560⟩,
  ⟨3015151,3348526⟩,
  ⟨3015111,3348492⟩,
  ⟨3015071,3348458⟩,
  ⟨3015031,3348424⟩,
  ⟨3014992,3348389⟩,
  ⟨3014952,3348355⟩,
  ⟨3014912,3348321⟩,
  ⟨3014872,3348287⟩,
  ⟨3014832,3348253⟩,
  ⟨3014792,3348219⟩,
  ⟨3014752,3348185⟩,
  ⟨3014712,3348151⟩,
  ⟨3014672,3348117⟩,
  ⟨3014633,3348083⟩
]

theorem screenA118500Block16256_16288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16256 screenA118500Boundary16288 screenA118500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16256 screenA118500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16288_16320 : List CellEndpoint := [
  ⟨3014593,3348049⟩,
  ⟨3014553,3348015⟩,
  ⟨3014513,3347981⟩,
  ⟨3014473,3347947⟩,
  ⟨3014433,3347913⟩,
  ⟨3014393,3347879⟩,
  ⟨3014353,3347845⟩,
  ⟨3014313,3347811⟩,
  ⟨3014274,3347777⟩,
  ⟨3014234,3347743⟩,
  ⟨3014194,3347709⟩,
  ⟨3014154,3347675⟩,
  ⟨3014114,3347641⟩,
  ⟨3014074,3347607⟩,
  ⟨3014034,3347573⟩,
  ⟨3013995,3347539⟩,
  ⟨3013955,3347505⟩,
  ⟨3013915,3347471⟩,
  ⟨3013875,3347437⟩,
  ⟨3013835,3347403⟩,
  ⟨3013795,3347369⟩,
  ⟨3013755,3347335⟩,
  ⟨3013716,3347301⟩,
  ⟨3013676,3347267⟩,
  ⟨3013636,3347233⟩,
  ⟨3013596,3347199⟩,
  ⟨3013556,3347165⟩,
  ⟨3013516,3347131⟩,
  ⟨3013477,3347097⟩,
  ⟨3013437,3347063⟩,
  ⟨3013397,3347029⟩,
  ⟨3013357,3346995⟩
]

theorem screenA118500Block16288_16320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16288 screenA118500Boundary16320 screenA118500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16288 screenA118500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16320_16352 : List CellEndpoint := [
  ⟨3013317,3346961⟩,
  ⟨3013277,3346927⟩,
  ⟨3013238,3346893⟩,
  ⟨3013198,3346859⟩,
  ⟨3013158,3346825⟩,
  ⟨3013118,3346791⟩,
  ⟨3013078,3346757⟩,
  ⟨3013039,3346723⟩,
  ⟨3012999,3346689⟩,
  ⟨3012959,3346655⟩,
  ⟨3012919,3346621⟩,
  ⟨3012879,3346587⟩,
  ⟨3012840,3346554⟩,
  ⟨3012800,3346520⟩,
  ⟨3012760,3346486⟩,
  ⟨3012720,3346452⟩,
  ⟨3012680,3346418⟩,
  ⟨3012641,3346384⟩,
  ⟨3012601,3346350⟩,
  ⟨3012561,3346316⟩,
  ⟨3012521,3346282⟩,
  ⟨3012481,3346248⟩,
  ⟨3012442,3346214⟩,
  ⟨3012402,3346180⟩,
  ⟨3012362,3346146⟩,
  ⟨3012322,3346112⟩,
  ⟨3012282,3346078⟩,
  ⟨3012243,3346044⟩,
  ⟨3012203,3346011⟩,
  ⟨3012163,3345977⟩,
  ⟨3012123,3345943⟩,
  ⟨3012084,3345909⟩
]

theorem screenA118500Block16320_16352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16320 screenA118500Boundary16352 screenA118500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16320 screenA118500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows16352_16384 : List CellEndpoint := [
  ⟨3012044,3345875⟩,
  ⟨3012004,3345841⟩,
  ⟨3011964,3345807⟩,
  ⟨3011925,3345773⟩,
  ⟨3011885,3345739⟩,
  ⟨3011845,3345705⟩,
  ⟨3011805,3345671⟩,
  ⟨3011765,3345638⟩,
  ⟨3011726,3345604⟩,
  ⟨3011686,3345570⟩,
  ⟨3011646,3345536⟩,
  ⟨3011606,3345502⟩,
  ⟨3011567,3345468⟩,
  ⟨3011527,3345434⟩,
  ⟨3011487,3345400⟩,
  ⟨3011447,3345366⟩,
  ⟨3011408,3345332⟩,
  ⟨3011368,3345299⟩,
  ⟨3011328,3345265⟩,
  ⟨3011289,3345231⟩,
  ⟨3011249,3345197⟩,
  ⟨3011209,3345163⟩,
  ⟨3011169,3345129⟩,
  ⟨3011130,3345095⟩,
  ⟨3011090,3345061⟩,
  ⟨3011050,3345028⟩,
  ⟨3011010,3344994⟩,
  ⟨3010971,3344960⟩,
  ⟨3010931,3344926⟩,
  ⟨3010891,3344892⟩,
  ⟨3010851,3344858⟩,
  ⟨3010812,3344824⟩
]

theorem screenA118500Block16352_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16352 screenA118500Boundary16384 screenA118500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 16352 screenA118500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15872_15936 : List CellEndpoint := screenA118500Rows15872_15904++screenA118500Rows15904_15936
theorem screenA118500Block15872_15936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15872 screenA118500Boundary15936 screenA118500Rows15872_15936 :=
  screenA118500Block15872_15904.append screenA118500Block15904_15936

def screenA118500Rows15936_16000 : List CellEndpoint := screenA118500Rows15936_15968++screenA118500Rows15968_16000
theorem screenA118500Block15936_16000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15936 screenA118500Boundary16000 screenA118500Rows15936_16000 :=
  screenA118500Block15936_15968.append screenA118500Block15968_16000

def screenA118500Rows15872_16000 : List CellEndpoint := screenA118500Rows15872_15936++screenA118500Rows15936_16000
theorem screenA118500Block15872_16000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15872 screenA118500Boundary16000 screenA118500Rows15872_16000 :=
  screenA118500Block15872_15936.append screenA118500Block15936_16000

def screenA118500Rows16000_16064 : List CellEndpoint := screenA118500Rows16000_16032++screenA118500Rows16032_16064
theorem screenA118500Block16000_16064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16000 screenA118500Boundary16064 screenA118500Rows16000_16064 :=
  screenA118500Block16000_16032.append screenA118500Block16032_16064

def screenA118500Rows16064_16128 : List CellEndpoint := screenA118500Rows16064_16096++screenA118500Rows16096_16128
theorem screenA118500Block16064_16128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16064 screenA118500Boundary16128 screenA118500Rows16064_16128 :=
  screenA118500Block16064_16096.append screenA118500Block16096_16128

def screenA118500Rows16000_16128 : List CellEndpoint := screenA118500Rows16000_16064++screenA118500Rows16064_16128
theorem screenA118500Block16000_16128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16000 screenA118500Boundary16128 screenA118500Rows16000_16128 :=
  screenA118500Block16000_16064.append screenA118500Block16064_16128

def screenA118500Rows15872_16128 : List CellEndpoint := screenA118500Rows15872_16000++screenA118500Rows16000_16128
theorem screenA118500Block15872_16128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15872 screenA118500Boundary16128 screenA118500Rows15872_16128 :=
  screenA118500Block15872_16000.append screenA118500Block16000_16128

def screenA118500Rows16128_16192 : List CellEndpoint := screenA118500Rows16128_16160++screenA118500Rows16160_16192
theorem screenA118500Block16128_16192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16128 screenA118500Boundary16192 screenA118500Rows16128_16192 :=
  screenA118500Block16128_16160.append screenA118500Block16160_16192

def screenA118500Rows16192_16256 : List CellEndpoint := screenA118500Rows16192_16224++screenA118500Rows16224_16256
theorem screenA118500Block16192_16256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16192 screenA118500Boundary16256 screenA118500Rows16192_16256 :=
  screenA118500Block16192_16224.append screenA118500Block16224_16256

def screenA118500Rows16128_16256 : List CellEndpoint := screenA118500Rows16128_16192++screenA118500Rows16192_16256
theorem screenA118500Block16128_16256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16128 screenA118500Boundary16256 screenA118500Rows16128_16256 :=
  screenA118500Block16128_16192.append screenA118500Block16192_16256

def screenA118500Rows16256_16320 : List CellEndpoint := screenA118500Rows16256_16288++screenA118500Rows16288_16320
theorem screenA118500Block16256_16320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16256 screenA118500Boundary16320 screenA118500Rows16256_16320 :=
  screenA118500Block16256_16288.append screenA118500Block16288_16320

def screenA118500Rows16320_16384 : List CellEndpoint := screenA118500Rows16320_16352++screenA118500Rows16352_16384
theorem screenA118500Block16320_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16320 screenA118500Boundary16384 screenA118500Rows16320_16384 :=
  screenA118500Block16320_16352.append screenA118500Block16352_16384

def screenA118500Rows16256_16384 : List CellEndpoint := screenA118500Rows16256_16320++screenA118500Rows16320_16384
theorem screenA118500Block16256_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16256 screenA118500Boundary16384 screenA118500Rows16256_16384 :=
  screenA118500Block16256_16320.append screenA118500Block16320_16384

def screenA118500Rows16128_16384 : List CellEndpoint := screenA118500Rows16128_16256++screenA118500Rows16256_16384
theorem screenA118500Block16128_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary16128 screenA118500Boundary16384 screenA118500Rows16128_16384 :=
  screenA118500Block16128_16256.append screenA118500Block16256_16384

def screenA118500Rows15872_16384 : List CellEndpoint := screenA118500Rows15872_16128++screenA118500Rows16128_16384
theorem screenA118500Block15872_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15872 screenA118500Boundary16384 screenA118500Rows15872_16384 :=
  screenA118500Block15872_16128.append screenA118500Block16128_16384

end V8.RealModel.ScreenGrid
