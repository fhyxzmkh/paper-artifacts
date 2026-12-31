import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows13824_13856 : List CellEndpoint := [
  ⟨3344314,3645094⟩,
  ⟨3344272,3645057⟩,
  ⟨3344230,3645020⟩,
  ⟨3344188,3644983⟩,
  ⟨3344146,3644946⟩,
  ⟨3344104,3644908⟩,
  ⟨3344062,3644871⟩,
  ⟨3344020,3644834⟩,
  ⟨3343978,3644797⟩,
  ⟨3343936,3644760⟩,
  ⟨3343894,3644722⟩,
  ⟨3343852,3644685⟩,
  ⟨3343810,3644648⟩,
  ⟨3343768,3644611⟩,
  ⟨3343726,3644574⟩,
  ⟨3343684,3644537⟩,
  ⟨3343642,3644499⟩,
  ⟨3343601,3644462⟩,
  ⟨3343559,3644425⟩,
  ⟨3343517,3644388⟩,
  ⟨3343475,3644351⟩,
  ⟨3343433,3644314⟩,
  ⟨3343391,3644276⟩,
  ⟨3343349,3644239⟩,
  ⟨3343307,3644202⟩,
  ⟨3343265,3644165⟩,
  ⟨3343223,3644128⟩,
  ⟨3343181,3644091⟩,
  ⟨3343139,3644054⟩,
  ⟨3343098,3644016⟩,
  ⟨3343056,3643979⟩,
  ⟨3343014,3643942⟩
]

theorem screenA247400Block13824_13856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13824 screenA247400Boundary13856 screenA247400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13824 screenA247400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13856_13888 : List CellEndpoint := [
  ⟨3342972,3643905⟩,
  ⟨3342930,3643868⟩,
  ⟨3342888,3643831⟩,
  ⟨3342846,3643794⟩,
  ⟨3342804,3643757⟩,
  ⟨3342762,3643719⟩,
  ⟨3342720,3643682⟩,
  ⟨3342679,3643645⟩,
  ⟨3342637,3643608⟩,
  ⟨3342595,3643571⟩,
  ⟨3342553,3643534⟩,
  ⟨3342511,3643497⟩,
  ⟨3342469,3643460⟩,
  ⟨3342427,3643423⟩,
  ⟨3342385,3643385⟩,
  ⟨3342344,3643348⟩,
  ⟨3342302,3643311⟩,
  ⟨3342260,3643274⟩,
  ⟨3342218,3643237⟩,
  ⟨3342176,3643200⟩,
  ⟨3342134,3643163⟩,
  ⟨3342092,3643126⟩,
  ⟨3342051,3643089⟩,
  ⟨3342009,3643052⟩,
  ⟨3341967,3643015⟩,
  ⟨3341925,3642977⟩,
  ⟨3341883,3642940⟩,
  ⟨3341841,3642903⟩,
  ⟨3341800,3642866⟩,
  ⟨3341758,3642829⟩,
  ⟨3341716,3642792⟩,
  ⟨3341674,3642755⟩
]

theorem screenA247400Block13856_13888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13856 screenA247400Boundary13888 screenA247400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13856 screenA247400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13888_13920 : List CellEndpoint := [
  ⟨3341632,3642718⟩,
  ⟨3341590,3642681⟩,
  ⟨3341549,3642644⟩,
  ⟨3341507,3642607⟩,
  ⟨3341465,3642570⟩,
  ⟨3341423,3642533⟩,
  ⟨3341381,3642496⟩,
  ⟨3341340,3642459⟩,
  ⟨3341298,3642422⟩,
  ⟨3341256,3642385⟩,
  ⟨3341214,3642348⟩,
  ⟨3341172,3642311⟩,
  ⟨3341130,3642274⟩,
  ⟨3341089,3642236⟩,
  ⟨3341047,3642199⟩,
  ⟨3341005,3642162⟩,
  ⟨3340963,3642125⟩,
  ⟨3340921,3642088⟩,
  ⟨3340880,3642051⟩,
  ⟨3340838,3642014⟩,
  ⟨3340796,3641977⟩,
  ⟨3340754,3641940⟩,
  ⟨3340713,3641903⟩,
  ⟨3340671,3641866⟩,
  ⟨3340629,3641829⟩,
  ⟨3340587,3641792⟩,
  ⟨3340545,3641755⟩,
  ⟨3340504,3641718⟩,
  ⟨3340462,3641681⟩,
  ⟨3340420,3641644⟩,
  ⟨3340378,3641607⟩,
  ⟨3340337,3641570⟩
]

theorem screenA247400Block13888_13920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13888 screenA247400Boundary13920 screenA247400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13888 screenA247400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13920_13952 : List CellEndpoint := [
  ⟨3340295,3641533⟩,
  ⟨3340253,3641496⟩,
  ⟨3340211,3641459⟩,
  ⟨3340170,3641422⟩,
  ⟨3340128,3641385⟩,
  ⟨3340086,3641349⟩,
  ⟨3340044,3641312⟩,
  ⟨3340003,3641275⟩,
  ⟨3339961,3641238⟩,
  ⟨3339919,3641201⟩,
  ⟨3339877,3641164⟩,
  ⟨3339836,3641127⟩,
  ⟨3339794,3641090⟩,
  ⟨3339752,3641053⟩,
  ⟨3339710,3641016⟩,
  ⟨3339669,3640979⟩,
  ⟨3339627,3640942⟩,
  ⟨3339585,3640905⟩,
  ⟨3339543,3640868⟩,
  ⟨3339502,3640831⟩,
  ⟨3339460,3640794⟩,
  ⟨3339418,3640757⟩,
  ⟨3339377,3640720⟩,
  ⟨3339335,3640683⟩,
  ⟨3339293,3640647⟩,
  ⟨3339252,3640610⟩,
  ⟨3339210,3640573⟩,
  ⟨3339168,3640536⟩,
  ⟨3339126,3640499⟩,
  ⟨3339085,3640462⟩,
  ⟨3339043,3640425⟩,
  ⟨3339001,3640388⟩
]

theorem screenA247400Block13920_13952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13920 screenA247400Boundary13952 screenA247400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13920 screenA247400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13952_13984 : List CellEndpoint := [
  ⟨3338960,3640351⟩,
  ⟨3338918,3640314⟩,
  ⟨3338876,3640277⟩,
  ⟨3338835,3640240⟩,
  ⟨3338793,3640204⟩,
  ⟨3338751,3640167⟩,
  ⟨3338710,3640130⟩,
  ⟨3338668,3640093⟩,
  ⟨3338626,3640056⟩,
  ⟨3338585,3640019⟩,
  ⟨3338543,3639982⟩,
  ⟨3338501,3639945⟩,
  ⟨3338460,3639908⟩,
  ⟨3338418,3639872⟩,
  ⟨3338376,3639835⟩,
  ⟨3338335,3639798⟩,
  ⟨3338293,3639761⟩,
  ⟨3338251,3639724⟩,
  ⟨3338210,3639687⟩,
  ⟨3338168,3639650⟩,
  ⟨3338126,3639613⟩,
  ⟨3338085,3639577⟩,
  ⟨3338043,3639540⟩,
  ⟨3338002,3639503⟩,
  ⟨3337960,3639466⟩,
  ⟨3337918,3639429⟩,
  ⟨3337877,3639392⟩,
  ⟨3337835,3639356⟩,
  ⟨3337793,3639319⟩,
  ⟨3337752,3639282⟩,
  ⟨3337710,3639245⟩,
  ⟨3337669,3639208⟩
]

theorem screenA247400Block13952_13984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13952 screenA247400Boundary13984 screenA247400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13952 screenA247400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13984_14016 : List CellEndpoint := [
  ⟨3337627,3639171⟩,
  ⟨3337585,3639134⟩,
  ⟨3337544,3639098⟩,
  ⟨3337502,3639061⟩,
  ⟨3337461,3639024⟩,
  ⟨3337419,3638987⟩,
  ⟨3337377,3638950⟩,
  ⟨3337336,3638914⟩,
  ⟨3337294,3638877⟩,
  ⟨3337253,3638840⟩,
  ⟨3337211,3638803⟩,
  ⟨3337169,3638766⟩,
  ⟨3337128,3638729⟩,
  ⟨3337086,3638693⟩,
  ⟨3337045,3638656⟩,
  ⟨3337003,3638619⟩,
  ⟨3336961,3638582⟩,
  ⟨3336920,3638545⟩,
  ⟨3336878,3638509⟩,
  ⟨3336837,3638472⟩,
  ⟨3336795,3638435⟩,
  ⟨3336754,3638398⟩,
  ⟨3336712,3638362⟩,
  ⟨3336671,3638325⟩,
  ⟨3336629,3638288⟩,
  ⟨3336587,3638251⟩,
  ⟨3336546,3638214⟩,
  ⟨3336504,3638178⟩,
  ⟨3336463,3638141⟩,
  ⟨3336421,3638104⟩,
  ⟨3336380,3638067⟩,
  ⟨3336338,3638031⟩
]

theorem screenA247400Block13984_14016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13984 screenA247400Boundary14016 screenA247400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13984 screenA247400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14016_14048 : List CellEndpoint := [
  ⟨3336297,3637994⟩,
  ⟨3336255,3637957⟩,
  ⟨3336214,3637920⟩,
  ⟨3336172,3637884⟩,
  ⟨3336130,3637847⟩,
  ⟨3336089,3637810⟩,
  ⟨3336047,3637773⟩,
  ⟨3336006,3637737⟩,
  ⟨3335964,3637700⟩,
  ⟨3335923,3637663⟩,
  ⟨3335881,3637626⟩,
  ⟨3335840,3637590⟩,
  ⟨3335798,3637553⟩,
  ⟨3335757,3637516⟩,
  ⟨3335715,3637479⟩,
  ⟨3335674,3637443⟩,
  ⟨3335632,3637406⟩,
  ⟨3335591,3637369⟩,
  ⟨3335549,3637332⟩,
  ⟨3335508,3637296⟩,
  ⟨3335466,3637259⟩,
  ⟨3335425,3637222⟩,
  ⟨3335383,3637186⟩,
  ⟨3335342,3637149⟩,
  ⟨3335300,3637112⟩,
  ⟨3335259,3637076⟩,
  ⟨3335217,3637039⟩,
  ⟨3335176,3637002⟩,
  ⟨3335134,3636965⟩,
  ⟨3335093,3636929⟩,
  ⟨3335051,3636892⟩,
  ⟨3335010,3636855⟩
]

theorem screenA247400Block14016_14048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14016 screenA247400Boundary14048 screenA247400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14016 screenA247400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14048_14080 : List CellEndpoint := [
  ⟨3334969,3636819⟩,
  ⟨3334927,3636782⟩,
  ⟨3334886,3636745⟩,
  ⟨3334844,3636709⟩,
  ⟨3334803,3636672⟩,
  ⟨3334761,3636635⟩,
  ⟨3334720,3636599⟩,
  ⟨3334678,3636562⟩,
  ⟨3334637,3636525⟩,
  ⟨3334595,3636489⟩,
  ⟨3334554,3636452⟩,
  ⟨3334513,3636415⟩,
  ⟨3334471,3636379⟩,
  ⟨3334430,3636342⟩,
  ⟨3334388,3636305⟩,
  ⟨3334347,3636269⟩,
  ⟨3334305,3636232⟩,
  ⟨3334264,3636195⟩,
  ⟨3334222,3636159⟩,
  ⟨3334181,3636122⟩,
  ⟨3334140,3636085⟩,
  ⟨3334098,3636049⟩,
  ⟨3334057,3636012⟩,
  ⟨3334015,3635975⟩,
  ⟨3333974,3635939⟩,
  ⟨3333932,3635902⟩,
  ⟨3333891,3635866⟩,
  ⟨3333850,3635829⟩,
  ⟨3333808,3635792⟩,
  ⟨3333767,3635756⟩,
  ⟨3333725,3635719⟩,
  ⟨3333684,3635682⟩
]

theorem screenA247400Block14048_14080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14048 screenA247400Boundary14080 screenA247400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14048 screenA247400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14080_14112 : List CellEndpoint := [
  ⟨3333643,3635646⟩,
  ⟨3333601,3635609⟩,
  ⟨3333560,3635573⟩,
  ⟨3333518,3635536⟩,
  ⟨3333477,3635499⟩,
  ⟨3333436,3635463⟩,
  ⟨3333394,3635426⟩,
  ⟨3333353,3635390⟩,
  ⟨3333311,3635353⟩,
  ⟨3333270,3635316⟩,
  ⟨3333229,3635280⟩,
  ⟨3333187,3635243⟩,
  ⟨3333146,3635207⟩,
  ⟨3333105,3635170⟩,
  ⟨3333063,3635133⟩,
  ⟨3333022,3635097⟩,
  ⟨3332980,3635060⟩,
  ⟨3332939,3635024⟩,
  ⟨3332898,3634987⟩,
  ⟨3332856,3634951⟩,
  ⟨3332815,3634914⟩,
  ⟨3332774,3634877⟩,
  ⟨3332732,3634841⟩,
  ⟨3332691,3634804⟩,
  ⟨3332650,3634768⟩,
  ⟨3332608,3634731⟩,
  ⟨3332567,3634695⟩,
  ⟨3332526,3634658⟩,
  ⟨3332484,3634622⟩,
  ⟨3332443,3634585⟩,
  ⟨3332402,3634548⟩,
  ⟨3332360,3634512⟩
]

theorem screenA247400Block14080_14112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14080 screenA247400Boundary14112 screenA247400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14080 screenA247400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14112_14144 : List CellEndpoint := [
  ⟨3332319,3634475⟩,
  ⟨3332278,3634439⟩,
  ⟨3332236,3634402⟩,
  ⟨3332195,3634366⟩,
  ⟨3332154,3634329⟩,
  ⟨3332112,3634293⟩,
  ⟨3332071,3634256⟩,
  ⟨3332030,3634220⟩,
  ⟨3331988,3634183⟩,
  ⟨3331947,3634147⟩,
  ⟨3331906,3634110⟩,
  ⟨3331864,3634074⟩,
  ⟨3331823,3634037⟩,
  ⟨3331782,3634000⟩,
  ⟨3331741,3633964⟩,
  ⟨3331699,3633927⟩,
  ⟨3331658,3633891⟩,
  ⟨3331617,3633854⟩,
  ⟨3331575,3633818⟩,
  ⟨3331534,3633781⟩,
  ⟨3331493,3633745⟩,
  ⟨3331452,3633708⟩,
  ⟨3331410,3633672⟩,
  ⟨3331369,3633635⟩,
  ⟨3331328,3633599⟩,
  ⟨3331286,3633563⟩,
  ⟨3331245,3633526⟩,
  ⟨3331204,3633490⟩,
  ⟨3331163,3633453⟩,
  ⟨3331121,3633417⟩,
  ⟨3331080,3633380⟩,
  ⟨3331039,3633344⟩
]

theorem screenA247400Block14112_14144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14112 screenA247400Boundary14144 screenA247400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14112 screenA247400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14144_14176 : List CellEndpoint := [
  ⟨3330998,3633307⟩,
  ⟨3330956,3633271⟩,
  ⟨3330915,3633234⟩,
  ⟨3330874,3633198⟩,
  ⟨3330833,3633161⟩,
  ⟨3330791,3633125⟩,
  ⟨3330750,3633088⟩,
  ⟨3330709,3633052⟩,
  ⟨3330668,3633015⟩,
  ⟨3330626,3632979⟩,
  ⟨3330585,3632943⟩,
  ⟨3330544,3632906⟩,
  ⟨3330503,3632870⟩,
  ⟨3330461,3632833⟩,
  ⟨3330420,3632797⟩,
  ⟨3330379,3632760⟩,
  ⟨3330338,3632724⟩,
  ⟨3330297,3632688⟩,
  ⟨3330255,3632651⟩,
  ⟨3330214,3632615⟩,
  ⟨3330173,3632578⟩,
  ⟨3330132,3632542⟩,
  ⟨3330091,3632505⟩,
  ⟨3330049,3632469⟩,
  ⟨3330008,3632433⟩,
  ⟨3329967,3632396⟩,
  ⟨3329926,3632360⟩,
  ⟨3329885,3632323⟩,
  ⟨3329843,3632287⟩,
  ⟨3329802,3632250⟩,
  ⟨3329761,3632214⟩,
  ⟨3329720,3632178⟩
]

theorem screenA247400Block14144_14176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14144 screenA247400Boundary14176 screenA247400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14144 screenA247400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14176_14208 : List CellEndpoint := [
  ⟨3329679,3632141⟩,
  ⟨3329637,3632105⟩,
  ⟨3329596,3632069⟩,
  ⟨3329555,3632032⟩,
  ⟨3329514,3631996⟩,
  ⟨3329473,3631959⟩,
  ⟨3329432,3631923⟩,
  ⟨3329390,3631887⟩,
  ⟨3329349,3631850⟩,
  ⟨3329308,3631814⟩,
  ⟨3329267,3631777⟩,
  ⟨3329226,3631741⟩,
  ⟨3329185,3631705⟩,
  ⟨3329143,3631668⟩,
  ⟨3329102,3631632⟩,
  ⟨3329061,3631596⟩,
  ⟨3329020,3631559⟩,
  ⟨3328979,3631523⟩,
  ⟨3328938,3631487⟩,
  ⟨3328896,3631450⟩,
  ⟨3328855,3631414⟩,
  ⟨3328814,3631377⟩,
  ⟨3328773,3631341⟩,
  ⟨3328732,3631305⟩,
  ⟨3328691,3631268⟩,
  ⟨3328650,3631232⟩,
  ⟨3328608,3631196⟩,
  ⟨3328567,3631159⟩,
  ⟨3328526,3631123⟩,
  ⟨3328485,3631087⟩,
  ⟨3328444,3631050⟩,
  ⟨3328403,3631014⟩
]

theorem screenA247400Block14176_14208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14176 screenA247400Boundary14208 screenA247400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14176 screenA247400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14208_14240 : List CellEndpoint := [
  ⟨3328362,3630978⟩,
  ⟨3328321,3630941⟩,
  ⟨3328279,3630905⟩,
  ⟨3328238,3630869⟩,
  ⟨3328197,3630832⟩,
  ⟨3328156,3630796⟩,
  ⟨3328115,3630760⟩,
  ⟨3328074,3630724⟩,
  ⟨3328033,3630687⟩,
  ⟨3327992,3630651⟩,
  ⟨3327951,3630615⟩,
  ⟨3327910,3630578⟩,
  ⟨3327868,3630542⟩,
  ⟨3327827,3630506⟩,
  ⟨3327786,3630469⟩,
  ⟨3327745,3630433⟩,
  ⟨3327704,3630397⟩,
  ⟨3327663,3630361⟩,
  ⟨3327622,3630324⟩,
  ⟨3327581,3630288⟩,
  ⟨3327540,3630252⟩,
  ⟨3327499,3630215⟩,
  ⟨3327458,3630179⟩,
  ⟨3327417,3630143⟩,
  ⟨3327375,3630107⟩,
  ⟨3327334,3630070⟩,
  ⟨3327293,3630034⟩,
  ⟨3327252,3629998⟩,
  ⟨3327211,3629961⟩,
  ⟨3327170,3629925⟩,
  ⟨3327129,3629889⟩,
  ⟨3327088,3629853⟩
]

theorem screenA247400Block14208_14240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14208 screenA247400Boundary14240 screenA247400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14208 screenA247400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14240_14272 : List CellEndpoint := [
  ⟨3327047,3629816⟩,
  ⟨3327006,3629780⟩,
  ⟨3326965,3629744⟩,
  ⟨3326924,3629708⟩,
  ⟨3326883,3629671⟩,
  ⟨3326842,3629635⟩,
  ⟨3326801,3629599⟩,
  ⟨3326760,3629563⟩,
  ⟨3326719,3629526⟩,
  ⟨3326678,3629490⟩,
  ⟨3326637,3629454⟩,
  ⟨3326596,3629418⟩,
  ⟨3326555,3629382⟩,
  ⟨3326514,3629345⟩,
  ⟨3326473,3629309⟩,
  ⟨3326432,3629273⟩,
  ⟨3326391,3629237⟩,
  ⟨3326350,3629200⟩,
  ⟨3326309,3629164⟩,
  ⟨3326268,3629128⟩,
  ⟨3326227,3629092⟩,
  ⟨3326186,3629056⟩,
  ⟨3326145,3629019⟩,
  ⟨3326104,3628983⟩,
  ⟨3326063,3628947⟩,
  ⟨3326022,3628911⟩,
  ⟨3325981,3628875⟩,
  ⟨3325940,3628838⟩,
  ⟨3325899,3628802⟩,
  ⟨3325858,3628766⟩,
  ⟨3325817,3628730⟩,
  ⟨3325776,3628694⟩
]

theorem screenA247400Block14240_14272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14240 screenA247400Boundary14272 screenA247400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14240 screenA247400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14272_14304 : List CellEndpoint := [
  ⟨3325735,3628657⟩,
  ⟨3325694,3628621⟩,
  ⟨3325653,3628585⟩,
  ⟨3325612,3628549⟩,
  ⟨3325571,3628513⟩,
  ⟨3325530,3628477⟩,
  ⟨3325489,3628440⟩,
  ⟨3325448,3628404⟩,
  ⟨3325407,3628368⟩,
  ⟨3325366,3628332⟩,
  ⟨3325325,3628296⟩,
  ⟨3325284,3628260⟩,
  ⟨3325243,3628223⟩,
  ⟨3325202,3628187⟩,
  ⟨3325161,3628151⟩,
  ⟨3325120,3628115⟩,
  ⟨3325079,3628079⟩,
  ⟨3325038,3628043⟩,
  ⟨3324997,3628007⟩,
  ⟨3324956,3627970⟩,
  ⟨3324916,3627934⟩,
  ⟨3324875,3627898⟩,
  ⟨3324834,3627862⟩,
  ⟨3324793,3627826⟩,
  ⟨3324752,3627790⟩,
  ⟨3324711,3627754⟩,
  ⟨3324670,3627717⟩,
  ⟨3324629,3627681⟩,
  ⟨3324588,3627645⟩,
  ⟨3324547,3627609⟩,
  ⟨3324506,3627573⟩,
  ⟨3324465,3627537⟩
]

theorem screenA247400Block14272_14304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14272 screenA247400Boundary14304 screenA247400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14272 screenA247400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14304_14336 : List CellEndpoint := [
  ⟨3324424,3627501⟩,
  ⟨3324384,3627465⟩,
  ⟨3324343,3627429⟩,
  ⟨3324302,3627392⟩,
  ⟨3324261,3627356⟩,
  ⟨3324220,3627320⟩,
  ⟨3324179,3627284⟩,
  ⟨3324138,3627248⟩,
  ⟨3324097,3627212⟩,
  ⟨3324056,3627176⟩,
  ⟨3324015,3627140⟩,
  ⟨3323975,3627104⟩,
  ⟨3323934,3627068⟩,
  ⟨3323893,3627031⟩,
  ⟨3323852,3626995⟩,
  ⟨3323811,3626959⟩,
  ⟨3323770,3626923⟩,
  ⟨3323729,3626887⟩,
  ⟨3323688,3626851⟩,
  ⟨3323648,3626815⟩,
  ⟨3323607,3626779⟩,
  ⟨3323566,3626743⟩,
  ⟨3323525,3626707⟩,
  ⟨3323484,3626671⟩,
  ⟨3323443,3626635⟩,
  ⟨3323402,3626599⟩,
  ⟨3323362,3626563⟩,
  ⟨3323321,3626526⟩,
  ⟨3323280,3626490⟩,
  ⟨3323239,3626454⟩,
  ⟨3323198,3626418⟩,
  ⟨3323157,3626382⟩
]

theorem screenA247400Block14304_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14304 screenA247400Boundary14336 screenA247400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14304 screenA247400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13824_13888 : List CellEndpoint := screenA247400Rows13824_13856++screenA247400Rows13856_13888
theorem screenA247400Block13824_13888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13824 screenA247400Boundary13888 screenA247400Rows13824_13888 :=
  screenA247400Block13824_13856.append screenA247400Block13856_13888

def screenA247400Rows13888_13952 : List CellEndpoint := screenA247400Rows13888_13920++screenA247400Rows13920_13952
theorem screenA247400Block13888_13952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13888 screenA247400Boundary13952 screenA247400Rows13888_13952 :=
  screenA247400Block13888_13920.append screenA247400Block13920_13952

def screenA247400Rows13824_13952 : List CellEndpoint := screenA247400Rows13824_13888++screenA247400Rows13888_13952
theorem screenA247400Block13824_13952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13824 screenA247400Boundary13952 screenA247400Rows13824_13952 :=
  screenA247400Block13824_13888.append screenA247400Block13888_13952

def screenA247400Rows13952_14016 : List CellEndpoint := screenA247400Rows13952_13984++screenA247400Rows13984_14016
theorem screenA247400Block13952_14016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13952 screenA247400Boundary14016 screenA247400Rows13952_14016 :=
  screenA247400Block13952_13984.append screenA247400Block13984_14016

def screenA247400Rows14016_14080 : List CellEndpoint := screenA247400Rows14016_14048++screenA247400Rows14048_14080
theorem screenA247400Block14016_14080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14016 screenA247400Boundary14080 screenA247400Rows14016_14080 :=
  screenA247400Block14016_14048.append screenA247400Block14048_14080

def screenA247400Rows13952_14080 : List CellEndpoint := screenA247400Rows13952_14016++screenA247400Rows14016_14080
theorem screenA247400Block13952_14080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13952 screenA247400Boundary14080 screenA247400Rows13952_14080 :=
  screenA247400Block13952_14016.append screenA247400Block14016_14080

def screenA247400Rows13824_14080 : List CellEndpoint := screenA247400Rows13824_13952++screenA247400Rows13952_14080
theorem screenA247400Block13824_14080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13824 screenA247400Boundary14080 screenA247400Rows13824_14080 :=
  screenA247400Block13824_13952.append screenA247400Block13952_14080

def screenA247400Rows14080_14144 : List CellEndpoint := screenA247400Rows14080_14112++screenA247400Rows14112_14144
theorem screenA247400Block14080_14144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14080 screenA247400Boundary14144 screenA247400Rows14080_14144 :=
  screenA247400Block14080_14112.append screenA247400Block14112_14144

def screenA247400Rows14144_14208 : List CellEndpoint := screenA247400Rows14144_14176++screenA247400Rows14176_14208
theorem screenA247400Block14144_14208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14144 screenA247400Boundary14208 screenA247400Rows14144_14208 :=
  screenA247400Block14144_14176.append screenA247400Block14176_14208

def screenA247400Rows14080_14208 : List CellEndpoint := screenA247400Rows14080_14144++screenA247400Rows14144_14208
theorem screenA247400Block14080_14208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14080 screenA247400Boundary14208 screenA247400Rows14080_14208 :=
  screenA247400Block14080_14144.append screenA247400Block14144_14208

def screenA247400Rows14208_14272 : List CellEndpoint := screenA247400Rows14208_14240++screenA247400Rows14240_14272
theorem screenA247400Block14208_14272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14208 screenA247400Boundary14272 screenA247400Rows14208_14272 :=
  screenA247400Block14208_14240.append screenA247400Block14240_14272

def screenA247400Rows14272_14336 : List CellEndpoint := screenA247400Rows14272_14304++screenA247400Rows14304_14336
theorem screenA247400Block14272_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14272 screenA247400Boundary14336 screenA247400Rows14272_14336 :=
  screenA247400Block14272_14304.append screenA247400Block14304_14336

def screenA247400Rows14208_14336 : List CellEndpoint := screenA247400Rows14208_14272++screenA247400Rows14272_14336
theorem screenA247400Block14208_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14208 screenA247400Boundary14336 screenA247400Rows14208_14336 :=
  screenA247400Block14208_14272.append screenA247400Block14272_14336

def screenA247400Rows14080_14336 : List CellEndpoint := screenA247400Rows14080_14208++screenA247400Rows14208_14336
theorem screenA247400Block14080_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14080 screenA247400Boundary14336 screenA247400Rows14080_14336 :=
  screenA247400Block14080_14208.append screenA247400Block14208_14336

def screenA247400Rows13824_14336 : List CellEndpoint := screenA247400Rows13824_14080++screenA247400Rows14080_14336
theorem screenA247400Block13824_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13824 screenA247400Boundary14336 screenA247400Rows13824_14336 :=
  screenA247400Block13824_14080.append screenA247400Block14080_14336

end V8.RealModel.ScreenGrid
