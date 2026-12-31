import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows10752_10784 : List CellEndpoint := [
  ⟨3353168,3649994⟩,
  ⟨3353115,3649946⟩,
  ⟨3353062,3649898⟩,
  ⟨3353009,3649850⟩,
  ⟨3352956,3649803⟩,
  ⟨3352904,3649755⟩,
  ⟨3352851,3649707⟩,
  ⟨3352798,3649659⟩,
  ⟨3352745,3649612⟩,
  ⟨3352692,3649564⟩,
  ⟨3352639,3649516⟩,
  ⟨3352586,3649468⟩,
  ⟨3352533,3649421⟩,
  ⟨3352480,3649373⟩,
  ⟨3352427,3649325⟩,
  ⟨3352374,3649277⟩,
  ⟨3352321,3649230⟩,
  ⟨3352269,3649182⟩,
  ⟨3352216,3649134⟩,
  ⟨3352163,3649087⟩,
  ⟨3352110,3649039⟩,
  ⟨3352057,3648991⟩,
  ⟨3352004,3648944⟩,
  ⟨3351951,3648896⟩,
  ⟨3351898,3648848⟩,
  ⟨3351846,3648800⟩,
  ⟨3351793,3648753⟩,
  ⟨3351740,3648705⟩,
  ⟨3351687,3648657⟩,
  ⟨3351634,3648610⟩,
  ⟨3351581,3648562⟩,
  ⟨3351529,3648514⟩
]

theorem screenA156000Block10752_10784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10752 screenA156000Boundary10784 screenA156000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10752 screenA156000Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10784_10816 : List CellEndpoint := [
  ⟨3351476,3648467⟩,
  ⟨3351423,3648419⟩,
  ⟨3351370,3648371⟩,
  ⟨3351317,3648324⟩,
  ⟨3351264,3648276⟩,
  ⟨3351212,3648229⟩,
  ⟨3351159,3648181⟩,
  ⟨3351106,3648133⟩,
  ⟨3351053,3648086⟩,
  ⟨3351000,3648038⟩,
  ⟨3350948,3647990⟩,
  ⟨3350895,3647943⟩,
  ⟨3350842,3647895⟩,
  ⟨3350789,3647848⟩,
  ⟨3350736,3647800⟩,
  ⟨3350684,3647752⟩,
  ⟨3350631,3647705⟩,
  ⟨3350578,3647657⟩,
  ⟨3350525,3647610⟩,
  ⟨3350473,3647562⟩,
  ⟨3350420,3647514⟩,
  ⟨3350367,3647467⟩,
  ⟨3350314,3647419⟩,
  ⟨3350262,3647372⟩,
  ⟨3350209,3647324⟩,
  ⟨3350156,3647277⟩,
  ⟨3350103,3647229⟩,
  ⟨3350051,3647181⟩,
  ⟨3349998,3647134⟩,
  ⟨3349945,3647086⟩,
  ⟨3349892,3647039⟩,
  ⟨3349840,3646991⟩
]

theorem screenA156000Block10784_10816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10784 screenA156000Boundary10816 screenA156000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10784 screenA156000Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10816_10848 : List CellEndpoint := [
  ⟨3349787,3646944⟩,
  ⟨3349734,3646896⟩,
  ⟨3349682,3646849⟩,
  ⟨3349629,3646801⟩,
  ⟨3349576,3646754⟩,
  ⟨3349524,3646706⟩,
  ⟨3349471,3646659⟩,
  ⟨3349418,3646611⟩,
  ⟨3349366,3646564⟩,
  ⟨3349313,3646516⟩,
  ⟨3349260,3646469⟩,
  ⟨3349208,3646421⟩,
  ⟨3349155,3646374⟩,
  ⟨3349102,3646326⟩,
  ⟨3349050,3646279⟩,
  ⟨3348997,3646231⟩,
  ⟨3348944,3646184⟩,
  ⟨3348892,3646136⟩,
  ⟨3348839,3646089⟩,
  ⟨3348786,3646041⟩,
  ⟨3348734,3645994⟩,
  ⟨3348681,3645946⟩,
  ⟨3348628,3645899⟩,
  ⟨3348576,3645852⟩,
  ⟨3348523,3645804⟩,
  ⟨3348471,3645757⟩,
  ⟨3348418,3645709⟩,
  ⟨3348365,3645662⟩,
  ⟨3348313,3645614⟩,
  ⟨3348260,3645567⟩,
  ⟨3348208,3645520⟩,
  ⟨3348155,3645472⟩
]

theorem screenA156000Block10816_10848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10816 screenA156000Boundary10848 screenA156000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10816 screenA156000Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10848_10880 : List CellEndpoint := [
  ⟨3348102,3645425⟩,
  ⟨3348050,3645377⟩,
  ⟨3347997,3645330⟩,
  ⟨3347945,3645282⟩,
  ⟨3347892,3645235⟩,
  ⟨3347840,3645188⟩,
  ⟨3347787,3645140⟩,
  ⟨3347734,3645093⟩,
  ⟨3347682,3645046⟩,
  ⟨3347629,3644998⟩,
  ⟨3347577,3644951⟩,
  ⟨3347524,3644903⟩,
  ⟨3347472,3644856⟩,
  ⟨3347419,3644809⟩,
  ⟨3347367,3644761⟩,
  ⟨3347314,3644714⟩,
  ⟨3347262,3644667⟩,
  ⟨3347209,3644619⟩,
  ⟨3347157,3644572⟩,
  ⟨3347104,3644525⟩,
  ⟨3347051,3644477⟩,
  ⟨3346999,3644430⟩,
  ⟨3346946,3644383⟩,
  ⟨3346894,3644335⟩,
  ⟨3346841,3644288⟩,
  ⟨3346789,3644241⟩,
  ⟨3346736,3644193⟩,
  ⟨3346684,3644146⟩,
  ⟨3346632,3644099⟩,
  ⟨3346579,3644051⟩,
  ⟨3346527,3644004⟩,
  ⟨3346474,3643957⟩
]

theorem screenA156000Block10848_10880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10848 screenA156000Boundary10880 screenA156000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10848 screenA156000Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10880_10912 : List CellEndpoint := [
  ⟨3346422,3643910⟩,
  ⟨3346369,3643862⟩,
  ⟨3346317,3643815⟩,
  ⟨3346264,3643768⟩,
  ⟨3346212,3643720⟩,
  ⟨3346159,3643673⟩,
  ⟨3346107,3643626⟩,
  ⟨3346054,3643579⟩,
  ⟨3346002,3643531⟩,
  ⟨3345950,3643484⟩,
  ⟨3345897,3643437⟩,
  ⟨3345845,3643390⟩,
  ⟨3345792,3643342⟩,
  ⟨3345740,3643295⟩,
  ⟨3345687,3643248⟩,
  ⟨3345635,3643201⟩,
  ⟨3345583,3643153⟩,
  ⟨3345530,3643106⟩,
  ⟨3345478,3643059⟩,
  ⟨3345425,3643012⟩,
  ⟨3345373,3642965⟩,
  ⟨3345321,3642917⟩,
  ⟨3345268,3642870⟩,
  ⟨3345216,3642823⟩,
  ⟨3345163,3642776⟩,
  ⟨3345111,3642729⟩,
  ⟨3345059,3642681⟩,
  ⟨3345006,3642634⟩,
  ⟨3344954,3642587⟩,
  ⟨3344901,3642540⟩,
  ⟨3344849,3642493⟩,
  ⟨3344797,3642445⟩
]

theorem screenA156000Block10880_10912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10880 screenA156000Boundary10912 screenA156000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10880 screenA156000Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10912_10944 : List CellEndpoint := [
  ⟨3344744,3642398⟩,
  ⟨3344692,3642351⟩,
  ⟨3344640,3642304⟩,
  ⟨3344587,3642257⟩,
  ⟨3344535,3642210⟩,
  ⟨3344483,3642162⟩,
  ⟨3344430,3642115⟩,
  ⟨3344378,3642068⟩,
  ⟨3344326,3642021⟩,
  ⟨3344273,3641974⟩,
  ⟨3344221,3641927⟩,
  ⟨3344169,3641880⟩,
  ⟨3344116,3641833⟩,
  ⟨3344064,3641785⟩,
  ⟨3344012,3641738⟩,
  ⟨3343960,3641691⟩,
  ⟨3343907,3641644⟩,
  ⟨3343855,3641597⟩,
  ⟨3343803,3641550⟩,
  ⟨3343750,3641503⟩,
  ⟨3343698,3641456⟩,
  ⟨3343646,3641409⟩,
  ⟨3343594,3641362⟩,
  ⟨3343541,3641314⟩,
  ⟨3343489,3641267⟩,
  ⟨3343437,3641220⟩,
  ⟨3343385,3641173⟩,
  ⟨3343332,3641126⟩,
  ⟨3343280,3641079⟩,
  ⟨3343228,3641032⟩,
  ⟨3343176,3640985⟩,
  ⟨3343123,3640938⟩
]

theorem screenA156000Block10912_10944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10912 screenA156000Boundary10944 screenA156000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10912 screenA156000Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10944_10976 : List CellEndpoint := [
  ⟨3343071,3640891⟩,
  ⟨3343019,3640844⟩,
  ⟨3342967,3640797⟩,
  ⟨3342914,3640750⟩,
  ⟨3342862,3640703⟩,
  ⟨3342810,3640656⟩,
  ⟨3342758,3640609⟩,
  ⟨3342706,3640562⟩,
  ⟨3342653,3640515⟩,
  ⟨3342601,3640468⟩,
  ⟨3342549,3640421⟩,
  ⟨3342497,3640374⟩,
  ⟨3342445,3640327⟩,
  ⟨3342392,3640280⟩,
  ⟨3342340,3640233⟩,
  ⟨3342288,3640186⟩,
  ⟨3342236,3640139⟩,
  ⟨3342184,3640092⟩,
  ⟨3342132,3640045⟩,
  ⟨3342079,3639998⟩,
  ⟨3342027,3639951⟩,
  ⟨3341975,3639904⟩,
  ⟨3341923,3639857⟩,
  ⟨3341871,3639810⟩,
  ⟨3341819,3639763⟩,
  ⟨3341767,3639716⟩,
  ⟨3341714,3639669⟩,
  ⟨3341662,3639622⟩,
  ⟨3341610,3639575⟩,
  ⟨3341558,3639528⟩,
  ⟨3341506,3639481⟩,
  ⟨3341454,3639434⟩
]

theorem screenA156000Block10944_10976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10944 screenA156000Boundary10976 screenA156000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10944 screenA156000Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10976_11008 : List CellEndpoint := [
  ⟨3341402,3639387⟩,
  ⟨3341350,3639340⟩,
  ⟨3341297,3639293⟩,
  ⟨3341245,3639247⟩,
  ⟨3341193,3639200⟩,
  ⟨3341141,3639153⟩,
  ⟨3341089,3639106⟩,
  ⟨3341037,3639059⟩,
  ⟨3340985,3639012⟩,
  ⟨3340933,3638965⟩,
  ⟨3340881,3638918⟩,
  ⟨3340829,3638871⟩,
  ⟨3340777,3638824⟩,
  ⟨3340725,3638778⟩,
  ⟨3340672,3638731⟩,
  ⟨3340620,3638684⟩,
  ⟨3340568,3638637⟩,
  ⟨3340516,3638590⟩,
  ⟨3340464,3638543⟩,
  ⟨3340412,3638496⟩,
  ⟨3340360,3638450⟩,
  ⟨3340308,3638403⟩,
  ⟨3340256,3638356⟩,
  ⟨3340204,3638309⟩,
  ⟨3340152,3638262⟩,
  ⟨3340100,3638215⟩,
  ⟨3340048,3638169⟩,
  ⟨3339996,3638122⟩,
  ⟨3339944,3638075⟩,
  ⟨3339892,3638028⟩,
  ⟨3339840,3637981⟩,
  ⟨3339788,3637934⟩
]

theorem screenA156000Block10976_11008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10976 screenA156000Boundary11008 screenA156000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 10976 screenA156000Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11008_11040 : List CellEndpoint := [
  ⟨3339736,3637888⟩,
  ⟨3339684,3637841⟩,
  ⟨3339632,3637794⟩,
  ⟨3339580,3637747⟩,
  ⟨3339528,3637700⟩,
  ⟨3339476,3637654⟩,
  ⟨3339424,3637607⟩,
  ⟨3339372,3637560⟩,
  ⟨3339320,3637513⟩,
  ⟨3339268,3637467⟩,
  ⟨3339216,3637420⟩,
  ⟨3339164,3637373⟩,
  ⟨3339112,3637326⟩,
  ⟨3339060,3637279⟩,
  ⟨3339008,3637233⟩,
  ⟨3338956,3637186⟩,
  ⟨3338904,3637139⟩,
  ⟨3338852,3637092⟩,
  ⟨3338800,3637046⟩,
  ⟨3338749,3636999⟩,
  ⟨3338697,3636952⟩,
  ⟨3338645,3636905⟩,
  ⟨3338593,3636859⟩,
  ⟨3338541,3636812⟩,
  ⟨3338489,3636765⟩,
  ⟨3338437,3636719⟩,
  ⟨3338385,3636672⟩,
  ⟨3338333,3636625⟩,
  ⟨3338281,3636578⟩,
  ⟨3338229,3636532⟩,
  ⟨3338178,3636485⟩,
  ⟨3338126,3636438⟩
]

theorem screenA156000Block11008_11040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11008 screenA156000Boundary11040 screenA156000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11008 screenA156000Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11040_11072 : List CellEndpoint := [
  ⟨3338074,3636392⟩,
  ⟨3338022,3636345⟩,
  ⟨3337970,3636298⟩,
  ⟨3337918,3636252⟩,
  ⟨3337866,3636205⟩,
  ⟨3337814,3636158⟩,
  ⟨3337763,3636112⟩,
  ⟨3337711,3636065⟩,
  ⟨3337659,3636018⟩,
  ⟨3337607,3635972⟩,
  ⟨3337555,3635925⟩,
  ⟨3337503,3635878⟩,
  ⟨3337451,3635832⟩,
  ⟨3337400,3635785⟩,
  ⟨3337348,3635738⟩,
  ⟨3337296,3635692⟩,
  ⟨3337244,3635645⟩,
  ⟨3337192,3635599⟩,
  ⟨3337141,3635552⟩,
  ⟨3337089,3635505⟩,
  ⟨3337037,3635459⟩,
  ⟨3336985,3635412⟩,
  ⟨3336933,3635365⟩,
  ⟨3336881,3635319⟩,
  ⟨3336830,3635272⟩,
  ⟨3336778,3635226⟩,
  ⟨3336726,3635179⟩,
  ⟨3336674,3635132⟩,
  ⟨3336622,3635086⟩,
  ⟨3336571,3635039⟩,
  ⟨3336519,3634993⟩,
  ⟨3336467,3634946⟩
]

theorem screenA156000Block11040_11072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11040 screenA156000Boundary11072 screenA156000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11040 screenA156000Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11072_11104 : List CellEndpoint := [
  ⟨3336415,3634900⟩,
  ⟨3336364,3634853⟩,
  ⟨3336312,3634806⟩,
  ⟨3336260,3634760⟩,
  ⟨3336208,3634713⟩,
  ⟨3336157,3634667⟩,
  ⟨3336105,3634620⟩,
  ⟨3336053,3634574⟩,
  ⟨3336001,3634527⟩,
  ⟨3335950,3634481⟩,
  ⟨3335898,3634434⟩,
  ⟨3335846,3634388⟩,
  ⟨3335794,3634341⟩,
  ⟨3335743,3634294⟩,
  ⟨3335691,3634248⟩,
  ⟨3335639,3634201⟩,
  ⟨3335588,3634155⟩,
  ⟨3335536,3634108⟩,
  ⟨3335484,3634062⟩,
  ⟨3335433,3634015⟩,
  ⟨3335381,3633969⟩,
  ⟨3335329,3633922⟩,
  ⟨3335277,3633876⟩,
  ⟨3335226,3633829⟩,
  ⟨3335174,3633783⟩,
  ⟨3335122,3633736⟩,
  ⟨3335071,3633690⟩,
  ⟨3335019,3633644⟩,
  ⟨3334967,3633597⟩,
  ⟨3334916,3633551⟩,
  ⟨3334864,3633504⟩,
  ⟨3334812,3633458⟩
]

theorem screenA156000Block11072_11104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11072 screenA156000Boundary11104 screenA156000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11072 screenA156000Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11104_11136 : List CellEndpoint := [
  ⟨3334761,3633411⟩,
  ⟨3334709,3633365⟩,
  ⟨3334657,3633318⟩,
  ⟨3334606,3633272⟩,
  ⟨3334554,3633225⟩,
  ⟨3334502,3633179⟩,
  ⟨3334451,3633133⟩,
  ⟨3334399,3633086⟩,
  ⟨3334348,3633040⟩,
  ⟨3334296,3632993⟩,
  ⟨3334244,3632947⟩,
  ⟨3334193,3632900⟩,
  ⟨3334141,3632854⟩,
  ⟨3334090,3632808⟩,
  ⟨3334038,3632761⟩,
  ⟨3333986,3632715⟩,
  ⟨3333935,3632668⟩,
  ⟨3333883,3632622⟩,
  ⟨3333832,3632576⟩,
  ⟨3333780,3632529⟩,
  ⟨3333728,3632483⟩,
  ⟨3333677,3632437⟩,
  ⟨3333625,3632390⟩,
  ⟨3333574,3632344⟩,
  ⟨3333522,3632297⟩,
  ⟨3333471,3632251⟩,
  ⟨3333419,3632205⟩,
  ⟨3333367,3632158⟩,
  ⟨3333316,3632112⟩,
  ⟨3333264,3632066⟩,
  ⟨3333213,3632019⟩,
  ⟨3333161,3631973⟩
]

theorem screenA156000Block11104_11136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11104 screenA156000Boundary11136 screenA156000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11104 screenA156000Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11136_11168 : List CellEndpoint := [
  ⟨3333110,3631927⟩,
  ⟨3333058,3631880⟩,
  ⟨3333007,3631834⟩,
  ⟨3332955,3631788⟩,
  ⟨3332904,3631741⟩,
  ⟨3332852,3631695⟩,
  ⟨3332801,3631649⟩,
  ⟨3332749,3631602⟩,
  ⟨3332698,3631556⟩,
  ⟨3332646,3631510⟩,
  ⟨3332595,3631463⟩,
  ⟨3332543,3631417⟩,
  ⟨3332492,3631371⟩,
  ⟨3332440,3631325⟩,
  ⟨3332389,3631278⟩,
  ⟨3332337,3631232⟩,
  ⟨3332286,3631186⟩,
  ⟨3332234,3631139⟩,
  ⟨3332183,3631093⟩,
  ⟨3332131,3631047⟩,
  ⟨3332080,3631001⟩,
  ⟨3332028,3630954⟩,
  ⟨3331977,3630908⟩,
  ⟨3331925,3630862⟩,
  ⟨3331874,3630816⟩,
  ⟨3331823,3630769⟩,
  ⟨3331771,3630723⟩,
  ⟨3331720,3630677⟩,
  ⟨3331668,3630631⟩,
  ⟨3331617,3630584⟩,
  ⟨3331565,3630538⟩,
  ⟨3331514,3630492⟩
]

theorem screenA156000Block11136_11168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11136 screenA156000Boundary11168 screenA156000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11136 screenA156000Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11168_11200 : List CellEndpoint := [
  ⟨3331462,3630446⟩,
  ⟨3331411,3630400⟩,
  ⟨3331360,3630353⟩,
  ⟨3331308,3630307⟩,
  ⟨3331257,3630261⟩,
  ⟨3331205,3630215⟩,
  ⟨3331154,3630168⟩,
  ⟨3331103,3630122⟩,
  ⟨3331051,3630076⟩,
  ⟨3331000,3630030⟩,
  ⟨3330948,3629984⟩,
  ⟨3330897,3629938⟩,
  ⟨3330846,3629891⟩,
  ⟨3330794,3629845⟩,
  ⟨3330743,3629799⟩,
  ⟨3330691,3629753⟩,
  ⟨3330640,3629707⟩,
  ⟨3330589,3629661⟩,
  ⟨3330537,3629614⟩,
  ⟨3330486,3629568⟩,
  ⟨3330435,3629522⟩,
  ⟨3330383,3629476⟩,
  ⟨3330332,3629430⟩,
  ⟨3330281,3629384⟩,
  ⟨3330229,3629337⟩,
  ⟨3330178,3629291⟩,
  ⟨3330127,3629245⟩,
  ⟨3330075,3629199⟩,
  ⟨3330024,3629153⟩,
  ⟨3329973,3629107⟩,
  ⟨3329921,3629061⟩,
  ⟨3329870,3629015⟩
]

theorem screenA156000Block11168_11200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11168 screenA156000Boundary11200 screenA156000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11168 screenA156000Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11200_11232 : List CellEndpoint := [
  ⟨3329819,3628969⟩,
  ⟨3329767,3628922⟩,
  ⟨3329716,3628876⟩,
  ⟨3329665,3628830⟩,
  ⟨3329613,3628784⟩,
  ⟨3329562,3628738⟩,
  ⟨3329511,3628692⟩,
  ⟨3329459,3628646⟩,
  ⟨3329408,3628600⟩,
  ⟨3329357,3628554⟩,
  ⟨3329306,3628508⟩,
  ⟨3329254,3628462⟩,
  ⟨3329203,3628416⟩,
  ⟨3329152,3628369⟩,
  ⟨3329101,3628323⟩,
  ⟨3329049,3628277⟩,
  ⟨3328998,3628231⟩,
  ⟨3328947,3628185⟩,
  ⟨3328896,3628139⟩,
  ⟨3328844,3628093⟩,
  ⟨3328793,3628047⟩,
  ⟨3328742,3628001⟩,
  ⟨3328691,3627955⟩,
  ⟨3328639,3627909⟩,
  ⟨3328588,3627863⟩,
  ⟨3328537,3627817⟩,
  ⟨3328486,3627771⟩,
  ⟨3328434,3627725⟩,
  ⟨3328383,3627679⟩,
  ⟨3328332,3627633⟩,
  ⟨3328281,3627587⟩,
  ⟨3328230,3627541⟩
]

theorem screenA156000Block11200_11232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11200 screenA156000Boundary11232 screenA156000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11200 screenA156000Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows11232_11264 : List CellEndpoint := [
  ⟨3328178,3627495⟩,
  ⟨3328127,3627449⟩,
  ⟨3328076,3627403⟩,
  ⟨3328025,3627357⟩,
  ⟨3327974,3627311⟩,
  ⟨3327922,3627265⟩,
  ⟨3327871,3627219⟩,
  ⟨3327820,3627173⟩,
  ⟨3327769,3627127⟩,
  ⟨3327718,3627081⟩,
  ⟨3327667,3627035⟩,
  ⟨3327615,3626989⟩,
  ⟨3327564,3626943⟩,
  ⟨3327513,3626897⟩,
  ⟨3327462,3626852⟩,
  ⟨3327411,3626806⟩,
  ⟨3327360,3626760⟩,
  ⟨3327308,3626714⟩,
  ⟨3327257,3626668⟩,
  ⟨3327206,3626622⟩,
  ⟨3327155,3626576⟩,
  ⟨3327104,3626530⟩,
  ⟨3327053,3626484⟩,
  ⟨3327002,3626438⟩,
  ⟨3326951,3626392⟩,
  ⟨3326899,3626346⟩,
  ⟨3326848,3626301⟩,
  ⟨3326797,3626255⟩,
  ⟨3326746,3626209⟩,
  ⟨3326695,3626163⟩,
  ⟨3326644,3626117⟩,
  ⟨3326593,3626071⟩
]

theorem screenA156000Block11232_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11232 screenA156000Boundary11264 screenA156000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 11232 screenA156000Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows10752_10816 : List CellEndpoint := screenA156000Rows10752_10784++screenA156000Rows10784_10816
theorem screenA156000Block10752_10816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10752 screenA156000Boundary10816 screenA156000Rows10752_10816 :=
  screenA156000Block10752_10784.append screenA156000Block10784_10816

def screenA156000Rows10816_10880 : List CellEndpoint := screenA156000Rows10816_10848++screenA156000Rows10848_10880
theorem screenA156000Block10816_10880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10816 screenA156000Boundary10880 screenA156000Rows10816_10880 :=
  screenA156000Block10816_10848.append screenA156000Block10848_10880

def screenA156000Rows10752_10880 : List CellEndpoint := screenA156000Rows10752_10816++screenA156000Rows10816_10880
theorem screenA156000Block10752_10880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10752 screenA156000Boundary10880 screenA156000Rows10752_10880 :=
  screenA156000Block10752_10816.append screenA156000Block10816_10880

def screenA156000Rows10880_10944 : List CellEndpoint := screenA156000Rows10880_10912++screenA156000Rows10912_10944
theorem screenA156000Block10880_10944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10880 screenA156000Boundary10944 screenA156000Rows10880_10944 :=
  screenA156000Block10880_10912.append screenA156000Block10912_10944

def screenA156000Rows10944_11008 : List CellEndpoint := screenA156000Rows10944_10976++screenA156000Rows10976_11008
theorem screenA156000Block10944_11008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10944 screenA156000Boundary11008 screenA156000Rows10944_11008 :=
  screenA156000Block10944_10976.append screenA156000Block10976_11008

def screenA156000Rows10880_11008 : List CellEndpoint := screenA156000Rows10880_10944++screenA156000Rows10944_11008
theorem screenA156000Block10880_11008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10880 screenA156000Boundary11008 screenA156000Rows10880_11008 :=
  screenA156000Block10880_10944.append screenA156000Block10944_11008

def screenA156000Rows10752_11008 : List CellEndpoint := screenA156000Rows10752_10880++screenA156000Rows10880_11008
theorem screenA156000Block10752_11008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10752 screenA156000Boundary11008 screenA156000Rows10752_11008 :=
  screenA156000Block10752_10880.append screenA156000Block10880_11008

def screenA156000Rows11008_11072 : List CellEndpoint := screenA156000Rows11008_11040++screenA156000Rows11040_11072
theorem screenA156000Block11008_11072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11008 screenA156000Boundary11072 screenA156000Rows11008_11072 :=
  screenA156000Block11008_11040.append screenA156000Block11040_11072

def screenA156000Rows11072_11136 : List CellEndpoint := screenA156000Rows11072_11104++screenA156000Rows11104_11136
theorem screenA156000Block11072_11136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11072 screenA156000Boundary11136 screenA156000Rows11072_11136 :=
  screenA156000Block11072_11104.append screenA156000Block11104_11136

def screenA156000Rows11008_11136 : List CellEndpoint := screenA156000Rows11008_11072++screenA156000Rows11072_11136
theorem screenA156000Block11008_11136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11008 screenA156000Boundary11136 screenA156000Rows11008_11136 :=
  screenA156000Block11008_11072.append screenA156000Block11072_11136

def screenA156000Rows11136_11200 : List CellEndpoint := screenA156000Rows11136_11168++screenA156000Rows11168_11200
theorem screenA156000Block11136_11200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11136 screenA156000Boundary11200 screenA156000Rows11136_11200 :=
  screenA156000Block11136_11168.append screenA156000Block11168_11200

def screenA156000Rows11200_11264 : List CellEndpoint := screenA156000Rows11200_11232++screenA156000Rows11232_11264
theorem screenA156000Block11200_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11200 screenA156000Boundary11264 screenA156000Rows11200_11264 :=
  screenA156000Block11200_11232.append screenA156000Block11232_11264

def screenA156000Rows11136_11264 : List CellEndpoint := screenA156000Rows11136_11200++screenA156000Rows11200_11264
theorem screenA156000Block11136_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11136 screenA156000Boundary11264 screenA156000Rows11136_11264 :=
  screenA156000Block11136_11200.append screenA156000Block11200_11264

def screenA156000Rows11008_11264 : List CellEndpoint := screenA156000Rows11008_11136++screenA156000Rows11136_11264
theorem screenA156000Block11008_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11008 screenA156000Boundary11264 screenA156000Rows11008_11264 :=
  screenA156000Block11008_11136.append screenA156000Block11136_11264

def screenA156000Rows10752_11264 : List CellEndpoint := screenA156000Rows10752_11008++screenA156000Rows11008_11264
theorem screenA156000Block10752_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10752 screenA156000Boundary11264 screenA156000Rows10752_11264 :=
  screenA156000Block10752_11008.append screenA156000Block11008_11264

end V8.RealModel.ScreenGrid
