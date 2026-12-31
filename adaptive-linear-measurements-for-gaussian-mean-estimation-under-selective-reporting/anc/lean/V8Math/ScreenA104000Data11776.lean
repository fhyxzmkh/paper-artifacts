import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows11776_11808 : List CellEndpoint := [
  ⟨3175813,3488266⟩,
  ⟨3175761,3488220⟩,
  ⟨3175710,3488175⟩,
  ⟨3175659,3488129⟩,
  ⟨3175608,3488084⟩,
  ⟨3175556,3488039⟩,
  ⟨3175505,3487993⟩,
  ⟨3175454,3487948⟩,
  ⟨3175403,3487903⟩,
  ⟨3175351,3487857⟩,
  ⟨3175300,3487812⟩,
  ⟨3175249,3487766⟩,
  ⟨3175198,3487721⟩,
  ⟨3175146,3487676⟩,
  ⟨3175095,3487630⟩,
  ⟨3175044,3487585⟩,
  ⟨3174993,3487540⟩,
  ⟨3174941,3487494⟩,
  ⟨3174890,3487449⟩,
  ⟨3174839,3487404⟩,
  ⟨3174788,3487358⟩,
  ⟨3174736,3487313⟩,
  ⟨3174685,3487268⟩,
  ⟨3174634,3487222⟩,
  ⟨3174583,3487177⟩,
  ⟨3174532,3487132⟩,
  ⟨3174480,3487086⟩,
  ⟨3174429,3487041⟩,
  ⟨3174378,3486996⟩,
  ⟨3174327,3486950⟩,
  ⟨3174276,3486905⟩,
  ⟨3174224,3486860⟩
]

theorem screenA104000Block11776_11808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11776 screenA104000Boundary11808 screenA104000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11776 screenA104000Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11808_11840 : List CellEndpoint := [
  ⟨3174173,3486814⟩,
  ⟨3174122,3486769⟩,
  ⟨3174071,3486724⟩,
  ⟨3174020,3486678⟩,
  ⟨3173968,3486633⟩,
  ⟨3173917,3486588⟩,
  ⟨3173866,3486543⟩,
  ⟨3173815,3486497⟩,
  ⟨3173764,3486452⟩,
  ⟨3173713,3486407⟩,
  ⟨3173662,3486362⟩,
  ⟨3173610,3486316⟩,
  ⟨3173559,3486271⟩,
  ⟨3173508,3486226⟩,
  ⟨3173457,3486180⟩,
  ⟨3173406,3486135⟩,
  ⟨3173355,3486090⟩,
  ⟨3173304,3486045⟩,
  ⟨3173252,3485999⟩,
  ⟨3173201,3485954⟩,
  ⟨3173150,3485909⟩,
  ⟨3173099,3485864⟩,
  ⟨3173048,3485819⟩,
  ⟨3172997,3485773⟩,
  ⟨3172946,3485728⟩,
  ⟨3172895,3485683⟩,
  ⟨3172844,3485638⟩,
  ⟨3172792,3485592⟩,
  ⟨3172741,3485547⟩,
  ⟨3172690,3485502⟩,
  ⟨3172639,3485457⟩,
  ⟨3172588,3485412⟩
]

theorem screenA104000Block11808_11840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11808 screenA104000Boundary11840 screenA104000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11808 screenA104000Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11840_11872 : List CellEndpoint := [
  ⟨3172537,3485366⟩,
  ⟨3172486,3485321⟩,
  ⟨3172435,3485276⟩,
  ⟨3172384,3485231⟩,
  ⟨3172333,3485186⟩,
  ⟨3172282,3485141⟩,
  ⟨3172231,3485095⟩,
  ⟨3172180,3485050⟩,
  ⟨3172128,3485005⟩,
  ⟨3172077,3484960⟩,
  ⟨3172026,3484915⟩,
  ⟨3171975,3484869⟩,
  ⟨3171924,3484824⟩,
  ⟨3171873,3484779⟩,
  ⟨3171822,3484734⟩,
  ⟨3171771,3484689⟩,
  ⟨3171720,3484644⟩,
  ⟨3171669,3484599⟩,
  ⟨3171618,3484553⟩,
  ⟨3171567,3484508⟩,
  ⟨3171516,3484463⟩,
  ⟨3171465,3484418⟩,
  ⟨3171414,3484373⟩,
  ⟨3171363,3484328⟩,
  ⟨3171312,3484283⟩,
  ⟨3171261,3484238⟩,
  ⟨3171210,3484192⟩,
  ⟨3171159,3484147⟩,
  ⟨3171108,3484102⟩,
  ⟨3171057,3484057⟩,
  ⟨3171006,3484012⟩,
  ⟨3170955,3483967⟩
]

theorem screenA104000Block11840_11872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11840 screenA104000Boundary11872 screenA104000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11840 screenA104000Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11872_11904 : List CellEndpoint := [
  ⟨3170904,3483922⟩,
  ⟨3170853,3483877⟩,
  ⟨3170802,3483832⟩,
  ⟨3170751,3483787⟩,
  ⟨3170700,3483742⟩,
  ⟨3170649,3483696⟩,
  ⟨3170598,3483651⟩,
  ⟨3170547,3483606⟩,
  ⟨3170496,3483561⟩,
  ⟨3170445,3483516⟩,
  ⟨3170394,3483471⟩,
  ⟨3170343,3483426⟩,
  ⟨3170292,3483381⟩,
  ⟨3170241,3483336⟩,
  ⟨3170191,3483291⟩,
  ⟨3170140,3483246⟩,
  ⟨3170089,3483201⟩,
  ⟨3170038,3483156⟩,
  ⟨3169987,3483111⟩,
  ⟨3169936,3483066⟩,
  ⟨3169885,3483021⟩,
  ⟨3169834,3482976⟩,
  ⟨3169783,3482931⟩,
  ⟨3169732,3482886⟩,
  ⟨3169681,3482841⟩,
  ⟨3169630,3482796⟩,
  ⟨3169580,3482751⟩,
  ⟨3169529,3482706⟩,
  ⟨3169478,3482661⟩,
  ⟨3169427,3482616⟩,
  ⟨3169376,3482571⟩,
  ⟨3169325,3482526⟩
]

theorem screenA104000Block11872_11904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11872 screenA104000Boundary11904 screenA104000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11872 screenA104000Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11904_11936 : List CellEndpoint := [
  ⟨3169274,3482481⟩,
  ⟨3169223,3482436⟩,
  ⟨3169172,3482391⟩,
  ⟨3169122,3482346⟩,
  ⟨3169071,3482301⟩,
  ⟨3169020,3482256⟩,
  ⟨3168969,3482211⟩,
  ⟨3168918,3482166⟩,
  ⟨3168867,3482121⟩,
  ⟨3168816,3482076⟩,
  ⟨3168766,3482031⟩,
  ⟨3168715,3481986⟩,
  ⟨3168664,3481941⟩,
  ⟨3168613,3481896⟩,
  ⟨3168562,3481851⟩,
  ⟨3168511,3481806⟩,
  ⟨3168461,3481761⟩,
  ⟨3168410,3481716⟩,
  ⟨3168359,3481672⟩,
  ⟨3168308,3481627⟩,
  ⟨3168257,3481582⟩,
  ⟨3168206,3481537⟩,
  ⟨3168156,3481492⟩,
  ⟨3168105,3481447⟩,
  ⟨3168054,3481402⟩,
  ⟨3168003,3481357⟩,
  ⟨3167952,3481312⟩,
  ⟨3167902,3481267⟩,
  ⟨3167851,3481222⟩,
  ⟨3167800,3481178⟩,
  ⟨3167749,3481133⟩,
  ⟨3167699,3481088⟩
]

theorem screenA104000Block11904_11936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11904 screenA104000Boundary11936 screenA104000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11904 screenA104000Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11936_11968 : List CellEndpoint := [
  ⟨3167648,3481043⟩,
  ⟨3167597,3480998⟩,
  ⟨3167546,3480953⟩,
  ⟨3167495,3480908⟩,
  ⟨3167445,3480863⟩,
  ⟨3167394,3480819⟩,
  ⟨3167343,3480774⟩,
  ⟨3167292,3480729⟩,
  ⟨3167242,3480684⟩,
  ⟨3167191,3480639⟩,
  ⟨3167140,3480594⟩,
  ⟨3167089,3480549⟩,
  ⟨3167039,3480505⟩,
  ⟨3166988,3480460⟩,
  ⟨3166937,3480415⟩,
  ⟨3166886,3480370⟩,
  ⟨3166836,3480325⟩,
  ⟨3166785,3480280⟩,
  ⟨3166734,3480236⟩,
  ⟨3166684,3480191⟩,
  ⟨3166633,3480146⟩,
  ⟨3166582,3480101⟩,
  ⟨3166531,3480056⟩,
  ⟨3166481,3480012⟩,
  ⟨3166430,3479967⟩,
  ⟨3166379,3479922⟩,
  ⟨3166329,3479877⟩,
  ⟨3166278,3479832⟩,
  ⟨3166227,3479788⟩,
  ⟨3166177,3479743⟩,
  ⟨3166126,3479698⟩,
  ⟨3166075,3479653⟩
]

theorem screenA104000Block11936_11968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11936 screenA104000Boundary11968 screenA104000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11936 screenA104000Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11968_12000 : List CellEndpoint := [
  ⟨3166025,3479608⟩,
  ⟨3165974,3479564⟩,
  ⟨3165923,3479519⟩,
  ⟨3165872,3479474⟩,
  ⟨3165822,3479429⟩,
  ⟨3165771,3479385⟩,
  ⟨3165720,3479340⟩,
  ⟨3165670,3479295⟩,
  ⟨3165619,3479250⟩,
  ⟨3165569,3479206⟩,
  ⟨3165518,3479161⟩,
  ⟨3165467,3479116⟩,
  ⟨3165417,3479071⟩,
  ⟨3165366,3479027⟩,
  ⟨3165315,3478982⟩,
  ⟨3165265,3478937⟩,
  ⟨3165214,3478892⟩,
  ⟨3165163,3478848⟩,
  ⟨3165113,3478803⟩,
  ⟨3165062,3478758⟩,
  ⟨3165011,3478714⟩,
  ⟨3164961,3478669⟩,
  ⟨3164910,3478624⟩,
  ⟨3164860,3478579⟩,
  ⟨3164809,3478535⟩,
  ⟨3164758,3478490⟩,
  ⟨3164708,3478445⟩,
  ⟨3164657,3478401⟩,
  ⟨3164607,3478356⟩,
  ⟨3164556,3478311⟩,
  ⟨3164505,3478267⟩,
  ⟨3164455,3478222⟩
]

theorem screenA104000Block11968_12000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11968 screenA104000Boundary12000 screenA104000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11968 screenA104000Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12000_12032 : List CellEndpoint := [
  ⟨3164404,3478177⟩,
  ⟨3164354,3478133⟩,
  ⟨3164303,3478088⟩,
  ⟨3164253,3478043⟩,
  ⟨3164202,3477999⟩,
  ⟨3164151,3477954⟩,
  ⟨3164101,3477909⟩,
  ⟨3164050,3477865⟩,
  ⟨3164000,3477820⟩,
  ⟨3163949,3477775⟩,
  ⟨3163899,3477731⟩,
  ⟨3163848,3477686⟩,
  ⟨3163797,3477641⟩,
  ⟨3163747,3477597⟩,
  ⟨3163696,3477552⟩,
  ⟨3163646,3477507⟩,
  ⟨3163595,3477463⟩,
  ⟨3163545,3477418⟩,
  ⟨3163494,3477374⟩,
  ⟨3163444,3477329⟩,
  ⟨3163393,3477284⟩,
  ⟨3163343,3477240⟩,
  ⟨3163292,3477195⟩,
  ⟨3163242,3477151⟩,
  ⟨3163191,3477106⟩,
  ⟨3163141,3477061⟩,
  ⟨3163090,3477017⟩,
  ⟨3163040,3476972⟩,
  ⟨3162989,3476928⟩,
  ⟨3162939,3476883⟩,
  ⟨3162888,3476838⟩,
  ⟨3162838,3476794⟩
]

theorem screenA104000Block12000_12032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12000 screenA104000Boundary12032 screenA104000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12000 screenA104000Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12032_12064 : List CellEndpoint := [
  ⟨3162787,3476749⟩,
  ⟨3162737,3476705⟩,
  ⟨3162686,3476660⟩,
  ⟨3162636,3476616⟩,
  ⟨3162585,3476571⟩,
  ⟨3162535,3476527⟩,
  ⟨3162485,3476482⟩,
  ⟨3162434,3476437⟩,
  ⟨3162384,3476393⟩,
  ⟨3162333,3476348⟩,
  ⟨3162283,3476304⟩,
  ⟨3162232,3476259⟩,
  ⟨3162182,3476215⟩,
  ⟨3162131,3476170⟩,
  ⟨3162081,3476126⟩,
  ⟨3162031,3476081⟩,
  ⟨3161980,3476037⟩,
  ⟨3161930,3475992⟩,
  ⟨3161879,3475948⟩,
  ⟨3161829,3475903⟩,
  ⟨3161778,3475859⟩,
  ⟨3161728,3475814⟩,
  ⟨3161678,3475770⟩,
  ⟨3161627,3475725⟩,
  ⟨3161577,3475681⟩,
  ⟨3161526,3475636⟩,
  ⟨3161476,3475592⟩,
  ⟨3161426,3475547⟩,
  ⟨3161375,3475503⟩,
  ⟨3161325,3475458⟩,
  ⟨3161274,3475414⟩,
  ⟨3161224,3475369⟩
]

theorem screenA104000Block12032_12064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12032 screenA104000Boundary12064 screenA104000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12032 screenA104000Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12064_12096 : List CellEndpoint := [
  ⟨3161174,3475325⟩,
  ⟨3161123,3475280⟩,
  ⟨3161073,3475236⟩,
  ⟨3161023,3475191⟩,
  ⟨3160972,3475147⟩,
  ⟨3160922,3475102⟩,
  ⟨3160871,3475058⟩,
  ⟨3160821,3475014⟩,
  ⟨3160771,3474969⟩,
  ⟨3160720,3474925⟩,
  ⟨3160670,3474880⟩,
  ⟨3160620,3474836⟩,
  ⟨3160569,3474791⟩,
  ⟨3160519,3474747⟩,
  ⟨3160469,3474702⟩,
  ⟨3160418,3474658⟩,
  ⟨3160368,3474614⟩,
  ⟨3160318,3474569⟩,
  ⟨3160267,3474525⟩,
  ⟨3160217,3474480⟩,
  ⟨3160167,3474436⟩,
  ⟨3160116,3474392⟩,
  ⟨3160066,3474347⟩,
  ⟨3160016,3474303⟩,
  ⟨3159965,3474258⟩,
  ⟨3159915,3474214⟩,
  ⟨3159865,3474170⟩,
  ⟨3159815,3474125⟩,
  ⟨3159764,3474081⟩,
  ⟨3159714,3474036⟩,
  ⟨3159664,3473992⟩,
  ⟨3159613,3473948⟩
]

theorem screenA104000Block12064_12096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12064 screenA104000Boundary12096 screenA104000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12064 screenA104000Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12096_12128 : List CellEndpoint := [
  ⟨3159563,3473903⟩,
  ⟨3159513,3473859⟩,
  ⟨3159463,3473815⟩,
  ⟨3159412,3473770⟩,
  ⟨3159362,3473726⟩,
  ⟨3159312,3473682⟩,
  ⟨3159261,3473637⟩,
  ⟨3159211,3473593⟩,
  ⟨3159161,3473549⟩,
  ⟨3159111,3473504⟩,
  ⟨3159060,3473460⟩,
  ⟨3159010,3473416⟩,
  ⟨3158960,3473371⟩,
  ⟨3158910,3473327⟩,
  ⟨3158859,3473283⟩,
  ⟨3158809,3473238⟩,
  ⟨3158759,3473194⟩,
  ⟨3158709,3473150⟩,
  ⟨3158658,3473105⟩,
  ⟨3158608,3473061⟩,
  ⟨3158558,3473017⟩,
  ⟨3158508,3472972⟩,
  ⟨3158458,3472928⟩,
  ⟨3158407,3472884⟩,
  ⟨3158357,3472839⟩,
  ⟨3158307,3472795⟩,
  ⟨3158257,3472751⟩,
  ⟨3158206,3472707⟩,
  ⟨3158156,3472662⟩,
  ⟨3158106,3472618⟩,
  ⟨3158056,3472574⟩,
  ⟨3158006,3472530⟩
]

theorem screenA104000Block12096_12128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12096 screenA104000Boundary12128 screenA104000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12096 screenA104000Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12128_12160 : List CellEndpoint := [
  ⟨3157956,3472485⟩,
  ⟨3157905,3472441⟩,
  ⟨3157855,3472397⟩,
  ⟨3157805,3472352⟩,
  ⟨3157755,3472308⟩,
  ⟨3157705,3472264⟩,
  ⟨3157654,3472220⟩,
  ⟨3157604,3472175⟩,
  ⟨3157554,3472131⟩,
  ⟨3157504,3472087⟩,
  ⟨3157454,3472043⟩,
  ⟨3157404,3471999⟩,
  ⟨3157354,3471954⟩,
  ⟨3157303,3471910⟩,
  ⟨3157253,3471866⟩,
  ⟨3157203,3471822⟩,
  ⟨3157153,3471777⟩,
  ⟨3157103,3471733⟩,
  ⟨3157053,3471689⟩,
  ⟨3157003,3471645⟩,
  ⟨3156952,3471601⟩,
  ⟨3156902,3471556⟩,
  ⟨3156852,3471512⟩,
  ⟨3156802,3471468⟩,
  ⟨3156752,3471424⟩,
  ⟨3156702,3471380⟩,
  ⟨3156652,3471335⟩,
  ⟨3156602,3471291⟩,
  ⟨3156552,3471247⟩,
  ⟨3156501,3471203⟩,
  ⟨3156451,3471159⟩,
  ⟨3156401,3471115⟩
]

theorem screenA104000Block12128_12160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12128 screenA104000Boundary12160 screenA104000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12128 screenA104000Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12160_12192 : List CellEndpoint := [
  ⟨3156351,3471070⟩,
  ⟨3156301,3471026⟩,
  ⟨3156251,3470982⟩,
  ⟨3156201,3470938⟩,
  ⟨3156151,3470894⟩,
  ⟨3156101,3470850⟩,
  ⟨3156051,3470805⟩,
  ⟨3156001,3470761⟩,
  ⟨3155951,3470717⟩,
  ⟨3155900,3470673⟩,
  ⟨3155850,3470629⟩,
  ⟨3155800,3470585⟩,
  ⟨3155750,3470541⟩,
  ⟨3155700,3470497⟩,
  ⟨3155650,3470452⟩,
  ⟨3155600,3470408⟩,
  ⟨3155550,3470364⟩,
  ⟨3155500,3470320⟩,
  ⟨3155450,3470276⟩,
  ⟨3155400,3470232⟩,
  ⟨3155350,3470188⟩,
  ⟨3155300,3470144⟩,
  ⟨3155250,3470100⟩,
  ⟨3155200,3470055⟩,
  ⟨3155150,3470011⟩,
  ⟨3155100,3469967⟩,
  ⟨3155050,3469923⟩,
  ⟨3155000,3469879⟩,
  ⟨3154950,3469835⟩,
  ⟨3154900,3469791⟩,
  ⟨3154850,3469747⟩,
  ⟨3154800,3469703⟩
]

theorem screenA104000Block12160_12192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12160 screenA104000Boundary12192 screenA104000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12160 screenA104000Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12192_12224 : List CellEndpoint := [
  ⟨3154750,3469659⟩,
  ⟨3154700,3469615⟩,
  ⟨3154650,3469571⟩,
  ⟨3154600,3469527⟩,
  ⟨3154550,3469482⟩,
  ⟨3154500,3469438⟩,
  ⟨3154450,3469394⟩,
  ⟨3154400,3469350⟩,
  ⟨3154350,3469306⟩,
  ⟨3154300,3469262⟩,
  ⟨3154250,3469218⟩,
  ⟨3154200,3469174⟩,
  ⟨3154150,3469130⟩,
  ⟨3154100,3469086⟩,
  ⟨3154050,3469042⟩,
  ⟨3154000,3468998⟩,
  ⟨3153950,3468954⟩,
  ⟨3153900,3468910⟩,
  ⟨3153850,3468866⟩,
  ⟨3153801,3468822⟩,
  ⟨3153751,3468778⟩,
  ⟨3153701,3468734⟩,
  ⟨3153651,3468690⟩,
  ⟨3153601,3468646⟩,
  ⟨3153551,3468602⟩,
  ⟨3153501,3468558⟩,
  ⟨3153451,3468514⟩,
  ⟨3153401,3468470⟩,
  ⟨3153351,3468426⟩,
  ⟨3153301,3468382⟩,
  ⟨3153252,3468338⟩,
  ⟨3153202,3468294⟩
]

theorem screenA104000Block12192_12224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12192 screenA104000Boundary12224 screenA104000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12192 screenA104000Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12224_12256 : List CellEndpoint := [
  ⟨3153152,3468250⟩,
  ⟨3153102,3468206⟩,
  ⟨3153052,3468162⟩,
  ⟨3153002,3468118⟩,
  ⟨3152952,3468074⟩,
  ⟨3152902,3468030⟩,
  ⟨3152852,3467987⟩,
  ⟨3152803,3467943⟩,
  ⟨3152753,3467899⟩,
  ⟨3152703,3467855⟩,
  ⟨3152653,3467811⟩,
  ⟨3152603,3467767⟩,
  ⟨3152553,3467723⟩,
  ⟨3152503,3467679⟩,
  ⟨3152453,3467635⟩,
  ⟨3152404,3467591⟩,
  ⟨3152354,3467547⟩,
  ⟨3152304,3467503⟩,
  ⟨3152254,3467459⟩,
  ⟨3152204,3467415⟩,
  ⟨3152154,3467372⟩,
  ⟨3152105,3467328⟩,
  ⟨3152055,3467284⟩,
  ⟨3152005,3467240⟩,
  ⟨3151955,3467196⟩,
  ⟨3151905,3467152⟩,
  ⟨3151855,3467108⟩,
  ⟨3151806,3467064⟩,
  ⟨3151756,3467020⟩,
  ⟨3151706,3466977⟩,
  ⟨3151656,3466933⟩,
  ⟨3151606,3466889⟩
]

theorem screenA104000Block12224_12256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12224 screenA104000Boundary12256 screenA104000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12224 screenA104000Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12256_12288 : List CellEndpoint := [
  ⟨3151557,3466845⟩,
  ⟨3151507,3466801⟩,
  ⟨3151457,3466757⟩,
  ⟨3151407,3466713⟩,
  ⟨3151357,3466670⟩,
  ⟨3151308,3466626⟩,
  ⟨3151258,3466582⟩,
  ⟨3151208,3466538⟩,
  ⟨3151158,3466494⟩,
  ⟨3151109,3466450⟩,
  ⟨3151059,3466406⟩,
  ⟨3151009,3466363⟩,
  ⟨3150959,3466319⟩,
  ⟨3150909,3466275⟩,
  ⟨3150860,3466231⟩,
  ⟨3150810,3466187⟩,
  ⟨3150760,3466144⟩,
  ⟨3150710,3466100⟩,
  ⟨3150661,3466056⟩,
  ⟨3150611,3466012⟩,
  ⟨3150561,3465968⟩,
  ⟨3150511,3465924⟩,
  ⟨3150462,3465881⟩,
  ⟨3150412,3465837⟩,
  ⟨3150362,3465793⟩,
  ⟨3150312,3465749⟩,
  ⟨3150263,3465706⟩,
  ⟨3150213,3465662⟩,
  ⟨3150163,3465618⟩,
  ⟨3150114,3465574⟩,
  ⟨3150064,3465530⟩,
  ⟨3150014,3465487⟩
]

theorem screenA104000Block12256_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12256 screenA104000Boundary12288 screenA104000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12256 screenA104000Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11776_11840 : List CellEndpoint := screenA104000Rows11776_11808++screenA104000Rows11808_11840
theorem screenA104000Block11776_11840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11776 screenA104000Boundary11840 screenA104000Rows11776_11840 :=
  screenA104000Block11776_11808.append screenA104000Block11808_11840

def screenA104000Rows11840_11904 : List CellEndpoint := screenA104000Rows11840_11872++screenA104000Rows11872_11904
theorem screenA104000Block11840_11904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11840 screenA104000Boundary11904 screenA104000Rows11840_11904 :=
  screenA104000Block11840_11872.append screenA104000Block11872_11904

def screenA104000Rows11776_11904 : List CellEndpoint := screenA104000Rows11776_11840++screenA104000Rows11840_11904
theorem screenA104000Block11776_11904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11776 screenA104000Boundary11904 screenA104000Rows11776_11904 :=
  screenA104000Block11776_11840.append screenA104000Block11840_11904

def screenA104000Rows11904_11968 : List CellEndpoint := screenA104000Rows11904_11936++screenA104000Rows11936_11968
theorem screenA104000Block11904_11968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11904 screenA104000Boundary11968 screenA104000Rows11904_11968 :=
  screenA104000Block11904_11936.append screenA104000Block11936_11968

def screenA104000Rows11968_12032 : List CellEndpoint := screenA104000Rows11968_12000++screenA104000Rows12000_12032
theorem screenA104000Block11968_12032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11968 screenA104000Boundary12032 screenA104000Rows11968_12032 :=
  screenA104000Block11968_12000.append screenA104000Block12000_12032

def screenA104000Rows11904_12032 : List CellEndpoint := screenA104000Rows11904_11968++screenA104000Rows11968_12032
theorem screenA104000Block11904_12032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11904 screenA104000Boundary12032 screenA104000Rows11904_12032 :=
  screenA104000Block11904_11968.append screenA104000Block11968_12032

def screenA104000Rows11776_12032 : List CellEndpoint := screenA104000Rows11776_11904++screenA104000Rows11904_12032
theorem screenA104000Block11776_12032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11776 screenA104000Boundary12032 screenA104000Rows11776_12032 :=
  screenA104000Block11776_11904.append screenA104000Block11904_12032

def screenA104000Rows12032_12096 : List CellEndpoint := screenA104000Rows12032_12064++screenA104000Rows12064_12096
theorem screenA104000Block12032_12096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12032 screenA104000Boundary12096 screenA104000Rows12032_12096 :=
  screenA104000Block12032_12064.append screenA104000Block12064_12096

def screenA104000Rows12096_12160 : List CellEndpoint := screenA104000Rows12096_12128++screenA104000Rows12128_12160
theorem screenA104000Block12096_12160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12096 screenA104000Boundary12160 screenA104000Rows12096_12160 :=
  screenA104000Block12096_12128.append screenA104000Block12128_12160

def screenA104000Rows12032_12160 : List CellEndpoint := screenA104000Rows12032_12096++screenA104000Rows12096_12160
theorem screenA104000Block12032_12160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12032 screenA104000Boundary12160 screenA104000Rows12032_12160 :=
  screenA104000Block12032_12096.append screenA104000Block12096_12160

def screenA104000Rows12160_12224 : List CellEndpoint := screenA104000Rows12160_12192++screenA104000Rows12192_12224
theorem screenA104000Block12160_12224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12160 screenA104000Boundary12224 screenA104000Rows12160_12224 :=
  screenA104000Block12160_12192.append screenA104000Block12192_12224

def screenA104000Rows12224_12288 : List CellEndpoint := screenA104000Rows12224_12256++screenA104000Rows12256_12288
theorem screenA104000Block12224_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12224 screenA104000Boundary12288 screenA104000Rows12224_12288 :=
  screenA104000Block12224_12256.append screenA104000Block12256_12288

def screenA104000Rows12160_12288 : List CellEndpoint := screenA104000Rows12160_12224++screenA104000Rows12224_12288
theorem screenA104000Block12160_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12160 screenA104000Boundary12288 screenA104000Rows12160_12288 :=
  screenA104000Block12160_12224.append screenA104000Block12224_12288

def screenA104000Rows12032_12288 : List CellEndpoint := screenA104000Rows12032_12160++screenA104000Rows12160_12288
theorem screenA104000Block12032_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12032 screenA104000Boundary12288 screenA104000Rows12032_12288 :=
  screenA104000Block12032_12160.append screenA104000Block12160_12288

def screenA104000Rows11776_12288 : List CellEndpoint := screenA104000Rows11776_12032++screenA104000Rows12032_12288
theorem screenA104000Block11776_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11776 screenA104000Boundary12288 screenA104000Rows11776_12288 :=
  screenA104000Block11776_12032.append screenA104000Block12032_12288

end V8.RealModel.ScreenGrid
