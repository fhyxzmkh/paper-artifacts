import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows10752_10784 : List CellEndpoint := [
  ⟨3611216,3888974⟩,
  ⟨3611167,3888929⟩,
  ⟨3611118,3888884⟩,
  ⟨3611069,3888839⟩,
  ⟨3611019,3888794⟩,
  ⟨3610970,3888748⟩,
  ⟨3610921,3888703⟩,
  ⟨3610872,3888658⟩,
  ⟨3610823,3888613⟩,
  ⟨3610773,3888568⟩,
  ⟨3610724,3888523⟩,
  ⟨3610675,3888478⟩,
  ⟨3610626,3888433⟩,
  ⟨3610577,3888387⟩,
  ⟨3610528,3888342⟩,
  ⟨3610479,3888297⟩,
  ⟨3610429,3888252⟩,
  ⟨3610380,3888207⟩,
  ⟨3610331,3888162⟩,
  ⟨3610282,3888117⟩,
  ⟨3610233,3888072⟩,
  ⟨3610184,3888027⟩,
  ⟨3610135,3887982⟩,
  ⟨3610085,3887937⟩,
  ⟨3610036,3887892⟩,
  ⟨3609987,3887847⟩,
  ⟨3609938,3887801⟩,
  ⟨3609889,3887756⟩,
  ⟨3609840,3887711⟩,
  ⟨3609791,3887666⟩,
  ⟨3609742,3887621⟩,
  ⟨3609693,3887576⟩
]

theorem screenA387000Block10752_10784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10752 screenA387000Boundary10784 screenA387000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10752 screenA387000Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10784_10816 : List CellEndpoint := [
  ⟨3609643,3887531⟩,
  ⟨3609594,3887486⟩,
  ⟨3609545,3887441⟩,
  ⟨3609496,3887396⟩,
  ⟨3609447,3887351⟩,
  ⟨3609398,3887306⟩,
  ⟨3609349,3887261⟩,
  ⟨3609300,3887216⟩,
  ⟨3609251,3887171⟩,
  ⟨3609202,3887126⟩,
  ⟨3609153,3887081⟩,
  ⟨3609104,3887036⟩,
  ⟨3609055,3886991⟩,
  ⟨3609006,3886946⟩,
  ⟨3608957,3886901⟩,
  ⟨3608908,3886856⟩,
  ⟨3608859,3886811⟩,
  ⟨3608809,3886766⟩,
  ⟨3608760,3886721⟩,
  ⟨3608711,3886676⟩,
  ⟨3608662,3886631⟩,
  ⟨3608613,3886586⟩,
  ⟨3608564,3886541⟩,
  ⟨3608515,3886496⟩,
  ⟨3608466,3886452⟩,
  ⟨3608417,3886407⟩,
  ⟨3608368,3886362⟩,
  ⟨3608319,3886317⟩,
  ⟨3608270,3886272⟩,
  ⟨3608221,3886227⟩,
  ⟨3608172,3886182⟩,
  ⟨3608123,3886137⟩
]

theorem screenA387000Block10784_10816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10784 screenA387000Boundary10816 screenA387000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10784 screenA387000Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10816_10848 : List CellEndpoint := [
  ⟨3608075,3886092⟩,
  ⟨3608026,3886047⟩,
  ⟨3607977,3886002⟩,
  ⟨3607928,3885957⟩,
  ⟨3607879,3885912⟩,
  ⟨3607830,3885868⟩,
  ⟨3607781,3885823⟩,
  ⟨3607732,3885778⟩,
  ⟨3607683,3885733⟩,
  ⟨3607634,3885688⟩,
  ⟨3607585,3885643⟩,
  ⟨3607536,3885598⟩,
  ⟨3607487,3885553⟩,
  ⟨3607438,3885509⟩,
  ⟨3607389,3885464⟩,
  ⟨3607340,3885419⟩,
  ⟨3607291,3885374⟩,
  ⟨3607243,3885329⟩,
  ⟨3607194,3885284⟩,
  ⟨3607145,3885239⟩,
  ⟨3607096,3885195⟩,
  ⟨3607047,3885150⟩,
  ⟨3606998,3885105⟩,
  ⟨3606949,3885060⟩,
  ⟨3606900,3885015⟩,
  ⟨3606851,3884970⟩,
  ⟨3606803,3884926⟩,
  ⟨3606754,3884881⟩,
  ⟨3606705,3884836⟩,
  ⟨3606656,3884791⟩,
  ⟨3606607,3884746⟩,
  ⟨3606558,3884702⟩
]

theorem screenA387000Block10816_10848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10816 screenA387000Boundary10848 screenA387000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10816 screenA387000Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10848_10880 : List CellEndpoint := [
  ⟨3606509,3884657⟩,
  ⟨3606461,3884612⟩,
  ⟨3606412,3884567⟩,
  ⟨3606363,3884522⟩,
  ⟨3606314,3884478⟩,
  ⟨3606265,3884433⟩,
  ⟨3606216,3884388⟩,
  ⟨3606168,3884343⟩,
  ⟨3606119,3884299⟩,
  ⟨3606070,3884254⟩,
  ⟨3606021,3884209⟩,
  ⟨3605972,3884164⟩,
  ⟨3605924,3884120⟩,
  ⟨3605875,3884075⟩,
  ⟨3605826,3884030⟩,
  ⟨3605777,3883985⟩,
  ⟨3605728,3883941⟩,
  ⟨3605680,3883896⟩,
  ⟨3605631,3883851⟩,
  ⟨3605582,3883806⟩,
  ⟨3605533,3883762⟩,
  ⟨3605484,3883717⟩,
  ⟨3605436,3883672⟩,
  ⟨3605387,3883627⟩,
  ⟨3605338,3883583⟩,
  ⟨3605289,3883538⟩,
  ⟨3605241,3883493⟩,
  ⟨3605192,3883449⟩,
  ⟨3605143,3883404⟩,
  ⟨3605094,3883359⟩,
  ⟨3605046,3883315⟩,
  ⟨3604997,3883270⟩
]

theorem screenA387000Block10848_10880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10848 screenA387000Boundary10880 screenA387000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10848 screenA387000Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10880_10912 : List CellEndpoint := [
  ⟨3604948,3883225⟩,
  ⟨3604899,3883181⟩,
  ⟨3604851,3883136⟩,
  ⟨3604802,3883091⟩,
  ⟨3604753,3883047⟩,
  ⟨3604704,3883002⟩,
  ⟨3604656,3882957⟩,
  ⟨3604607,3882913⟩,
  ⟨3604558,3882868⟩,
  ⟨3604510,3882823⟩,
  ⟨3604461,3882779⟩,
  ⟨3604412,3882734⟩,
  ⟨3604363,3882689⟩,
  ⟨3604315,3882645⟩,
  ⟨3604266,3882600⟩,
  ⟨3604217,3882555⟩,
  ⟨3604169,3882511⟩,
  ⟨3604120,3882466⟩,
  ⟨3604071,3882422⟩,
  ⟨3604023,3882377⟩,
  ⟨3603974,3882332⟩,
  ⟨3603925,3882288⟩,
  ⟨3603877,3882243⟩,
  ⟨3603828,3882199⟩,
  ⟨3603779,3882154⟩,
  ⟨3603731,3882109⟩,
  ⟨3603682,3882065⟩,
  ⟨3603633,3882020⟩,
  ⟨3603585,3881976⟩,
  ⟨3603536,3881931⟩,
  ⟨3603487,3881887⟩,
  ⟨3603439,3881842⟩
]

theorem screenA387000Block10880_10912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10880 screenA387000Boundary10912 screenA387000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10880 screenA387000Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10912_10944 : List CellEndpoint := [
  ⟨3603390,3881797⟩,
  ⟨3603342,3881753⟩,
  ⟨3603293,3881708⟩,
  ⟨3603244,3881664⟩,
  ⟨3603196,3881619⟩,
  ⟨3603147,3881575⟩,
  ⟨3603098,3881530⟩,
  ⟨3603050,3881486⟩,
  ⟨3603001,3881441⟩,
  ⟨3602953,3881396⟩,
  ⟨3602904,3881352⟩,
  ⟨3602855,3881307⟩,
  ⟨3602807,3881263⟩,
  ⟨3602758,3881218⟩,
  ⟨3602710,3881174⟩,
  ⟨3602661,3881129⟩,
  ⟨3602613,3881085⟩,
  ⟨3602564,3881040⟩,
  ⟨3602515,3880996⟩,
  ⟨3602467,3880951⟩,
  ⟨3602418,3880907⟩,
  ⟨3602370,3880862⟩,
  ⟨3602321,3880818⟩,
  ⟨3602273,3880773⟩,
  ⟨3602224,3880729⟩,
  ⟨3602176,3880684⟩,
  ⟨3602127,3880640⟩,
  ⟨3602079,3880596⟩,
  ⟨3602030,3880551⟩,
  ⟨3601981,3880507⟩,
  ⟨3601933,3880462⟩,
  ⟨3601884,3880418⟩
]

theorem screenA387000Block10912_10944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10912 screenA387000Boundary10944 screenA387000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10912 screenA387000Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10944_10976 : List CellEndpoint := [
  ⟨3601836,3880373⟩,
  ⟨3601787,3880329⟩,
  ⟨3601739,3880284⟩,
  ⟨3601690,3880240⟩,
  ⟨3601642,3880196⟩,
  ⟨3601593,3880151⟩,
  ⟨3601545,3880107⟩,
  ⟨3601496,3880062⟩,
  ⟨3601448,3880018⟩,
  ⟨3601399,3879973⟩,
  ⟨3601351,3879929⟩,
  ⟨3601303,3879885⟩,
  ⟨3601254,3879840⟩,
  ⟨3601206,3879796⟩,
  ⟨3601157,3879751⟩,
  ⟨3601109,3879707⟩,
  ⟨3601060,3879663⟩,
  ⟨3601012,3879618⟩,
  ⟨3600963,3879574⟩,
  ⟨3600915,3879529⟩,
  ⟨3600866,3879485⟩,
  ⟨3600818,3879441⟩,
  ⟨3600770,3879396⟩,
  ⟨3600721,3879352⟩,
  ⟨3600673,3879308⟩,
  ⟨3600624,3879263⟩,
  ⟨3600576,3879219⟩,
  ⟨3600527,3879175⟩,
  ⟨3600479,3879130⟩,
  ⟨3600431,3879086⟩,
  ⟨3600382,3879041⟩,
  ⟨3600334,3878997⟩
]

theorem screenA387000Block10944_10976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10944 screenA387000Boundary10976 screenA387000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10944 screenA387000Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10976_11008 : List CellEndpoint := [
  ⟨3600285,3878953⟩,
  ⟨3600237,3878908⟩,
  ⟨3600189,3878864⟩,
  ⟨3600140,3878820⟩,
  ⟨3600092,3878776⟩,
  ⟨3600044,3878731⟩,
  ⟨3599995,3878687⟩,
  ⟨3599947,3878643⟩,
  ⟨3599898,3878598⟩,
  ⟨3599850,3878554⟩,
  ⟨3599802,3878510⟩,
  ⟨3599753,3878465⟩,
  ⟨3599705,3878421⟩,
  ⟨3599657,3878377⟩,
  ⟨3599608,3878333⟩,
  ⟨3599560,3878288⟩,
  ⟨3599512,3878244⟩,
  ⟨3599463,3878200⟩,
  ⟨3599415,3878155⟩,
  ⟨3599367,3878111⟩,
  ⟨3599318,3878067⟩,
  ⟨3599270,3878023⟩,
  ⟨3599222,3877978⟩,
  ⟨3599173,3877934⟩,
  ⟨3599125,3877890⟩,
  ⟨3599077,3877846⟩,
  ⟨3599028,3877801⟩,
  ⟨3598980,3877757⟩,
  ⟨3598932,3877713⟩,
  ⟨3598884,3877669⟩,
  ⟨3598835,3877625⟩,
  ⟨3598787,3877580⟩
]

theorem screenA387000Block10976_11008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10976 screenA387000Boundary11008 screenA387000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10976 screenA387000Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11008_11040 : List CellEndpoint := [
  ⟨3598739,3877536⟩,
  ⟨3598690,3877492⟩,
  ⟨3598642,3877448⟩,
  ⟨3598594,3877403⟩,
  ⟨3598546,3877359⟩,
  ⟨3598497,3877315⟩,
  ⟨3598449,3877271⟩,
  ⟨3598401,3877227⟩,
  ⟨3598353,3877182⟩,
  ⟨3598304,3877138⟩,
  ⟨3598256,3877094⟩,
  ⟨3598208,3877050⟩,
  ⟨3598160,3877006⟩,
  ⟨3598111,3876962⟩,
  ⟨3598063,3876917⟩,
  ⟨3598015,3876873⟩,
  ⟨3597967,3876829⟩,
  ⟨3597918,3876785⟩,
  ⟨3597870,3876741⟩,
  ⟨3597822,3876697⟩,
  ⟨3597774,3876652⟩,
  ⟨3597726,3876608⟩,
  ⟨3597677,3876564⟩,
  ⟨3597629,3876520⟩,
  ⟨3597581,3876476⟩,
  ⟨3597533,3876432⟩,
  ⟨3597484,3876388⟩,
  ⟨3597436,3876344⟩,
  ⟨3597388,3876299⟩,
  ⟨3597340,3876255⟩,
  ⟨3597292,3876211⟩,
  ⟨3597244,3876167⟩
]

theorem screenA387000Block11008_11040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11008 screenA387000Boundary11040 screenA387000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11008 screenA387000Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11040_11072 : List CellEndpoint := [
  ⟨3597195,3876123⟩,
  ⟨3597147,3876079⟩,
  ⟨3597099,3876035⟩,
  ⟨3597051,3875991⟩,
  ⟨3597003,3875947⟩,
  ⟨3596954,3875902⟩,
  ⟨3596906,3875858⟩,
  ⟨3596858,3875814⟩,
  ⟨3596810,3875770⟩,
  ⟨3596762,3875726⟩,
  ⟨3596714,3875682⟩,
  ⟨3596666,3875638⟩,
  ⟨3596617,3875594⟩,
  ⟨3596569,3875550⟩,
  ⟨3596521,3875506⟩,
  ⟨3596473,3875462⟩,
  ⟨3596425,3875418⟩,
  ⟨3596377,3875374⟩,
  ⟨3596329,3875330⟩,
  ⟨3596281,3875286⟩,
  ⟨3596233,3875242⟩,
  ⟨3596184,3875198⟩,
  ⟨3596136,3875154⟩,
  ⟨3596088,3875110⟩,
  ⟨3596040,3875066⟩,
  ⟨3595992,3875021⟩,
  ⟨3595944,3874977⟩,
  ⟨3595896,3874933⟩,
  ⟨3595848,3874889⟩,
  ⟨3595800,3874845⟩,
  ⟨3595752,3874801⟩,
  ⟨3595704,3874757⟩
]

theorem screenA387000Block11040_11072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11040 screenA387000Boundary11072 screenA387000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11040 screenA387000Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11072_11104 : List CellEndpoint := [
  ⟨3595656,3874713⟩,
  ⟨3595607,3874669⟩,
  ⟨3595559,3874625⟩,
  ⟨3595511,3874582⟩,
  ⟨3595463,3874538⟩,
  ⟨3595415,3874494⟩,
  ⟨3595367,3874450⟩,
  ⟨3595319,3874406⟩,
  ⟨3595271,3874362⟩,
  ⟨3595223,3874318⟩,
  ⟨3595175,3874274⟩,
  ⟨3595127,3874230⟩,
  ⟨3595079,3874186⟩,
  ⟨3595031,3874142⟩,
  ⟨3594983,3874098⟩,
  ⟨3594935,3874054⟩,
  ⟨3594887,3874010⟩,
  ⟨3594839,3873966⟩,
  ⟨3594791,3873922⟩,
  ⟨3594743,3873878⟩,
  ⟨3594695,3873834⟩,
  ⟨3594647,3873790⟩,
  ⟨3594599,3873747⟩,
  ⟨3594551,3873703⟩,
  ⟨3594503,3873659⟩,
  ⟨3594455,3873615⟩,
  ⟨3594407,3873571⟩,
  ⟨3594359,3873527⟩,
  ⟨3594311,3873483⟩,
  ⟨3594263,3873439⟩,
  ⟨3594215,3873395⟩,
  ⟨3594167,3873351⟩
]

theorem screenA387000Block11072_11104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11072 screenA387000Boundary11104 screenA387000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11072 screenA387000Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11104_11136 : List CellEndpoint := [
  ⟨3594119,3873308⟩,
  ⟨3594071,3873264⟩,
  ⟨3594023,3873220⟩,
  ⟨3593976,3873176⟩,
  ⟨3593928,3873132⟩,
  ⟨3593880,3873088⟩,
  ⟨3593832,3873044⟩,
  ⟨3593784,3873001⟩,
  ⟨3593736,3872957⟩,
  ⟨3593688,3872913⟩,
  ⟨3593640,3872869⟩,
  ⟨3593592,3872825⟩,
  ⟨3593544,3872781⟩,
  ⟨3593496,3872737⟩,
  ⟨3593448,3872694⟩,
  ⟨3593401,3872650⟩,
  ⟨3593353,3872606⟩,
  ⟨3593305,3872562⟩,
  ⟨3593257,3872518⟩,
  ⟨3593209,3872475⟩,
  ⟨3593161,3872431⟩,
  ⟨3593113,3872387⟩,
  ⟨3593065,3872343⟩,
  ⟨3593018,3872299⟩,
  ⟨3592970,3872256⟩,
  ⟨3592922,3872212⟩,
  ⟨3592874,3872168⟩,
  ⟨3592826,3872124⟩,
  ⟨3592778,3872080⟩,
  ⟨3592730,3872037⟩,
  ⟨3592683,3871993⟩,
  ⟨3592635,3871949⟩
]

theorem screenA387000Block11104_11136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11104 screenA387000Boundary11136 screenA387000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11104 screenA387000Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11136_11168 : List CellEndpoint := [
  ⟨3592587,3871905⟩,
  ⟨3592539,3871862⟩,
  ⟨3592491,3871818⟩,
  ⟨3592443,3871774⟩,
  ⟨3592395,3871730⟩,
  ⟨3592348,3871687⟩,
  ⟨3592300,3871643⟩,
  ⟨3592252,3871599⟩,
  ⟨3592204,3871555⟩,
  ⟨3592156,3871512⟩,
  ⟨3592109,3871468⟩,
  ⟨3592061,3871424⟩,
  ⟨3592013,3871380⟩,
  ⟨3591965,3871337⟩,
  ⟨3591917,3871293⟩,
  ⟨3591870,3871249⟩,
  ⟨3591822,3871206⟩,
  ⟨3591774,3871162⟩,
  ⟨3591726,3871118⟩,
  ⟨3591678,3871074⟩,
  ⟨3591631,3871031⟩,
  ⟨3591583,3870987⟩,
  ⟨3591535,3870943⟩,
  ⟨3591487,3870900⟩,
  ⟨3591440,3870856⟩,
  ⟨3591392,3870812⟩,
  ⟨3591344,3870769⟩,
  ⟨3591296,3870725⟩,
  ⟨3591249,3870681⟩,
  ⟨3591201,3870638⟩,
  ⟨3591153,3870594⟩,
  ⟨3591105,3870550⟩
]

theorem screenA387000Block11136_11168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11136 screenA387000Boundary11168 screenA387000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11136 screenA387000Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11168_11200 : List CellEndpoint := [
  ⟨3591058,3870507⟩,
  ⟨3591010,3870463⟩,
  ⟨3590962,3870419⟩,
  ⟨3590915,3870376⟩,
  ⟨3590867,3870332⟩,
  ⟨3590819,3870288⟩,
  ⟨3590771,3870245⟩,
  ⟨3590724,3870201⟩,
  ⟨3590676,3870157⟩,
  ⟨3590628,3870114⟩,
  ⟨3590581,3870070⟩,
  ⟨3590533,3870027⟩,
  ⟨3590485,3869983⟩,
  ⟨3590437,3869939⟩,
  ⟨3590390,3869896⟩,
  ⟨3590342,3869852⟩,
  ⟨3590294,3869809⟩,
  ⟨3590247,3869765⟩,
  ⟨3590199,3869721⟩,
  ⟨3590151,3869678⟩,
  ⟨3590104,3869634⟩,
  ⟨3590056,3869591⟩,
  ⟨3590008,3869547⟩,
  ⟨3589961,3869503⟩,
  ⟨3589913,3869460⟩,
  ⟨3589865,3869416⟩,
  ⟨3589818,3869373⟩,
  ⟨3589770,3869329⟩,
  ⟨3589722,3869286⟩,
  ⟨3589675,3869242⟩,
  ⟨3589627,3869199⟩,
  ⟨3589580,3869155⟩
]

theorem screenA387000Block11168_11200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11168 screenA387000Boundary11200 screenA387000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11168 screenA387000Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11200_11232 : List CellEndpoint := [
  ⟨3589532,3869111⟩,
  ⟨3589484,3869068⟩,
  ⟨3589437,3869024⟩,
  ⟨3589389,3868981⟩,
  ⟨3589341,3868937⟩,
  ⟨3589294,3868894⟩,
  ⟨3589246,3868850⟩,
  ⟨3589199,3868807⟩,
  ⟨3589151,3868763⟩,
  ⟨3589103,3868720⟩,
  ⟨3589056,3868676⟩,
  ⟨3589008,3868633⟩,
  ⟨3588961,3868589⟩,
  ⟨3588913,3868546⟩,
  ⟨3588866,3868502⟩,
  ⟨3588818,3868459⟩,
  ⟨3588770,3868415⟩,
  ⟨3588723,3868372⟩,
  ⟨3588675,3868328⟩,
  ⟨3588628,3868285⟩,
  ⟨3588580,3868241⟩,
  ⟨3588533,3868198⟩,
  ⟨3588485,3868154⟩,
  ⟨3588438,3868111⟩,
  ⟨3588390,3868067⟩,
  ⟨3588342,3868024⟩,
  ⟨3588295,3867980⟩,
  ⟨3588247,3867937⟩,
  ⟨3588200,3867894⟩,
  ⟨3588152,3867850⟩,
  ⟨3588105,3867807⟩,
  ⟨3588057,3867763⟩
]

theorem screenA387000Block11200_11232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11200 screenA387000Boundary11232 screenA387000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11200 screenA387000Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11232_11264 : List CellEndpoint := [
  ⟨3588010,3867720⟩,
  ⟨3587962,3867676⟩,
  ⟨3587915,3867633⟩,
  ⟨3587867,3867590⟩,
  ⟨3587820,3867546⟩,
  ⟨3587772,3867503⟩,
  ⟨3587725,3867459⟩,
  ⟨3587677,3867416⟩,
  ⟨3587630,3867372⟩,
  ⟨3587582,3867329⟩,
  ⟨3587535,3867286⟩,
  ⟨3587487,3867242⟩,
  ⟨3587440,3867199⟩,
  ⟨3587392,3867155⟩,
  ⟨3587345,3867112⟩,
  ⟨3587297,3867069⟩,
  ⟨3587250,3867025⟩,
  ⟨3587203,3866982⟩,
  ⟨3587155,3866939⟩,
  ⟨3587108,3866895⟩,
  ⟨3587060,3866852⟩,
  ⟨3587013,3866808⟩,
  ⟨3586965,3866765⟩,
  ⟨3586918,3866722⟩,
  ⟨3586870,3866678⟩,
  ⟨3586823,3866635⟩,
  ⟨3586776,3866592⟩,
  ⟨3586728,3866548⟩,
  ⟨3586681,3866505⟩,
  ⟨3586633,3866462⟩,
  ⟨3586586,3866418⟩,
  ⟨3586538,3866375⟩
]

theorem screenA387000Block11232_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11232 screenA387000Boundary11264 screenA387000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11232 screenA387000Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10752_10816 : List CellEndpoint := screenA387000Rows10752_10784++screenA387000Rows10784_10816
theorem screenA387000Block10752_10816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10752 screenA387000Boundary10816 screenA387000Rows10752_10816 :=
  screenA387000Block10752_10784.append screenA387000Block10784_10816

def screenA387000Rows10816_10880 : List CellEndpoint := screenA387000Rows10816_10848++screenA387000Rows10848_10880
theorem screenA387000Block10816_10880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10816 screenA387000Boundary10880 screenA387000Rows10816_10880 :=
  screenA387000Block10816_10848.append screenA387000Block10848_10880

def screenA387000Rows10752_10880 : List CellEndpoint := screenA387000Rows10752_10816++screenA387000Rows10816_10880
theorem screenA387000Block10752_10880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10752 screenA387000Boundary10880 screenA387000Rows10752_10880 :=
  screenA387000Block10752_10816.append screenA387000Block10816_10880

def screenA387000Rows10880_10944 : List CellEndpoint := screenA387000Rows10880_10912++screenA387000Rows10912_10944
theorem screenA387000Block10880_10944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10880 screenA387000Boundary10944 screenA387000Rows10880_10944 :=
  screenA387000Block10880_10912.append screenA387000Block10912_10944

def screenA387000Rows10944_11008 : List CellEndpoint := screenA387000Rows10944_10976++screenA387000Rows10976_11008
theorem screenA387000Block10944_11008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10944 screenA387000Boundary11008 screenA387000Rows10944_11008 :=
  screenA387000Block10944_10976.append screenA387000Block10976_11008

def screenA387000Rows10880_11008 : List CellEndpoint := screenA387000Rows10880_10944++screenA387000Rows10944_11008
theorem screenA387000Block10880_11008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10880 screenA387000Boundary11008 screenA387000Rows10880_11008 :=
  screenA387000Block10880_10944.append screenA387000Block10944_11008

def screenA387000Rows10752_11008 : List CellEndpoint := screenA387000Rows10752_10880++screenA387000Rows10880_11008
theorem screenA387000Block10752_11008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10752 screenA387000Boundary11008 screenA387000Rows10752_11008 :=
  screenA387000Block10752_10880.append screenA387000Block10880_11008

def screenA387000Rows11008_11072 : List CellEndpoint := screenA387000Rows11008_11040++screenA387000Rows11040_11072
theorem screenA387000Block11008_11072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11008 screenA387000Boundary11072 screenA387000Rows11008_11072 :=
  screenA387000Block11008_11040.append screenA387000Block11040_11072

def screenA387000Rows11072_11136 : List CellEndpoint := screenA387000Rows11072_11104++screenA387000Rows11104_11136
theorem screenA387000Block11072_11136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11072 screenA387000Boundary11136 screenA387000Rows11072_11136 :=
  screenA387000Block11072_11104.append screenA387000Block11104_11136

def screenA387000Rows11008_11136 : List CellEndpoint := screenA387000Rows11008_11072++screenA387000Rows11072_11136
theorem screenA387000Block11008_11136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11008 screenA387000Boundary11136 screenA387000Rows11008_11136 :=
  screenA387000Block11008_11072.append screenA387000Block11072_11136

def screenA387000Rows11136_11200 : List CellEndpoint := screenA387000Rows11136_11168++screenA387000Rows11168_11200
theorem screenA387000Block11136_11200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11136 screenA387000Boundary11200 screenA387000Rows11136_11200 :=
  screenA387000Block11136_11168.append screenA387000Block11168_11200

def screenA387000Rows11200_11264 : List CellEndpoint := screenA387000Rows11200_11232++screenA387000Rows11232_11264
theorem screenA387000Block11200_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11200 screenA387000Boundary11264 screenA387000Rows11200_11264 :=
  screenA387000Block11200_11232.append screenA387000Block11232_11264

def screenA387000Rows11136_11264 : List CellEndpoint := screenA387000Rows11136_11200++screenA387000Rows11200_11264
theorem screenA387000Block11136_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11136 screenA387000Boundary11264 screenA387000Rows11136_11264 :=
  screenA387000Block11136_11200.append screenA387000Block11200_11264

def screenA387000Rows11008_11264 : List CellEndpoint := screenA387000Rows11008_11136++screenA387000Rows11136_11264
theorem screenA387000Block11008_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11008 screenA387000Boundary11264 screenA387000Rows11008_11264 :=
  screenA387000Block11008_11136.append screenA387000Block11136_11264

def screenA387000Rows10752_11264 : List CellEndpoint := screenA387000Rows10752_11008++screenA387000Rows11008_11264
theorem screenA387000Block10752_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10752 screenA387000Boundary11264 screenA387000Rows10752_11264 :=
  screenA387000Block10752_11008.append screenA387000Block11008_11264

end V8.RealModel.ScreenGrid
