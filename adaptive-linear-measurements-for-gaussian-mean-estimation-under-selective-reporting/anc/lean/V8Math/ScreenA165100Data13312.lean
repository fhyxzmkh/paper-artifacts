import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows13312_13344 : List CellEndpoint := [
  ⟨3245511,3553833⟩,
  ⟨3245466,3553794⟩,
  ⟨3245421,3553754⟩,
  ⟨3245376,3553715⟩,
  ⟨3245332,3553675⟩,
  ⟨3245287,3553636⟩,
  ⟨3245242,3553596⟩,
  ⟨3245198,3553557⟩,
  ⟨3245153,3553517⟩,
  ⟨3245108,3553478⟩,
  ⟨3245063,3553438⟩,
  ⟨3245019,3553399⟩,
  ⟨3244974,3553359⟩,
  ⟨3244929,3553320⟩,
  ⟨3244885,3553280⟩,
  ⟨3244840,3553241⟩,
  ⟨3244795,3553201⟩,
  ⟨3244751,3553162⟩,
  ⟨3244706,3553122⟩,
  ⟨3244661,3553083⟩,
  ⟨3244617,3553044⟩,
  ⟨3244572,3553004⟩,
  ⟨3244527,3552965⟩,
  ⟨3244483,3552925⟩,
  ⟨3244438,3552886⟩,
  ⟨3244393,3552846⟩,
  ⟨3244349,3552807⟩,
  ⟨3244304,3552767⟩,
  ⟨3244259,3552728⟩,
  ⟨3244215,3552688⟩,
  ⟨3244170,3552649⟩,
  ⟨3244125,3552610⟩
]

theorem screenA165100Block13312_13344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary13344 screenA165100Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13312 screenA165100Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13344_13376 : List CellEndpoint := [
  ⟨3244081,3552570⟩,
  ⟨3244036,3552531⟩,
  ⟨3243992,3552491⟩,
  ⟨3243947,3552452⟩,
  ⟨3243902,3552412⟩,
  ⟨3243858,3552373⟩,
  ⟨3243813,3552334⟩,
  ⟨3243768,3552294⟩,
  ⟨3243724,3552255⟩,
  ⟨3243679,3552215⟩,
  ⟨3243635,3552176⟩,
  ⟨3243590,3552137⟩,
  ⟨3243545,3552097⟩,
  ⟨3243501,3552058⟩,
  ⟨3243456,3552018⟩,
  ⟨3243412,3551979⟩,
  ⟨3243367,3551940⟩,
  ⟨3243322,3551900⟩,
  ⟨3243278,3551861⟩,
  ⟨3243233,3551821⟩,
  ⟨3243189,3551782⟩,
  ⟨3243144,3551743⟩,
  ⟨3243099,3551703⟩,
  ⟨3243055,3551664⟩,
  ⟨3243010,3551625⟩,
  ⟨3242966,3551585⟩,
  ⟨3242921,3551546⟩,
  ⟨3242877,3551506⟩,
  ⟨3242832,3551467⟩,
  ⟨3242787,3551428⟩,
  ⟨3242743,3551388⟩,
  ⟨3242698,3551349⟩
]

theorem screenA165100Block13344_13376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13344 screenA165100Boundary13376 screenA165100Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13344 screenA165100Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13376_13408 : List CellEndpoint := [
  ⟨3242654,3551310⟩,
  ⟨3242609,3551270⟩,
  ⟨3242565,3551231⟩,
  ⟨3242520,3551192⟩,
  ⟨3242476,3551152⟩,
  ⟨3242431,3551113⟩,
  ⟨3242386,3551074⟩,
  ⟨3242342,3551034⟩,
  ⟨3242297,3550995⟩,
  ⟨3242253,3550956⟩,
  ⟨3242208,3550916⟩,
  ⟨3242164,3550877⟩,
  ⟨3242119,3550838⟩,
  ⟨3242075,3550798⟩,
  ⟨3242030,3550759⟩,
  ⟨3241986,3550720⟩,
  ⟨3241941,3550680⟩,
  ⟨3241897,3550641⟩,
  ⟨3241852,3550602⟩,
  ⟨3241808,3550562⟩,
  ⟨3241763,3550523⟩,
  ⟨3241719,3550484⟩,
  ⟨3241674,3550445⟩,
  ⟨3241630,3550405⟩,
  ⟨3241585,3550366⟩,
  ⟨3241541,3550327⟩,
  ⟨3241496,3550287⟩,
  ⟨3241452,3550248⟩,
  ⟨3241407,3550209⟩,
  ⟨3241363,3550170⟩,
  ⟨3241318,3550130⟩,
  ⟨3241274,3550091⟩
]

theorem screenA165100Block13376_13408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13376 screenA165100Boundary13408 screenA165100Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13376 screenA165100Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13408_13440 : List CellEndpoint := [
  ⟨3241229,3550052⟩,
  ⟨3241185,3550012⟩,
  ⟨3241140,3549973⟩,
  ⟨3241096,3549934⟩,
  ⟨3241051,3549895⟩,
  ⟨3241007,3549855⟩,
  ⟨3240962,3549816⟩,
  ⟨3240918,3549777⟩,
  ⟨3240873,3549738⟩,
  ⟨3240829,3549698⟩,
  ⟨3240784,3549659⟩,
  ⟨3240740,3549620⟩,
  ⟨3240696,3549581⟩,
  ⟨3240651,3549541⟩,
  ⟨3240607,3549502⟩,
  ⟨3240562,3549463⟩,
  ⟨3240518,3549424⟩,
  ⟨3240473,3549385⟩,
  ⟨3240429,3549345⟩,
  ⟨3240384,3549306⟩,
  ⟨3240340,3549267⟩,
  ⟨3240295,3549228⟩,
  ⟨3240251,3549188⟩,
  ⟨3240207,3549149⟩,
  ⟨3240162,3549110⟩,
  ⟨3240118,3549071⟩,
  ⟨3240073,3549032⟩,
  ⟨3240029,3548992⟩,
  ⟨3239985,3548953⟩,
  ⟨3239940,3548914⟩,
  ⟨3239896,3548875⟩,
  ⟨3239851,3548836⟩
]

theorem screenA165100Block13408_13440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13408 screenA165100Boundary13440 screenA165100Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13408 screenA165100Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13440_13472 : List CellEndpoint := [
  ⟨3239807,3548796⟩,
  ⟨3239762,3548757⟩,
  ⟨3239718,3548718⟩,
  ⟨3239674,3548679⟩,
  ⟨3239629,3548640⟩,
  ⟨3239585,3548601⟩,
  ⟨3239540,3548561⟩,
  ⟨3239496,3548522⟩,
  ⟨3239452,3548483⟩,
  ⟨3239407,3548444⟩,
  ⟨3239363,3548405⟩,
  ⟨3239319,3548366⟩,
  ⟨3239274,3548326⟩,
  ⟨3239230,3548287⟩,
  ⟨3239185,3548248⟩,
  ⟨3239141,3548209⟩,
  ⟨3239097,3548170⟩,
  ⟨3239052,3548131⟩,
  ⟨3239008,3548092⟩,
  ⟨3238964,3548052⟩,
  ⟨3238919,3548013⟩,
  ⟨3238875,3547974⟩,
  ⟨3238831,3547935⟩,
  ⟨3238786,3547896⟩,
  ⟨3238742,3547857⟩,
  ⟨3238698,3547818⟩,
  ⟨3238653,3547778⟩,
  ⟨3238609,3547739⟩,
  ⟨3238565,3547700⟩,
  ⟨3238520,3547661⟩,
  ⟨3238476,3547622⟩,
  ⟨3238432,3547583⟩
]

theorem screenA165100Block13440_13472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13440 screenA165100Boundary13472 screenA165100Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13440 screenA165100Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13472_13504 : List CellEndpoint := [
  ⟨3238387,3547544⟩,
  ⟨3238343,3547505⟩,
  ⟨3238299,3547466⟩,
  ⟨3238254,3547426⟩,
  ⟨3238210,3547387⟩,
  ⟨3238166,3547348⟩,
  ⟨3238121,3547309⟩,
  ⟨3238077,3547270⟩,
  ⟨3238033,3547231⟩,
  ⟨3237988,3547192⟩,
  ⟨3237944,3547153⟩,
  ⟨3237900,3547114⟩,
  ⟨3237856,3547075⟩,
  ⟨3237811,3547036⟩,
  ⟨3237767,3546997⟩,
  ⟨3237723,3546957⟩,
  ⟨3237678,3546918⟩,
  ⟨3237634,3546879⟩,
  ⟨3237590,3546840⟩,
  ⟨3237546,3546801⟩,
  ⟨3237501,3546762⟩,
  ⟨3237457,3546723⟩,
  ⟨3237413,3546684⟩,
  ⟨3237368,3546645⟩,
  ⟨3237324,3546606⟩,
  ⟨3237280,3546567⟩,
  ⟨3237236,3546528⟩,
  ⟨3237191,3546489⟩,
  ⟨3237147,3546450⟩,
  ⟨3237103,3546411⟩,
  ⟨3237059,3546372⟩,
  ⟨3237014,3546333⟩
]

theorem screenA165100Block13472_13504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13472 screenA165100Boundary13504 screenA165100Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13472 screenA165100Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13504_13536 : List CellEndpoint := [
  ⟨3236970,3546294⟩,
  ⟨3236926,3546255⟩,
  ⟨3236882,3546216⟩,
  ⟨3236837,3546177⟩,
  ⟨3236793,3546138⟩,
  ⟨3236749,3546099⟩,
  ⟨3236705,3546060⟩,
  ⟨3236661,3546021⟩,
  ⟨3236616,3545982⟩,
  ⟨3236572,3545943⟩,
  ⟨3236528,3545904⟩,
  ⟨3236484,3545865⟩,
  ⟨3236439,3545826⟩,
  ⟨3236395,3545787⟩,
  ⟨3236351,3545748⟩,
  ⟨3236307,3545709⟩,
  ⟨3236263,3545670⟩,
  ⟨3236218,3545631⟩,
  ⟨3236174,3545592⟩,
  ⟨3236130,3545553⟩,
  ⟨3236086,3545514⟩,
  ⟨3236042,3545475⟩,
  ⟨3235997,3545436⟩,
  ⟨3235953,3545397⟩,
  ⟨3235909,3545358⟩,
  ⟨3235865,3545319⟩,
  ⟨3235821,3545280⟩,
  ⟨3235777,3545241⟩,
  ⟨3235732,3545202⟩,
  ⟨3235688,3545163⟩,
  ⟨3235644,3545124⟩,
  ⟨3235600,3545085⟩
]

theorem screenA165100Block13504_13536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13504 screenA165100Boundary13536 screenA165100Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13504 screenA165100Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13536_13568 : List CellEndpoint := [
  ⟨3235556,3545046⟩,
  ⟨3235511,3545007⟩,
  ⟨3235467,3544968⟩,
  ⟨3235423,3544929⟩,
  ⟨3235379,3544890⟩,
  ⟨3235335,3544851⟩,
  ⟨3235291,3544813⟩,
  ⟨3235247,3544774⟩,
  ⟨3235202,3544735⟩,
  ⟨3235158,3544696⟩,
  ⟨3235114,3544657⟩,
  ⟨3235070,3544618⟩,
  ⟨3235026,3544579⟩,
  ⟨3234982,3544540⟩,
  ⟨3234938,3544501⟩,
  ⟨3234893,3544462⟩,
  ⟨3234849,3544423⟩,
  ⟨3234805,3544384⟩,
  ⟨3234761,3544346⟩,
  ⟨3234717,3544307⟩,
  ⟨3234673,3544268⟩,
  ⟨3234629,3544229⟩,
  ⟨3234585,3544190⟩,
  ⟨3234540,3544151⟩,
  ⟨3234496,3544112⟩,
  ⟨3234452,3544073⟩,
  ⟨3234408,3544034⟩,
  ⟨3234364,3543996⟩,
  ⟨3234320,3543957⟩,
  ⟨3234276,3543918⟩,
  ⟨3234232,3543879⟩,
  ⟨3234188,3543840⟩
]

theorem screenA165100Block13536_13568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13536 screenA165100Boundary13568 screenA165100Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13536 screenA165100Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13568_13600 : List CellEndpoint := [
  ⟨3234143,3543801⟩,
  ⟨3234099,3543762⟩,
  ⟨3234055,3543723⟩,
  ⟨3234011,3543685⟩,
  ⟨3233967,3543646⟩,
  ⟨3233923,3543607⟩,
  ⟨3233879,3543568⟩,
  ⟨3233835,3543529⟩,
  ⟨3233791,3543490⟩,
  ⟨3233747,3543452⟩,
  ⟨3233703,3543413⟩,
  ⟨3233659,3543374⟩,
  ⟨3233615,3543335⟩,
  ⟨3233570,3543296⟩,
  ⟨3233526,3543257⟩,
  ⟨3233482,3543218⟩,
  ⟨3233438,3543180⟩,
  ⟨3233394,3543141⟩,
  ⟨3233350,3543102⟩,
  ⟨3233306,3543063⟩,
  ⟨3233262,3543024⟩,
  ⟨3233218,3542986⟩,
  ⟨3233174,3542947⟩,
  ⟨3233130,3542908⟩,
  ⟨3233086,3542869⟩,
  ⟨3233042,3542830⟩,
  ⟨3232998,3542792⟩,
  ⟨3232954,3542753⟩,
  ⟨3232910,3542714⟩,
  ⟨3232866,3542675⟩,
  ⟨3232822,3542636⟩,
  ⟨3232778,3542598⟩
]

theorem screenA165100Block13568_13600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13568 screenA165100Boundary13600 screenA165100Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13568 screenA165100Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13600_13632 : List CellEndpoint := [
  ⟨3232734,3542559⟩,
  ⟨3232690,3542520⟩,
  ⟨3232646,3542481⟩,
  ⟨3232602,3542442⟩,
  ⟨3232558,3542404⟩,
  ⟨3232514,3542365⟩,
  ⟨3232470,3542326⟩,
  ⟨3232426,3542287⟩,
  ⟨3232382,3542249⟩,
  ⟨3232338,3542210⟩,
  ⟨3232294,3542171⟩,
  ⟨3232250,3542132⟩,
  ⟨3232206,3542094⟩,
  ⟨3232162,3542055⟩,
  ⟨3232118,3542016⟩,
  ⟨3232074,3541977⟩,
  ⟨3232030,3541939⟩,
  ⟨3231986,3541900⟩,
  ⟨3231942,3541861⟩,
  ⟨3231898,3541822⟩,
  ⟨3231854,3541784⟩,
  ⟨3231810,3541745⟩,
  ⟨3231766,3541706⟩,
  ⟨3231722,3541667⟩,
  ⟨3231678,3541629⟩,
  ⟨3231634,3541590⟩,
  ⟨3231590,3541551⟩,
  ⟨3231546,3541512⟩,
  ⟨3231502,3541474⟩,
  ⟨3231458,3541435⟩,
  ⟨3231414,3541396⟩,
  ⟨3231370,3541358⟩
]

theorem screenA165100Block13600_13632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13600 screenA165100Boundary13632 screenA165100Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13600 screenA165100Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13632_13664 : List CellEndpoint := [
  ⟨3231327,3541319⟩,
  ⟨3231283,3541280⟩,
  ⟨3231239,3541241⟩,
  ⟨3231195,3541203⟩,
  ⟨3231151,3541164⟩,
  ⟨3231107,3541125⟩,
  ⟨3231063,3541087⟩,
  ⟨3231019,3541048⟩,
  ⟨3230975,3541009⟩,
  ⟨3230931,3540971⟩,
  ⟨3230887,3540932⟩,
  ⟨3230843,3540893⟩,
  ⟨3230799,3540855⟩,
  ⟨3230756,3540816⟩,
  ⟨3230712,3540777⟩,
  ⟨3230668,3540739⟩,
  ⟨3230624,3540700⟩,
  ⟨3230580,3540661⟩,
  ⟨3230536,3540623⟩,
  ⟨3230492,3540584⟩,
  ⟨3230448,3540545⟩,
  ⟨3230404,3540507⟩,
  ⟨3230361,3540468⟩,
  ⟨3230317,3540429⟩,
  ⟨3230273,3540391⟩,
  ⟨3230229,3540352⟩,
  ⟨3230185,3540313⟩,
  ⟨3230141,3540275⟩,
  ⟨3230097,3540236⟩,
  ⟨3230053,3540197⟩,
  ⟨3230010,3540159⟩,
  ⟨3229966,3540120⟩
]

theorem screenA165100Block13632_13664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13632 screenA165100Boundary13664 screenA165100Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13632 screenA165100Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13664_13696 : List CellEndpoint := [
  ⟨3229922,3540082⟩,
  ⟨3229878,3540043⟩,
  ⟨3229834,3540004⟩,
  ⟨3229790,3539966⟩,
  ⟨3229746,3539927⟩,
  ⟨3229703,3539888⟩,
  ⟨3229659,3539850⟩,
  ⟨3229615,3539811⟩,
  ⟨3229571,3539773⟩,
  ⟨3229527,3539734⟩,
  ⟨3229483,3539695⟩,
  ⟨3229439,3539657⟩,
  ⟨3229396,3539618⟩,
  ⟨3229352,3539580⟩,
  ⟨3229308,3539541⟩,
  ⟨3229264,3539502⟩,
  ⟨3229220,3539464⟩,
  ⟨3229177,3539425⟩,
  ⟨3229133,3539387⟩,
  ⟨3229089,3539348⟩,
  ⟨3229045,3539309⟩,
  ⟨3229001,3539271⟩,
  ⟨3228957,3539232⟩,
  ⟨3228914,3539194⟩,
  ⟨3228870,3539155⟩,
  ⟨3228826,3539117⟩,
  ⟨3228782,3539078⟩,
  ⟨3228738,3539039⟩,
  ⟨3228695,3539001⟩,
  ⟨3228651,3538962⟩,
  ⟨3228607,3538924⟩,
  ⟨3228563,3538885⟩
]

theorem screenA165100Block13664_13696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13664 screenA165100Boundary13696 screenA165100Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13664 screenA165100Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13696_13728 : List CellEndpoint := [
  ⟨3228519,3538847⟩,
  ⟨3228476,3538808⟩,
  ⟨3228432,3538770⟩,
  ⟨3228388,3538731⟩,
  ⟨3228344,3538693⟩,
  ⟨3228301,3538654⟩,
  ⟨3228257,3538615⟩,
  ⟨3228213,3538577⟩,
  ⟨3228169,3538538⟩,
  ⟨3228125,3538500⟩,
  ⟨3228082,3538461⟩,
  ⟨3228038,3538423⟩,
  ⟨3227994,3538384⟩,
  ⟨3227950,3538346⟩,
  ⟨3227907,3538307⟩,
  ⟨3227863,3538269⟩,
  ⟨3227819,3538230⟩,
  ⟨3227775,3538192⟩,
  ⟨3227732,3538153⟩,
  ⟨3227688,3538115⟩,
  ⟨3227644,3538076⟩,
  ⟨3227600,3538038⟩,
  ⟨3227557,3537999⟩,
  ⟨3227513,3537961⟩,
  ⟨3227469,3537922⟩,
  ⟨3227426,3537884⟩,
  ⟨3227382,3537845⟩,
  ⟨3227338,3537807⟩,
  ⟨3227294,3537768⟩,
  ⟨3227251,3537730⟩,
  ⟨3227207,3537691⟩,
  ⟨3227163,3537653⟩
]

theorem screenA165100Block13696_13728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13696 screenA165100Boundary13728 screenA165100Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13696 screenA165100Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13728_13760 : List CellEndpoint := [
  ⟨3227120,3537614⟩,
  ⟨3227076,3537576⟩,
  ⟨3227032,3537537⟩,
  ⟨3226988,3537499⟩,
  ⟨3226945,3537460⟩,
  ⟨3226901,3537422⟩,
  ⟨3226857,3537384⟩,
  ⟨3226814,3537345⟩,
  ⟨3226770,3537307⟩,
  ⟨3226726,3537268⟩,
  ⟨3226683,3537230⟩,
  ⟨3226639,3537191⟩,
  ⟨3226595,3537153⟩,
  ⟨3226552,3537114⟩,
  ⟨3226508,3537076⟩,
  ⟨3226464,3537038⟩,
  ⟨3226421,3536999⟩,
  ⟨3226377,3536961⟩,
  ⟨3226333,3536922⟩,
  ⟨3226290,3536884⟩,
  ⟨3226246,3536845⟩,
  ⟨3226202,3536807⟩,
  ⟨3226159,3536769⟩,
  ⟨3226115,3536730⟩,
  ⟨3226071,3536692⟩,
  ⟨3226028,3536653⟩,
  ⟨3225984,3536615⟩,
  ⟨3225940,3536576⟩,
  ⟨3225897,3536538⟩,
  ⟨3225853,3536500⟩,
  ⟨3225809,3536461⟩,
  ⟨3225766,3536423⟩
]

theorem screenA165100Block13728_13760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13728 screenA165100Boundary13760 screenA165100Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13728 screenA165100Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13760_13792 : List CellEndpoint := [
  ⟨3225722,3536384⟩,
  ⟨3225678,3536346⟩,
  ⟨3225635,3536308⟩,
  ⟨3225591,3536269⟩,
  ⟨3225548,3536231⟩,
  ⟨3225504,3536193⟩,
  ⟨3225460,3536154⟩,
  ⟨3225417,3536116⟩,
  ⟨3225373,3536077⟩,
  ⟨3225329,3536039⟩,
  ⟨3225286,3536001⟩,
  ⟨3225242,3535962⟩,
  ⟨3225199,3535924⟩,
  ⟨3225155,3535886⟩,
  ⟨3225111,3535847⟩,
  ⟨3225068,3535809⟩,
  ⟨3225024,3535770⟩,
  ⟨3224981,3535732⟩,
  ⟨3224937,3535694⟩,
  ⟨3224893,3535655⟩,
  ⟨3224850,3535617⟩,
  ⟨3224806,3535579⟩,
  ⟨3224763,3535540⟩,
  ⟨3224719,3535502⟩,
  ⟨3224676,3535464⟩,
  ⟨3224632,3535425⟩,
  ⟨3224588,3535387⟩,
  ⟨3224545,3535349⟩,
  ⟨3224501,3535310⟩,
  ⟨3224458,3535272⟩,
  ⟨3224414,3535234⟩,
  ⟨3224371,3535195⟩
]

theorem screenA165100Block13760_13792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13760 screenA165100Boundary13792 screenA165100Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13760 screenA165100Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13792_13824 : List CellEndpoint := [
  ⟨3224327,3535157⟩,
  ⟨3224283,3535119⟩,
  ⟨3224240,3535080⟩,
  ⟨3224196,3535042⟩,
  ⟨3224153,3535004⟩,
  ⟨3224109,3534966⟩,
  ⟨3224066,3534927⟩,
  ⟨3224022,3534889⟩,
  ⟨3223979,3534851⟩,
  ⟨3223935,3534812⟩,
  ⟨3223891,3534774⟩,
  ⟨3223848,3534736⟩,
  ⟨3223804,3534697⟩,
  ⟨3223761,3534659⟩,
  ⟨3223717,3534621⟩,
  ⟨3223674,3534583⟩,
  ⟨3223630,3534544⟩,
  ⟨3223587,3534506⟩,
  ⟨3223543,3534468⟩,
  ⟨3223500,3534430⟩,
  ⟨3223456,3534391⟩,
  ⟨3223413,3534353⟩,
  ⟨3223369,3534315⟩,
  ⟨3223326,3534276⟩,
  ⟨3223282,3534238⟩,
  ⟨3223239,3534200⟩,
  ⟨3223195,3534162⟩,
  ⟨3223152,3534123⟩,
  ⟨3223108,3534085⟩,
  ⟨3223065,3534047⟩,
  ⟨3223021,3534009⟩,
  ⟨3222978,3533970⟩
]

theorem screenA165100Block13792_13824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13792 screenA165100Boundary13824 screenA165100Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 13792 screenA165100Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows13312_13376 : List CellEndpoint := screenA165100Rows13312_13344++screenA165100Rows13344_13376
theorem screenA165100Block13312_13376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary13376 screenA165100Rows13312_13376 :=
  screenA165100Block13312_13344.append screenA165100Block13344_13376

def screenA165100Rows13376_13440 : List CellEndpoint := screenA165100Rows13376_13408++screenA165100Rows13408_13440
theorem screenA165100Block13376_13440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13376 screenA165100Boundary13440 screenA165100Rows13376_13440 :=
  screenA165100Block13376_13408.append screenA165100Block13408_13440

def screenA165100Rows13312_13440 : List CellEndpoint := screenA165100Rows13312_13376++screenA165100Rows13376_13440
theorem screenA165100Block13312_13440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary13440 screenA165100Rows13312_13440 :=
  screenA165100Block13312_13376.append screenA165100Block13376_13440

def screenA165100Rows13440_13504 : List CellEndpoint := screenA165100Rows13440_13472++screenA165100Rows13472_13504
theorem screenA165100Block13440_13504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13440 screenA165100Boundary13504 screenA165100Rows13440_13504 :=
  screenA165100Block13440_13472.append screenA165100Block13472_13504

def screenA165100Rows13504_13568 : List CellEndpoint := screenA165100Rows13504_13536++screenA165100Rows13536_13568
theorem screenA165100Block13504_13568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13504 screenA165100Boundary13568 screenA165100Rows13504_13568 :=
  screenA165100Block13504_13536.append screenA165100Block13536_13568

def screenA165100Rows13440_13568 : List CellEndpoint := screenA165100Rows13440_13504++screenA165100Rows13504_13568
theorem screenA165100Block13440_13568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13440 screenA165100Boundary13568 screenA165100Rows13440_13568 :=
  screenA165100Block13440_13504.append screenA165100Block13504_13568

def screenA165100Rows13312_13568 : List CellEndpoint := screenA165100Rows13312_13440++screenA165100Rows13440_13568
theorem screenA165100Block13312_13568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary13568 screenA165100Rows13312_13568 :=
  screenA165100Block13312_13440.append screenA165100Block13440_13568

def screenA165100Rows13568_13632 : List CellEndpoint := screenA165100Rows13568_13600++screenA165100Rows13600_13632
theorem screenA165100Block13568_13632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13568 screenA165100Boundary13632 screenA165100Rows13568_13632 :=
  screenA165100Block13568_13600.append screenA165100Block13600_13632

def screenA165100Rows13632_13696 : List CellEndpoint := screenA165100Rows13632_13664++screenA165100Rows13664_13696
theorem screenA165100Block13632_13696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13632 screenA165100Boundary13696 screenA165100Rows13632_13696 :=
  screenA165100Block13632_13664.append screenA165100Block13664_13696

def screenA165100Rows13568_13696 : List CellEndpoint := screenA165100Rows13568_13632++screenA165100Rows13632_13696
theorem screenA165100Block13568_13696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13568 screenA165100Boundary13696 screenA165100Rows13568_13696 :=
  screenA165100Block13568_13632.append screenA165100Block13632_13696

def screenA165100Rows13696_13760 : List CellEndpoint := screenA165100Rows13696_13728++screenA165100Rows13728_13760
theorem screenA165100Block13696_13760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13696 screenA165100Boundary13760 screenA165100Rows13696_13760 :=
  screenA165100Block13696_13728.append screenA165100Block13728_13760

def screenA165100Rows13760_13824 : List CellEndpoint := screenA165100Rows13760_13792++screenA165100Rows13792_13824
theorem screenA165100Block13760_13824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13760 screenA165100Boundary13824 screenA165100Rows13760_13824 :=
  screenA165100Block13760_13792.append screenA165100Block13792_13824

def screenA165100Rows13696_13824 : List CellEndpoint := screenA165100Rows13696_13760++screenA165100Rows13760_13824
theorem screenA165100Block13696_13824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13696 screenA165100Boundary13824 screenA165100Rows13696_13824 :=
  screenA165100Block13696_13760.append screenA165100Block13760_13824

def screenA165100Rows13568_13824 : List CellEndpoint := screenA165100Rows13568_13696++screenA165100Rows13696_13824
theorem screenA165100Block13568_13824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13568 screenA165100Boundary13824 screenA165100Rows13568_13824 :=
  screenA165100Block13568_13696.append screenA165100Block13696_13824

def screenA165100Rows13312_13824 : List CellEndpoint := screenA165100Rows13312_13568++screenA165100Rows13568_13824
theorem screenA165100Block13312_13824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary13824 screenA165100Rows13312_13824 :=
  screenA165100Block13312_13568.append screenA165100Block13568_13824

end V8.RealModel.ScreenGrid
