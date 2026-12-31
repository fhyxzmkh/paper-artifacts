import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows12288_12320 : List CellEndpoint := [
  ⟨3292684,3595719⟩,
  ⟨3292637,3595676⟩,
  ⟨3292589,3595634⟩,
  ⟨3292542,3595592⟩,
  ⟨3292494,3595549⟩,
  ⟨3292447,3595507⟩,
  ⟨3292399,3595465⟩,
  ⟨3292352,3595422⟩,
  ⟨3292304,3595380⟩,
  ⟨3292257,3595338⟩,
  ⟨3292209,3595295⟩,
  ⟨3292162,3595253⟩,
  ⟨3292114,3595211⟩,
  ⟨3292067,3595168⟩,
  ⟨3292020,3595126⟩,
  ⟨3291972,3595084⟩,
  ⟨3291925,3595041⟩,
  ⟨3291877,3594999⟩,
  ⟨3291830,3594957⟩,
  ⟨3291782,3594914⟩,
  ⟨3291735,3594872⟩,
  ⟨3291687,3594830⟩,
  ⟨3291640,3594787⟩,
  ⟨3291593,3594745⟩,
  ⟨3291545,3594703⟩,
  ⟨3291498,3594661⟩,
  ⟨3291450,3594618⟩,
  ⟨3291403,3594576⟩,
  ⟨3291356,3594534⟩,
  ⟨3291308,3594491⟩,
  ⟨3291261,3594449⟩,
  ⟨3291213,3594407⟩
]

theorem screenA165100Block12288_12320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary12320 screenA165100Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12288 screenA165100Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12320_12352 : List CellEndpoint := [
  ⟨3291166,3594365⟩,
  ⟨3291119,3594322⟩,
  ⟨3291071,3594280⟩,
  ⟨3291024,3594238⟩,
  ⟨3290976,3594196⟩,
  ⟨3290929,3594153⟩,
  ⟨3290882,3594111⟩,
  ⟨3290834,3594069⟩,
  ⟨3290787,3594027⟩,
  ⟨3290740,3593984⟩,
  ⟨3290692,3593942⟩,
  ⟨3290645,3593900⟩,
  ⟨3290597,3593858⟩,
  ⟨3290550,3593815⟩,
  ⟨3290503,3593773⟩,
  ⟨3290455,3593731⟩,
  ⟨3290408,3593689⟩,
  ⟨3290361,3593646⟩,
  ⟨3290313,3593604⟩,
  ⟨3290266,3593562⟩,
  ⟨3290219,3593520⟩,
  ⟨3290171,3593478⟩,
  ⟨3290124,3593435⟩,
  ⟨3290077,3593393⟩,
  ⟨3290029,3593351⟩,
  ⟨3289982,3593309⟩,
  ⟨3289935,3593267⟩,
  ⟨3289887,3593224⟩,
  ⟨3289840,3593182⟩,
  ⟨3289793,3593140⟩,
  ⟨3289745,3593098⟩,
  ⟨3289698,3593056⟩
]

theorem screenA165100Block12320_12352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12320 screenA165100Boundary12352 screenA165100Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12320 screenA165100Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12352_12384 : List CellEndpoint := [
  ⟨3289651,3593014⟩,
  ⟨3289603,3592971⟩,
  ⟨3289556,3592929⟩,
  ⟨3289509,3592887⟩,
  ⟨3289462,3592845⟩,
  ⟨3289414,3592803⟩,
  ⟨3289367,3592761⟩,
  ⟨3289320,3592718⟩,
  ⟨3289272,3592676⟩,
  ⟨3289225,3592634⟩,
  ⟨3289178,3592592⟩,
  ⟨3289131,3592550⟩,
  ⟨3289083,3592508⟩,
  ⟨3289036,3592465⟩,
  ⟨3288989,3592423⟩,
  ⟨3288942,3592381⟩,
  ⟨3288894,3592339⟩,
  ⟨3288847,3592297⟩,
  ⟨3288800,3592255⟩,
  ⟨3288752,3592213⟩,
  ⟨3288705,3592171⟩,
  ⟨3288658,3592128⟩,
  ⟨3288611,3592086⟩,
  ⟨3288564,3592044⟩,
  ⟨3288516,3592002⟩,
  ⟨3288469,3591960⟩,
  ⟨3288422,3591918⟩,
  ⟨3288375,3591876⟩,
  ⟨3288327,3591834⟩,
  ⟨3288280,3591792⟩,
  ⟨3288233,3591750⟩,
  ⟨3288186,3591708⟩
]

theorem screenA165100Block12352_12384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12352 screenA165100Boundary12384 screenA165100Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12352 screenA165100Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12384_12416 : List CellEndpoint := [
  ⟨3288139,3591665⟩,
  ⟨3288091,3591623⟩,
  ⟨3288044,3591581⟩,
  ⟨3287997,3591539⟩,
  ⟨3287950,3591497⟩,
  ⟨3287903,3591455⟩,
  ⟨3287855,3591413⟩,
  ⟨3287808,3591371⟩,
  ⟨3287761,3591329⟩,
  ⟨3287714,3591287⟩,
  ⟨3287667,3591245⟩,
  ⟨3287619,3591203⟩,
  ⟨3287572,3591161⟩,
  ⟨3287525,3591119⟩,
  ⟨3287478,3591077⟩,
  ⟨3287431,3591035⟩,
  ⟨3287384,3590993⟩,
  ⟨3287336,3590951⟩,
  ⟨3287289,3590908⟩,
  ⟨3287242,3590866⟩,
  ⟨3287195,3590824⟩,
  ⟨3287148,3590782⟩,
  ⟨3287101,3590740⟩,
  ⟨3287053,3590698⟩,
  ⟨3287006,3590656⟩,
  ⟨3286959,3590614⟩,
  ⟨3286912,3590572⟩,
  ⟨3286865,3590530⟩,
  ⟨3286818,3590488⟩,
  ⟨3286771,3590446⟩,
  ⟨3286724,3590404⟩,
  ⟨3286676,3590362⟩
]

theorem screenA165100Block12384_12416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12384 screenA165100Boundary12416 screenA165100Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12384 screenA165100Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12416_12448 : List CellEndpoint := [
  ⟨3286629,3590320⟩,
  ⟨3286582,3590278⟩,
  ⟨3286535,3590236⟩,
  ⟨3286488,3590194⟩,
  ⟨3286441,3590152⟩,
  ⟨3286394,3590111⟩,
  ⟨3286347,3590069⟩,
  ⟨3286300,3590027⟩,
  ⟨3286252,3589985⟩,
  ⟨3286205,3589943⟩,
  ⟨3286158,3589901⟩,
  ⟨3286111,3589859⟩,
  ⟨3286064,3589817⟩,
  ⟨3286017,3589775⟩,
  ⟨3285970,3589733⟩,
  ⟨3285923,3589691⟩,
  ⟨3285876,3589649⟩,
  ⟨3285829,3589607⟩,
  ⟨3285782,3589565⟩,
  ⟨3285735,3589523⟩,
  ⟨3285688,3589481⟩,
  ⟨3285641,3589439⟩,
  ⟨3285593,3589397⟩,
  ⟨3285546,3589356⟩,
  ⟨3285499,3589314⟩,
  ⟨3285452,3589272⟩,
  ⟨3285405,3589230⟩,
  ⟨3285358,3589188⟩,
  ⟨3285311,3589146⟩,
  ⟨3285264,3589104⟩,
  ⟨3285217,3589062⟩,
  ⟨3285170,3589020⟩
]

theorem screenA165100Block12416_12448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12416 screenA165100Boundary12448 screenA165100Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12416 screenA165100Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12448_12480 : List CellEndpoint := [
  ⟨3285123,3588978⟩,
  ⟨3285076,3588937⟩,
  ⟨3285029,3588895⟩,
  ⟨3284982,3588853⟩,
  ⟨3284935,3588811⟩,
  ⟨3284888,3588769⟩,
  ⟨3284841,3588727⟩,
  ⟨3284794,3588685⟩,
  ⟨3284747,3588643⟩,
  ⟨3284700,3588601⟩,
  ⟨3284653,3588560⟩,
  ⟨3284606,3588518⟩,
  ⟨3284559,3588476⟩,
  ⟨3284512,3588434⟩,
  ⟨3284465,3588392⟩,
  ⟨3284418,3588350⟩,
  ⟨3284371,3588309⟩,
  ⟨3284324,3588267⟩,
  ⟨3284277,3588225⟩,
  ⟨3284230,3588183⟩,
  ⟨3284183,3588141⟩,
  ⟨3284136,3588099⟩,
  ⟨3284089,3588057⟩,
  ⟨3284042,3588016⟩,
  ⟨3283995,3587974⟩,
  ⟨3283948,3587932⟩,
  ⟨3283901,3587890⟩,
  ⟨3283854,3587848⟩,
  ⟨3283807,3587807⟩,
  ⟨3283761,3587765⟩,
  ⟨3283714,3587723⟩,
  ⟨3283667,3587681⟩
]

theorem screenA165100Block12448_12480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12448 screenA165100Boundary12480 screenA165100Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12448 screenA165100Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12480_12512 : List CellEndpoint := [
  ⟨3283620,3587639⟩,
  ⟨3283573,3587598⟩,
  ⟨3283526,3587556⟩,
  ⟨3283479,3587514⟩,
  ⟨3283432,3587472⟩,
  ⟨3283385,3587430⟩,
  ⟨3283338,3587389⟩,
  ⟨3283291,3587347⟩,
  ⟨3283244,3587305⟩,
  ⟨3283197,3587263⟩,
  ⟨3283150,3587222⟩,
  ⟨3283104,3587180⟩,
  ⟨3283057,3587138⟩,
  ⟨3283010,3587096⟩,
  ⟨3282963,3587055⟩,
  ⟨3282916,3587013⟩,
  ⟨3282869,3586971⟩,
  ⟨3282822,3586929⟩,
  ⟨3282775,3586887⟩,
  ⟨3282728,3586846⟩,
  ⟨3282681,3586804⟩,
  ⟨3282635,3586762⟩,
  ⟨3282588,3586721⟩,
  ⟨3282541,3586679⟩,
  ⟨3282494,3586637⟩,
  ⟨3282447,3586595⟩,
  ⟨3282400,3586554⟩,
  ⟨3282353,3586512⟩,
  ⟨3282306,3586470⟩,
  ⟨3282260,3586428⟩,
  ⟨3282213,3586387⟩,
  ⟨3282166,3586345⟩
]

theorem screenA165100Block12480_12512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12480 screenA165100Boundary12512 screenA165100Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12480 screenA165100Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12512_12544 : List CellEndpoint := [
  ⟨3282119,3586303⟩,
  ⟨3282072,3586262⟩,
  ⟨3282025,3586220⟩,
  ⟨3281979,3586178⟩,
  ⟨3281932,3586137⟩,
  ⟨3281885,3586095⟩,
  ⟨3281838,3586053⟩,
  ⟨3281791,3586011⟩,
  ⟨3281744,3585970⟩,
  ⟨3281698,3585928⟩,
  ⟨3281651,3585886⟩,
  ⟨3281604,3585845⟩,
  ⟨3281557,3585803⟩,
  ⟨3281510,3585761⟩,
  ⟨3281464,3585720⟩,
  ⟨3281417,3585678⟩,
  ⟨3281370,3585636⟩,
  ⟨3281323,3585595⟩,
  ⟨3281276,3585553⟩,
  ⟨3281230,3585511⟩,
  ⟨3281183,3585470⟩,
  ⟨3281136,3585428⟩,
  ⟨3281089,3585387⟩,
  ⟨3281042,3585345⟩,
  ⟨3280996,3585303⟩,
  ⟨3280949,3585262⟩,
  ⟨3280902,3585220⟩,
  ⟨3280855,3585178⟩,
  ⟨3280809,3585137⟩,
  ⟨3280762,3585095⟩,
  ⟨3280715,3585054⟩,
  ⟨3280668,3585012⟩
]

theorem screenA165100Block12512_12544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12512 screenA165100Boundary12544 screenA165100Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12512 screenA165100Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12544_12576 : List CellEndpoint := [
  ⟨3280621,3584970⟩,
  ⟨3280575,3584929⟩,
  ⟨3280528,3584887⟩,
  ⟨3280481,3584845⟩,
  ⟨3280434,3584804⟩,
  ⟨3280388,3584762⟩,
  ⟨3280341,3584721⟩,
  ⟨3280294,3584679⟩,
  ⟨3280248,3584638⟩,
  ⟨3280201,3584596⟩,
  ⟨3280154,3584554⟩,
  ⟨3280107,3584513⟩,
  ⟨3280061,3584471⟩,
  ⟨3280014,3584430⟩,
  ⟨3279967,3584388⟩,
  ⟨3279920,3584346⟩,
  ⟨3279874,3584305⟩,
  ⟨3279827,3584263⟩,
  ⟨3279780,3584222⟩,
  ⟨3279734,3584180⟩,
  ⟨3279687,3584139⟩,
  ⟨3279640,3584097⟩,
  ⟨3279594,3584056⟩,
  ⟨3279547,3584014⟩,
  ⟨3279500,3583972⟩,
  ⟨3279454,3583931⟩,
  ⟨3279407,3583889⟩,
  ⟨3279360,3583848⟩,
  ⟨3279314,3583806⟩,
  ⟨3279267,3583765⟩,
  ⟨3279220,3583723⟩,
  ⟨3279174,3583682⟩
]

theorem screenA165100Block12544_12576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12544 screenA165100Boundary12576 screenA165100Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12544 screenA165100Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12576_12608 : List CellEndpoint := [
  ⟨3279127,3583640⟩,
  ⟨3279080,3583599⟩,
  ⟨3279034,3583557⟩,
  ⟨3278987,3583516⟩,
  ⟨3278940,3583474⟩,
  ⟨3278894,3583433⟩,
  ⟨3278847,3583391⟩,
  ⟨3278800,3583350⟩,
  ⟨3278754,3583308⟩,
  ⟨3278707,3583267⟩,
  ⟨3278660,3583225⟩,
  ⟨3278614,3583184⟩,
  ⟨3278567,3583142⟩,
  ⟨3278521,3583101⟩,
  ⟨3278474,3583059⟩,
  ⟨3278427,3583018⟩,
  ⟨3278381,3582976⟩,
  ⟨3278334,3582935⟩,
  ⟨3278287,3582893⟩,
  ⟨3278241,3582852⟩,
  ⟨3278194,3582810⟩,
  ⟨3278148,3582769⟩,
  ⟨3278101,3582727⟩,
  ⟨3278054,3582686⟩,
  ⟨3278008,3582645⟩,
  ⟨3277961,3582603⟩,
  ⟨3277915,3582562⟩,
  ⟨3277868,3582520⟩,
  ⟨3277821,3582479⟩,
  ⟨3277775,3582437⟩,
  ⟨3277728,3582396⟩,
  ⟨3277682,3582355⟩
]

theorem screenA165100Block12576_12608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12576 screenA165100Boundary12608 screenA165100Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12576 screenA165100Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12608_12640 : List CellEndpoint := [
  ⟨3277635,3582313⟩,
  ⟨3277588,3582272⟩,
  ⟨3277542,3582230⟩,
  ⟨3277495,3582189⟩,
  ⟨3277449,3582147⟩,
  ⟨3277402,3582106⟩,
  ⟨3277356,3582065⟩,
  ⟨3277309,3582023⟩,
  ⟨3277262,3581982⟩,
  ⟨3277216,3581940⟩,
  ⟨3277169,3581899⟩,
  ⟨3277123,3581858⟩,
  ⟨3277076,3581816⟩,
  ⟨3277030,3581775⟩,
  ⟨3276983,3581733⟩,
  ⟨3276937,3581692⟩,
  ⟨3276890,3581651⟩,
  ⟨3276844,3581609⟩,
  ⟨3276797,3581568⟩,
  ⟨3276751,3581526⟩,
  ⟨3276704,3581485⟩,
  ⟨3276658,3581444⟩,
  ⟨3276611,3581402⟩,
  ⟨3276564,3581361⟩,
  ⟨3276518,3581320⟩,
  ⟨3276471,3581278⟩,
  ⟨3276425,3581237⟩,
  ⟨3276378,3581196⟩,
  ⟨3276332,3581154⟩,
  ⟨3276285,3581113⟩,
  ⟨3276239,3581072⟩,
  ⟨3276192,3581030⟩
]

theorem screenA165100Block12608_12640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12608 screenA165100Boundary12640 screenA165100Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12608 screenA165100Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12640_12672 : List CellEndpoint := [
  ⟨3276146,3580989⟩,
  ⟨3276099,3580948⟩,
  ⟨3276053,3580906⟩,
  ⟨3276007,3580865⟩,
  ⟨3275960,3580824⟩,
  ⟨3275914,3580782⟩,
  ⟨3275867,3580741⟩,
  ⟨3275821,3580700⟩,
  ⟨3275774,3580658⟩,
  ⟨3275728,3580617⟩,
  ⟨3275681,3580576⟩,
  ⟨3275635,3580534⟩,
  ⟨3275588,3580493⟩,
  ⟨3275542,3580452⟩,
  ⟨3275495,3580410⟩,
  ⟨3275449,3580369⟩,
  ⟨3275403,3580328⟩,
  ⟨3275356,3580287⟩,
  ⟨3275310,3580245⟩,
  ⟨3275263,3580204⟩,
  ⟨3275217,3580163⟩,
  ⟨3275170,3580121⟩,
  ⟨3275124,3580080⟩,
  ⟨3275077,3580039⟩,
  ⟨3275031,3579998⟩,
  ⟨3274985,3579956⟩,
  ⟨3274938,3579915⟩,
  ⟨3274892,3579874⟩,
  ⟨3274845,3579833⟩,
  ⟨3274799,3579791⟩,
  ⟨3274753,3579750⟩,
  ⟨3274706,3579709⟩
]

theorem screenA165100Block12640_12672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12640 screenA165100Boundary12672 screenA165100Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12640 screenA165100Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12672_12704 : List CellEndpoint := [
  ⟨3274660,3579668⟩,
  ⟨3274613,3579626⟩,
  ⟨3274567,3579585⟩,
  ⟨3274521,3579544⟩,
  ⟨3274474,3579503⟩,
  ⟨3274428,3579461⟩,
  ⟨3274381,3579420⟩,
  ⟨3274335,3579379⟩,
  ⟨3274289,3579338⟩,
  ⟨3274242,3579296⟩,
  ⟨3274196,3579255⟩,
  ⟨3274150,3579214⟩,
  ⟨3274103,3579173⟩,
  ⟨3274057,3579132⟩,
  ⟨3274010,3579090⟩,
  ⟨3273964,3579049⟩,
  ⟨3273918,3579008⟩,
  ⟨3273871,3578967⟩,
  ⟨3273825,3578926⟩,
  ⟨3273779,3578884⟩,
  ⟨3273732,3578843⟩,
  ⟨3273686,3578802⟩,
  ⟨3273640,3578761⟩,
  ⟨3273593,3578720⟩,
  ⟨3273547,3578678⟩,
  ⟨3273501,3578637⟩,
  ⟨3273454,3578596⟩,
  ⟨3273408,3578555⟩,
  ⟨3273362,3578514⟩,
  ⟨3273315,3578473⟩,
  ⟨3273269,3578431⟩,
  ⟨3273223,3578390⟩
]

theorem screenA165100Block12672_12704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12672 screenA165100Boundary12704 screenA165100Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12672 screenA165100Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12704_12736 : List CellEndpoint := [
  ⟨3273176,3578349⟩,
  ⟨3273130,3578308⟩,
  ⟨3273084,3578267⟩,
  ⟨3273038,3578226⟩,
  ⟨3272991,3578185⟩,
  ⟨3272945,3578143⟩,
  ⟨3272899,3578102⟩,
  ⟨3272852,3578061⟩,
  ⟨3272806,3578020⟩,
  ⟨3272760,3577979⟩,
  ⟨3272714,3577938⟩,
  ⟨3272667,3577897⟩,
  ⟨3272621,3577856⟩,
  ⟨3272575,3577814⟩,
  ⟨3272528,3577773⟩,
  ⟨3272482,3577732⟩,
  ⟨3272436,3577691⟩,
  ⟨3272390,3577650⟩,
  ⟨3272343,3577609⟩,
  ⟨3272297,3577568⟩,
  ⟨3272251,3577527⟩,
  ⟨3272205,3577486⟩,
  ⟨3272158,3577444⟩,
  ⟨3272112,3577403⟩,
  ⟨3272066,3577362⟩,
  ⟨3272020,3577321⟩,
  ⟨3271973,3577280⟩,
  ⟨3271927,3577239⟩,
  ⟨3271881,3577198⟩,
  ⟨3271835,3577157⟩,
  ⟨3271788,3577116⟩,
  ⟨3271742,3577075⟩
]

theorem screenA165100Block12704_12736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12704 screenA165100Boundary12736 screenA165100Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12704 screenA165100Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12736_12768 : List CellEndpoint := [
  ⟨3271696,3577034⟩,
  ⟨3271650,3576993⟩,
  ⟨3271603,3576952⟩,
  ⟨3271557,3576910⟩,
  ⟨3271511,3576869⟩,
  ⟨3271465,3576828⟩,
  ⟨3271419,3576787⟩,
  ⟨3271372,3576746⟩,
  ⟨3271326,3576705⟩,
  ⟨3271280,3576664⟩,
  ⟨3271234,3576623⟩,
  ⟨3271188,3576582⟩,
  ⟨3271141,3576541⟩,
  ⟨3271095,3576500⟩,
  ⟨3271049,3576459⟩,
  ⟨3271003,3576418⟩,
  ⟨3270957,3576377⟩,
  ⟨3270910,3576336⟩,
  ⟨3270864,3576295⟩,
  ⟨3270818,3576254⟩,
  ⟨3270772,3576213⟩,
  ⟨3270726,3576172⟩,
  ⟨3270680,3576131⟩,
  ⟨3270633,3576090⟩,
  ⟨3270587,3576049⟩,
  ⟨3270541,3576008⟩,
  ⟨3270495,3575967⟩,
  ⟨3270449,3575926⟩,
  ⟨3270403,3575885⟩,
  ⟨3270357,3575844⟩,
  ⟨3270310,3575803⟩,
  ⟨3270264,3575762⟩
]

theorem screenA165100Block12736_12768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12736 screenA165100Boundary12768 screenA165100Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12736 screenA165100Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12768_12800 : List CellEndpoint := [
  ⟨3270218,3575721⟩,
  ⟨3270172,3575680⟩,
  ⟨3270126,3575639⟩,
  ⟨3270080,3575598⟩,
  ⟨3270034,3575557⟩,
  ⟨3269987,3575516⟩,
  ⟨3269941,3575475⟩,
  ⟨3269895,3575434⟩,
  ⟨3269849,3575393⟩,
  ⟨3269803,3575352⟩,
  ⟨3269757,3575311⟩,
  ⟨3269711,3575270⟩,
  ⟨3269665,3575230⟩,
  ⟨3269619,3575189⟩,
  ⟨3269572,3575148⟩,
  ⟨3269526,3575107⟩,
  ⟨3269480,3575066⟩,
  ⟨3269434,3575025⟩,
  ⟨3269388,3574984⟩,
  ⟨3269342,3574943⟩,
  ⟨3269296,3574902⟩,
  ⟨3269250,3574861⟩,
  ⟨3269204,3574820⟩,
  ⟨3269158,3574779⟩,
  ⟨3269112,3574738⟩,
  ⟨3269066,3574698⟩,
  ⟨3269019,3574657⟩,
  ⟨3268973,3574616⟩,
  ⟨3268927,3574575⟩,
  ⟨3268881,3574534⟩,
  ⟨3268835,3574493⟩,
  ⟨3268789,3574452⟩
]

theorem screenA165100Block12768_12800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12768 screenA165100Boundary12800 screenA165100Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12768 screenA165100Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12288_12352 : List CellEndpoint := screenA165100Rows12288_12320++screenA165100Rows12320_12352
theorem screenA165100Block12288_12352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary12352 screenA165100Rows12288_12352 :=
  screenA165100Block12288_12320.append screenA165100Block12320_12352

def screenA165100Rows12352_12416 : List CellEndpoint := screenA165100Rows12352_12384++screenA165100Rows12384_12416
theorem screenA165100Block12352_12416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12352 screenA165100Boundary12416 screenA165100Rows12352_12416 :=
  screenA165100Block12352_12384.append screenA165100Block12384_12416

def screenA165100Rows12288_12416 : List CellEndpoint := screenA165100Rows12288_12352++screenA165100Rows12352_12416
theorem screenA165100Block12288_12416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary12416 screenA165100Rows12288_12416 :=
  screenA165100Block12288_12352.append screenA165100Block12352_12416

def screenA165100Rows12416_12480 : List CellEndpoint := screenA165100Rows12416_12448++screenA165100Rows12448_12480
theorem screenA165100Block12416_12480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12416 screenA165100Boundary12480 screenA165100Rows12416_12480 :=
  screenA165100Block12416_12448.append screenA165100Block12448_12480

def screenA165100Rows12480_12544 : List CellEndpoint := screenA165100Rows12480_12512++screenA165100Rows12512_12544
theorem screenA165100Block12480_12544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12480 screenA165100Boundary12544 screenA165100Rows12480_12544 :=
  screenA165100Block12480_12512.append screenA165100Block12512_12544

def screenA165100Rows12416_12544 : List CellEndpoint := screenA165100Rows12416_12480++screenA165100Rows12480_12544
theorem screenA165100Block12416_12544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12416 screenA165100Boundary12544 screenA165100Rows12416_12544 :=
  screenA165100Block12416_12480.append screenA165100Block12480_12544

def screenA165100Rows12288_12544 : List CellEndpoint := screenA165100Rows12288_12416++screenA165100Rows12416_12544
theorem screenA165100Block12288_12544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary12544 screenA165100Rows12288_12544 :=
  screenA165100Block12288_12416.append screenA165100Block12416_12544

def screenA165100Rows12544_12608 : List CellEndpoint := screenA165100Rows12544_12576++screenA165100Rows12576_12608
theorem screenA165100Block12544_12608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12544 screenA165100Boundary12608 screenA165100Rows12544_12608 :=
  screenA165100Block12544_12576.append screenA165100Block12576_12608

def screenA165100Rows12608_12672 : List CellEndpoint := screenA165100Rows12608_12640++screenA165100Rows12640_12672
theorem screenA165100Block12608_12672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12608 screenA165100Boundary12672 screenA165100Rows12608_12672 :=
  screenA165100Block12608_12640.append screenA165100Block12640_12672

def screenA165100Rows12544_12672 : List CellEndpoint := screenA165100Rows12544_12608++screenA165100Rows12608_12672
theorem screenA165100Block12544_12672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12544 screenA165100Boundary12672 screenA165100Rows12544_12672 :=
  screenA165100Block12544_12608.append screenA165100Block12608_12672

def screenA165100Rows12672_12736 : List CellEndpoint := screenA165100Rows12672_12704++screenA165100Rows12704_12736
theorem screenA165100Block12672_12736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12672 screenA165100Boundary12736 screenA165100Rows12672_12736 :=
  screenA165100Block12672_12704.append screenA165100Block12704_12736

def screenA165100Rows12736_12800 : List CellEndpoint := screenA165100Rows12736_12768++screenA165100Rows12768_12800
theorem screenA165100Block12736_12800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12736 screenA165100Boundary12800 screenA165100Rows12736_12800 :=
  screenA165100Block12736_12768.append screenA165100Block12768_12800

def screenA165100Rows12672_12800 : List CellEndpoint := screenA165100Rows12672_12736++screenA165100Rows12736_12800
theorem screenA165100Block12672_12800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12672 screenA165100Boundary12800 screenA165100Rows12672_12800 :=
  screenA165100Block12672_12736.append screenA165100Block12736_12800

def screenA165100Rows12544_12800 : List CellEndpoint := screenA165100Rows12544_12672++screenA165100Rows12672_12800
theorem screenA165100Block12544_12800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12544 screenA165100Boundary12800 screenA165100Rows12544_12800 :=
  screenA165100Block12544_12672.append screenA165100Block12672_12800

def screenA165100Rows12288_12800 : List CellEndpoint := screenA165100Rows12288_12544++screenA165100Rows12544_12800
theorem screenA165100Block12288_12800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary12800 screenA165100Rows12288_12800 :=
  screenA165100Block12288_12544.append screenA165100Block12544_12800

end V8.RealModel.ScreenGrid
