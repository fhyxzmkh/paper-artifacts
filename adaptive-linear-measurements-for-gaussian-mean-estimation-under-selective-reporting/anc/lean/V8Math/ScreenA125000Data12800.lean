import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows12800_12832 : List CellEndpoint := [
  ⟨3183438,3497006⟩,
  ⟨3183391,3496964⟩,
  ⟨3183344,3496922⟩,
  ⟨3183296,3496881⟩,
  ⟨3183249,3496839⟩,
  ⟨3183201,3496797⟩,
  ⟨3183154,3496756⟩,
  ⟨3183107,3496714⟩,
  ⟨3183059,3496672⟩,
  ⟨3183012,3496631⟩,
  ⟨3182965,3496589⟩,
  ⟨3182917,3496547⟩,
  ⟨3182870,3496506⟩,
  ⟨3182822,3496464⟩,
  ⟨3182775,3496422⟩,
  ⟨3182728,3496381⟩,
  ⟨3182680,3496339⟩,
  ⟨3182633,3496297⟩,
  ⟨3182586,3496256⟩,
  ⟨3182538,3496214⟩,
  ⟨3182491,3496173⟩,
  ⟨3182444,3496131⟩,
  ⟨3182396,3496089⟩,
  ⟨3182349,3496048⟩,
  ⟨3182302,3496006⟩,
  ⟨3182254,3495964⟩,
  ⟨3182207,3495923⟩,
  ⟨3182160,3495881⟩,
  ⟨3182112,3495840⟩,
  ⟨3182065,3495798⟩,
  ⟨3182018,3495756⟩,
  ⟨3181970,3495715⟩
]

theorem screenA125000Block12800_12832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12800 screenA125000Boundary12832 screenA125000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12800 screenA125000Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12832_12864 : List CellEndpoint := [
  ⟨3181923,3495673⟩,
  ⟨3181876,3495632⟩,
  ⟨3181828,3495590⟩,
  ⟨3181781,3495548⟩,
  ⟨3181734,3495507⟩,
  ⟨3181686,3495465⟩,
  ⟨3181639,3495424⟩,
  ⟨3181592,3495382⟩,
  ⟨3181545,3495341⟩,
  ⟨3181497,3495299⟩,
  ⟨3181450,3495257⟩,
  ⟨3181403,3495216⟩,
  ⟨3181355,3495174⟩,
  ⟨3181308,3495133⟩,
  ⟨3181261,3495091⟩,
  ⟨3181214,3495050⟩,
  ⟨3181166,3495008⟩,
  ⟨3181119,3494967⟩,
  ⟨3181072,3494925⟩,
  ⟨3181025,3494883⟩,
  ⟨3180977,3494842⟩,
  ⟨3180930,3494800⟩,
  ⟨3180883,3494759⟩,
  ⟨3180836,3494717⟩,
  ⟨3180788,3494676⟩,
  ⟨3180741,3494634⟩,
  ⟨3180694,3494593⟩,
  ⟨3180647,3494551⟩,
  ⟨3180599,3494510⟩,
  ⟨3180552,3494468⟩,
  ⟨3180505,3494427⟩,
  ⟨3180458,3494385⟩
]

theorem screenA125000Block12832_12864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12832 screenA125000Boundary12864 screenA125000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12832 screenA125000Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12864_12896 : List CellEndpoint := [
  ⟨3180410,3494344⟩,
  ⟨3180363,3494302⟩,
  ⟨3180316,3494261⟩,
  ⟨3180269,3494219⟩,
  ⟨3180222,3494178⟩,
  ⟨3180174,3494136⟩,
  ⟨3180127,3494095⟩,
  ⟨3180080,3494053⟩,
  ⟨3180033,3494012⟩,
  ⟨3179986,3493970⟩,
  ⟨3179938,3493929⟩,
  ⟨3179891,3493887⟩,
  ⟨3179844,3493846⟩,
  ⟨3179797,3493804⟩,
  ⟨3179750,3493763⟩,
  ⟨3179702,3493721⟩,
  ⟨3179655,3493680⟩,
  ⟨3179608,3493639⟩,
  ⟨3179561,3493597⟩,
  ⟨3179514,3493556⟩,
  ⟨3179467,3493514⟩,
  ⟨3179419,3493473⟩,
  ⟨3179372,3493431⟩,
  ⟨3179325,3493390⟩,
  ⟨3179278,3493348⟩,
  ⟨3179231,3493307⟩,
  ⟨3179184,3493266⟩,
  ⟨3179136,3493224⟩,
  ⟨3179089,3493183⟩,
  ⟨3179042,3493141⟩,
  ⟨3178995,3493100⟩,
  ⟨3178948,3493058⟩
]

theorem screenA125000Block12864_12896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12864 screenA125000Boundary12896 screenA125000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12864 screenA125000Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12896_12928 : List CellEndpoint := [
  ⟨3178901,3493017⟩,
  ⟨3178854,3492976⟩,
  ⟨3178806,3492934⟩,
  ⟨3178759,3492893⟩,
  ⟨3178712,3492851⟩,
  ⟨3178665,3492810⟩,
  ⟨3178618,3492769⟩,
  ⟨3178571,3492727⟩,
  ⟨3178524,3492686⟩,
  ⟨3178476,3492644⟩,
  ⟨3178429,3492603⟩,
  ⟨3178382,3492562⟩,
  ⟨3178335,3492520⟩,
  ⟨3178288,3492479⟩,
  ⟨3178241,3492437⟩,
  ⟨3178194,3492396⟩,
  ⟨3178147,3492355⟩,
  ⟨3178100,3492313⟩,
  ⟨3178053,3492272⟩,
  ⟨3178005,3492231⟩,
  ⟨3177958,3492189⟩,
  ⟨3177911,3492148⟩,
  ⟨3177864,3492107⟩,
  ⟨3177817,3492065⟩,
  ⟨3177770,3492024⟩,
  ⟨3177723,3491983⟩,
  ⟨3177676,3491941⟩,
  ⟨3177629,3491900⟩,
  ⟨3177582,3491858⟩,
  ⟨3177535,3491817⟩,
  ⟨3177488,3491776⟩,
  ⟨3177441,3491734⟩
]

theorem screenA125000Block12896_12928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12896 screenA125000Boundary12928 screenA125000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12896 screenA125000Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12928_12960 : List CellEndpoint := [
  ⟨3177393,3491693⟩,
  ⟨3177346,3491652⟩,
  ⟨3177299,3491611⟩,
  ⟨3177252,3491569⟩,
  ⟨3177205,3491528⟩,
  ⟨3177158,3491487⟩,
  ⟨3177111,3491445⟩,
  ⟨3177064,3491404⟩,
  ⟨3177017,3491363⟩,
  ⟨3176970,3491321⟩,
  ⟨3176923,3491280⟩,
  ⟨3176876,3491239⟩,
  ⟨3176829,3491197⟩,
  ⟨3176782,3491156⟩,
  ⟨3176735,3491115⟩,
  ⟨3176688,3491074⟩,
  ⟨3176641,3491032⟩,
  ⟨3176594,3490991⟩,
  ⟨3176547,3490950⟩,
  ⟨3176500,3490908⟩,
  ⟨3176453,3490867⟩,
  ⟨3176406,3490826⟩,
  ⟨3176359,3490785⟩,
  ⟨3176312,3490743⟩,
  ⟨3176265,3490702⟩,
  ⟨3176218,3490661⟩,
  ⟨3176171,3490620⟩,
  ⟨3176124,3490578⟩,
  ⟨3176077,3490537⟩,
  ⟨3176030,3490496⟩,
  ⟨3175983,3490455⟩,
  ⟨3175936,3490413⟩
]

theorem screenA125000Block12928_12960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12928 screenA125000Boundary12960 screenA125000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12928 screenA125000Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12960_12992 : List CellEndpoint := [
  ⟨3175889,3490372⟩,
  ⟨3175842,3490331⟩,
  ⟨3175795,3490290⟩,
  ⟨3175748,3490248⟩,
  ⟨3175701,3490207⟩,
  ⟨3175654,3490166⟩,
  ⟨3175607,3490125⟩,
  ⟨3175560,3490084⟩,
  ⟨3175514,3490042⟩,
  ⟨3175467,3490001⟩,
  ⟨3175420,3489960⟩,
  ⟨3175373,3489919⟩,
  ⟨3175326,3489878⟩,
  ⟨3175279,3489836⟩,
  ⟨3175232,3489795⟩,
  ⟨3175185,3489754⟩,
  ⟨3175138,3489713⟩,
  ⟨3175091,3489672⟩,
  ⟨3175044,3489630⟩,
  ⟨3174997,3489589⟩,
  ⟨3174950,3489548⟩,
  ⟨3174903,3489507⟩,
  ⟨3174856,3489466⟩,
  ⟨3174810,3489424⟩,
  ⟨3174763,3489383⟩,
  ⟨3174716,3489342⟩,
  ⟨3174669,3489301⟩,
  ⟨3174622,3489260⟩,
  ⟨3174575,3489219⟩,
  ⟨3174528,3489177⟩,
  ⟨3174481,3489136⟩,
  ⟨3174434,3489095⟩
]

theorem screenA125000Block12960_12992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12960 screenA125000Boundary12992 screenA125000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12960 screenA125000Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12992_13024 : List CellEndpoint := [
  ⟨3174388,3489054⟩,
  ⟨3174341,3489013⟩,
  ⟨3174294,3488972⟩,
  ⟨3174247,3488931⟩,
  ⟨3174200,3488889⟩,
  ⟨3174153,3488848⟩,
  ⟨3174106,3488807⟩,
  ⟨3174059,3488766⟩,
  ⟨3174013,3488725⟩,
  ⟨3173966,3488684⟩,
  ⟨3173919,3488643⟩,
  ⟨3173872,3488602⟩,
  ⟨3173825,3488560⟩,
  ⟨3173778,3488519⟩,
  ⟨3173731,3488478⟩,
  ⟨3173685,3488437⟩,
  ⟨3173638,3488396⟩,
  ⟨3173591,3488355⟩,
  ⟨3173544,3488314⟩,
  ⟨3173497,3488273⟩,
  ⟨3173450,3488232⟩,
  ⟨3173404,3488190⟩,
  ⟨3173357,3488149⟩,
  ⟨3173310,3488108⟩,
  ⟨3173263,3488067⟩,
  ⟨3173216,3488026⟩,
  ⟨3173169,3487985⟩,
  ⟨3173123,3487944⟩,
  ⟨3173076,3487903⟩,
  ⟨3173029,3487862⟩,
  ⟨3172982,3487821⟩,
  ⟨3172935,3487780⟩
]

theorem screenA125000Block12992_13024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12992 screenA125000Boundary13024 screenA125000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12992 screenA125000Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13024_13056 : List CellEndpoint := [
  ⟨3172889,3487739⟩,
  ⟨3172842,3487698⟩,
  ⟨3172795,3487657⟩,
  ⟨3172748,3487615⟩,
  ⟨3172701,3487574⟩,
  ⟨3172655,3487533⟩,
  ⟨3172608,3487492⟩,
  ⟨3172561,3487451⟩,
  ⟨3172514,3487410⟩,
  ⟨3172467,3487369⟩,
  ⟨3172421,3487328⟩,
  ⟨3172374,3487287⟩,
  ⟨3172327,3487246⟩,
  ⟨3172280,3487205⟩,
  ⟨3172234,3487164⟩,
  ⟨3172187,3487123⟩,
  ⟨3172140,3487082⟩,
  ⟨3172093,3487041⟩,
  ⟨3172047,3487000⟩,
  ⟨3172000,3486959⟩,
  ⟨3171953,3486918⟩,
  ⟨3171906,3486877⟩,
  ⟨3171860,3486836⟩,
  ⟨3171813,3486795⟩,
  ⟨3171766,3486754⟩,
  ⟨3171719,3486713⟩,
  ⟨3171673,3486672⟩,
  ⟨3171626,3486631⟩,
  ⟨3171579,3486590⟩,
  ⟨3171532,3486549⟩,
  ⟨3171486,3486508⟩,
  ⟨3171439,3486467⟩
]

theorem screenA125000Block13024_13056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13024 screenA125000Boundary13056 screenA125000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13024 screenA125000Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13056_13088 : List CellEndpoint := [
  ⟨3171392,3486426⟩,
  ⟨3171346,3486385⟩,
  ⟨3171299,3486344⟩,
  ⟨3171252,3486303⟩,
  ⟨3171205,3486262⟩,
  ⟨3171159,3486221⟩,
  ⟨3171112,3486180⟩,
  ⟨3171065,3486139⟩,
  ⟨3171019,3486098⟩,
  ⟨3170972,3486057⟩,
  ⟨3170925,3486016⟩,
  ⟨3170879,3485976⟩,
  ⟨3170832,3485935⟩,
  ⟨3170785,3485894⟩,
  ⟨3170739,3485853⟩,
  ⟨3170692,3485812⟩,
  ⟨3170645,3485771⟩,
  ⟨3170599,3485730⟩,
  ⟨3170552,3485689⟩,
  ⟨3170505,3485648⟩,
  ⟨3170459,3485607⟩,
  ⟨3170412,3485566⟩,
  ⟨3170365,3485525⟩,
  ⟨3170319,3485484⟩,
  ⟨3170272,3485443⟩,
  ⟨3170225,3485403⟩,
  ⟨3170179,3485362⟩,
  ⟨3170132,3485321⟩,
  ⟨3170085,3485280⟩,
  ⟨3170039,3485239⟩,
  ⟨3169992,3485198⟩,
  ⟨3169945,3485157⟩
]

theorem screenA125000Block13056_13088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13056 screenA125000Boundary13088 screenA125000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13056 screenA125000Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13088_13120 : List CellEndpoint := [
  ⟨3169899,3485116⟩,
  ⟨3169852,3485075⟩,
  ⟨3169805,3485035⟩,
  ⟨3169759,3484994⟩,
  ⟨3169712,3484953⟩,
  ⟨3169666,3484912⟩,
  ⟨3169619,3484871⟩,
  ⟨3169572,3484830⟩,
  ⟨3169526,3484789⟩,
  ⟨3169479,3484748⟩,
  ⟨3169433,3484708⟩,
  ⟨3169386,3484667⟩,
  ⟨3169339,3484626⟩,
  ⟨3169293,3484585⟩,
  ⟨3169246,3484544⟩,
  ⟨3169200,3484503⟩,
  ⟨3169153,3484462⟩,
  ⟨3169106,3484422⟩,
  ⟨3169060,3484381⟩,
  ⟨3169013,3484340⟩,
  ⟨3168967,3484299⟩,
  ⟨3168920,3484258⟩,
  ⟨3168874,3484217⟩,
  ⟨3168827,3484177⟩,
  ⟨3168780,3484136⟩,
  ⟨3168734,3484095⟩,
  ⟨3168687,3484054⟩,
  ⟨3168641,3484013⟩,
  ⟨3168594,3483972⟩,
  ⟨3168548,3483932⟩,
  ⟨3168501,3483891⟩,
  ⟨3168454,3483850⟩
]

theorem screenA125000Block13088_13120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13088 screenA125000Boundary13120 screenA125000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13088 screenA125000Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13120_13152 : List CellEndpoint := [
  ⟨3168408,3483809⟩,
  ⟨3168361,3483768⟩,
  ⟨3168315,3483728⟩,
  ⟨3168268,3483687⟩,
  ⟨3168222,3483646⟩,
  ⟨3168175,3483605⟩,
  ⟨3168129,3483564⟩,
  ⟨3168082,3483524⟩,
  ⟨3168036,3483483⟩,
  ⟨3167989,3483442⟩,
  ⟨3167943,3483401⟩,
  ⟨3167896,3483361⟩,
  ⟨3167850,3483320⟩,
  ⟨3167803,3483279⟩,
  ⟨3167756,3483238⟩,
  ⟨3167710,3483198⟩,
  ⟨3167663,3483157⟩,
  ⟨3167617,3483116⟩,
  ⟨3167570,3483075⟩,
  ⟨3167524,3483035⟩,
  ⟨3167477,3482994⟩,
  ⟨3167431,3482953⟩,
  ⟨3167384,3482912⟩,
  ⟨3167338,3482872⟩,
  ⟨3167291,3482831⟩,
  ⟨3167245,3482790⟩,
  ⟨3167199,3482749⟩,
  ⟨3167152,3482709⟩,
  ⟨3167106,3482668⟩,
  ⟨3167059,3482627⟩,
  ⟨3167013,3482586⟩,
  ⟨3166966,3482546⟩
]

theorem screenA125000Block13120_13152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13120 screenA125000Boundary13152 screenA125000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13120 screenA125000Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13152_13184 : List CellEndpoint := [
  ⟨3166920,3482505⟩,
  ⟨3166873,3482464⟩,
  ⟨3166827,3482424⟩,
  ⟨3166780,3482383⟩,
  ⟨3166734,3482342⟩,
  ⟨3166687,3482301⟩,
  ⟨3166641,3482261⟩,
  ⟨3166594,3482220⟩,
  ⟨3166548,3482179⟩,
  ⟨3166502,3482139⟩,
  ⟨3166455,3482098⟩,
  ⟨3166409,3482057⟩,
  ⟨3166362,3482017⟩,
  ⟨3166316,3481976⟩,
  ⟨3166269,3481935⟩,
  ⟨3166223,3481895⟩,
  ⟨3166176,3481854⟩,
  ⟨3166130,3481813⟩,
  ⟨3166084,3481773⟩,
  ⟨3166037,3481732⟩,
  ⟨3165991,3481691⟩,
  ⟨3165944,3481651⟩,
  ⟨3165898,3481610⟩,
  ⟨3165852,3481569⟩,
  ⟨3165805,3481529⟩,
  ⟨3165759,3481488⟩,
  ⟨3165712,3481447⟩,
  ⟨3165666,3481407⟩,
  ⟨3165620,3481366⟩,
  ⟨3165573,3481325⟩,
  ⟨3165527,3481285⟩,
  ⟨3165480,3481244⟩
]

theorem screenA125000Block13152_13184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13152 screenA125000Boundary13184 screenA125000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13152 screenA125000Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13184_13216 : List CellEndpoint := [
  ⟨3165434,3481203⟩,
  ⟨3165388,3481163⟩,
  ⟨3165341,3481122⟩,
  ⟨3165295,3481082⟩,
  ⟨3165248,3481041⟩,
  ⟨3165202,3481000⟩,
  ⟨3165156,3480960⟩,
  ⟨3165109,3480919⟩,
  ⟨3165063,3480879⟩,
  ⟨3165017,3480838⟩,
  ⟨3164970,3480797⟩,
  ⟨3164924,3480757⟩,
  ⟨3164878,3480716⟩,
  ⟨3164831,3480675⟩,
  ⟨3164785,3480635⟩,
  ⟨3164738,3480594⟩,
  ⟨3164692,3480554⟩,
  ⟨3164646,3480513⟩,
  ⟨3164599,3480473⟩,
  ⟨3164553,3480432⟩,
  ⟨3164507,3480391⟩,
  ⟨3164460,3480351⟩,
  ⟨3164414,3480310⟩,
  ⟨3164368,3480270⟩,
  ⟨3164321,3480229⟩,
  ⟨3164275,3480189⟩,
  ⟨3164229,3480148⟩,
  ⟨3164182,3480107⟩,
  ⟨3164136,3480067⟩,
  ⟨3164090,3480026⟩,
  ⟨3164044,3479986⟩,
  ⟨3163997,3479945⟩
]

theorem screenA125000Block13184_13216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13184 screenA125000Boundary13216 screenA125000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13184 screenA125000Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13216_13248 : List CellEndpoint := [
  ⟨3163951,3479905⟩,
  ⟨3163905,3479864⟩,
  ⟨3163858,3479824⟩,
  ⟨3163812,3479783⟩,
  ⟨3163766,3479743⟩,
  ⟨3163719,3479702⟩,
  ⟨3163673,3479661⟩,
  ⟨3163627,3479621⟩,
  ⟨3163581,3479580⟩,
  ⟨3163534,3479540⟩,
  ⟨3163488,3479499⟩,
  ⟨3163442,3479459⟩,
  ⟨3163396,3479418⟩,
  ⟨3163349,3479378⟩,
  ⟨3163303,3479337⟩,
  ⟨3163257,3479297⟩,
  ⟨3163210,3479256⟩,
  ⟨3163164,3479216⟩,
  ⟨3163118,3479175⟩,
  ⟨3163072,3479135⟩,
  ⟨3163025,3479094⟩,
  ⟨3162979,3479054⟩,
  ⟨3162933,3479013⟩,
  ⟨3162887,3478973⟩,
  ⟨3162841,3478932⟩,
  ⟨3162794,3478892⟩,
  ⟨3162748,3478851⟩,
  ⟨3162702,3478811⟩,
  ⟨3162656,3478770⟩,
  ⟨3162609,3478730⟩,
  ⟨3162563,3478690⟩,
  ⟨3162517,3478649⟩
]

theorem screenA125000Block13216_13248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13216 screenA125000Boundary13248 screenA125000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13216 screenA125000Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13248_13280 : List CellEndpoint := [
  ⟨3162471,3478609⟩,
  ⟨3162424,3478568⟩,
  ⟨3162378,3478528⟩,
  ⟨3162332,3478487⟩,
  ⟨3162286,3478447⟩,
  ⟨3162240,3478406⟩,
  ⟨3162193,3478366⟩,
  ⟨3162147,3478325⟩,
  ⟨3162101,3478285⟩,
  ⟨3162055,3478245⟩,
  ⟨3162009,3478204⟩,
  ⟨3161962,3478164⟩,
  ⟨3161916,3478123⟩,
  ⟨3161870,3478083⟩,
  ⟨3161824,3478042⟩,
  ⟨3161778,3478002⟩,
  ⟨3161732,3477962⟩,
  ⟨3161685,3477921⟩,
  ⟨3161639,3477881⟩,
  ⟨3161593,3477840⟩,
  ⟨3161547,3477800⟩,
  ⟨3161501,3477759⟩,
  ⟨3161455,3477719⟩,
  ⟨3161408,3477679⟩,
  ⟨3161362,3477638⟩,
  ⟨3161316,3477598⟩,
  ⟨3161270,3477558⟩,
  ⟨3161224,3477517⟩,
  ⟨3161178,3477477⟩,
  ⟨3161131,3477436⟩,
  ⟨3161085,3477396⟩,
  ⟨3161039,3477356⟩
]

theorem screenA125000Block13248_13280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13248 screenA125000Boundary13280 screenA125000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13248 screenA125000Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows13280_13312 : List CellEndpoint := [
  ⟨3160993,3477315⟩,
  ⟨3160947,3477275⟩,
  ⟨3160901,3477234⟩,
  ⟨3160855,3477194⟩,
  ⟨3160809,3477154⟩,
  ⟨3160762,3477113⟩,
  ⟨3160716,3477073⟩,
  ⟨3160670,3477033⟩,
  ⟨3160624,3476992⟩,
  ⟨3160578,3476952⟩,
  ⟨3160532,3476912⟩,
  ⟨3160486,3476871⟩,
  ⟨3160440,3476831⟩,
  ⟨3160393,3476791⟩,
  ⟨3160347,3476750⟩,
  ⟨3160301,3476710⟩,
  ⟨3160255,3476670⟩,
  ⟨3160209,3476629⟩,
  ⟨3160163,3476589⟩,
  ⟨3160117,3476549⟩,
  ⟨3160071,3476508⟩,
  ⟨3160025,3476468⟩,
  ⟨3159979,3476428⟩,
  ⟨3159932,3476387⟩,
  ⟨3159886,3476347⟩,
  ⟨3159840,3476307⟩,
  ⟨3159794,3476266⟩,
  ⟨3159748,3476226⟩,
  ⟨3159702,3476186⟩,
  ⟨3159656,3476145⟩,
  ⟨3159610,3476105⟩,
  ⟨3159564,3476065⟩
]

theorem screenA125000Block13280_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13280 screenA125000Boundary13312 screenA125000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 13280 screenA125000Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12800_12864 : List CellEndpoint := screenA125000Rows12800_12832++screenA125000Rows12832_12864
theorem screenA125000Block12800_12864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12800 screenA125000Boundary12864 screenA125000Rows12800_12864 :=
  screenA125000Block12800_12832.append screenA125000Block12832_12864

def screenA125000Rows12864_12928 : List CellEndpoint := screenA125000Rows12864_12896++screenA125000Rows12896_12928
theorem screenA125000Block12864_12928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12864 screenA125000Boundary12928 screenA125000Rows12864_12928 :=
  screenA125000Block12864_12896.append screenA125000Block12896_12928

def screenA125000Rows12800_12928 : List CellEndpoint := screenA125000Rows12800_12864++screenA125000Rows12864_12928
theorem screenA125000Block12800_12928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12800 screenA125000Boundary12928 screenA125000Rows12800_12928 :=
  screenA125000Block12800_12864.append screenA125000Block12864_12928

def screenA125000Rows12928_12992 : List CellEndpoint := screenA125000Rows12928_12960++screenA125000Rows12960_12992
theorem screenA125000Block12928_12992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12928 screenA125000Boundary12992 screenA125000Rows12928_12992 :=
  screenA125000Block12928_12960.append screenA125000Block12960_12992

def screenA125000Rows12992_13056 : List CellEndpoint := screenA125000Rows12992_13024++screenA125000Rows13024_13056
theorem screenA125000Block12992_13056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12992 screenA125000Boundary13056 screenA125000Rows12992_13056 :=
  screenA125000Block12992_13024.append screenA125000Block13024_13056

def screenA125000Rows12928_13056 : List CellEndpoint := screenA125000Rows12928_12992++screenA125000Rows12992_13056
theorem screenA125000Block12928_13056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12928 screenA125000Boundary13056 screenA125000Rows12928_13056 :=
  screenA125000Block12928_12992.append screenA125000Block12992_13056

def screenA125000Rows12800_13056 : List CellEndpoint := screenA125000Rows12800_12928++screenA125000Rows12928_13056
theorem screenA125000Block12800_13056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12800 screenA125000Boundary13056 screenA125000Rows12800_13056 :=
  screenA125000Block12800_12928.append screenA125000Block12928_13056

def screenA125000Rows13056_13120 : List CellEndpoint := screenA125000Rows13056_13088++screenA125000Rows13088_13120
theorem screenA125000Block13056_13120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13056 screenA125000Boundary13120 screenA125000Rows13056_13120 :=
  screenA125000Block13056_13088.append screenA125000Block13088_13120

def screenA125000Rows13120_13184 : List CellEndpoint := screenA125000Rows13120_13152++screenA125000Rows13152_13184
theorem screenA125000Block13120_13184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13120 screenA125000Boundary13184 screenA125000Rows13120_13184 :=
  screenA125000Block13120_13152.append screenA125000Block13152_13184

def screenA125000Rows13056_13184 : List CellEndpoint := screenA125000Rows13056_13120++screenA125000Rows13120_13184
theorem screenA125000Block13056_13184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13056 screenA125000Boundary13184 screenA125000Rows13056_13184 :=
  screenA125000Block13056_13120.append screenA125000Block13120_13184

def screenA125000Rows13184_13248 : List CellEndpoint := screenA125000Rows13184_13216++screenA125000Rows13216_13248
theorem screenA125000Block13184_13248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13184 screenA125000Boundary13248 screenA125000Rows13184_13248 :=
  screenA125000Block13184_13216.append screenA125000Block13216_13248

def screenA125000Rows13248_13312 : List CellEndpoint := screenA125000Rows13248_13280++screenA125000Rows13280_13312
theorem screenA125000Block13248_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13248 screenA125000Boundary13312 screenA125000Rows13248_13312 :=
  screenA125000Block13248_13280.append screenA125000Block13280_13312

def screenA125000Rows13184_13312 : List CellEndpoint := screenA125000Rows13184_13248++screenA125000Rows13248_13312
theorem screenA125000Block13184_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13184 screenA125000Boundary13312 screenA125000Rows13184_13312 :=
  screenA125000Block13184_13248.append screenA125000Block13248_13312

def screenA125000Rows13056_13312 : List CellEndpoint := screenA125000Rows13056_13184++screenA125000Rows13184_13312
theorem screenA125000Block13056_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13056 screenA125000Boundary13312 screenA125000Rows13056_13312 :=
  screenA125000Block13056_13184.append screenA125000Block13184_13312

def screenA125000Rows12800_13312 : List CellEndpoint := screenA125000Rows12800_13056++screenA125000Rows13056_13312
theorem screenA125000Block12800_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12800 screenA125000Boundary13312 screenA125000Rows12800_13312 :=
  screenA125000Block12800_13056.append screenA125000Block13056_13312

end V8.RealModel.ScreenGrid
