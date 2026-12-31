import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows13824_13856 : List CellEndpoint := [
  ⟨3300780,3604585⟩,
  ⟨3300737,3604547⟩,
  ⟨3300695,3604509⟩,
  ⟨3300653,3604472⟩,
  ⟨3300610,3604434⟩,
  ⟨3300568,3604397⟩,
  ⟨3300525,3604359⟩,
  ⟨3300483,3604322⟩,
  ⟨3300441,3604284⟩,
  ⟨3300398,3604247⟩,
  ⟨3300356,3604209⟩,
  ⟨3300313,3604171⟩,
  ⟨3300271,3604134⟩,
  ⟨3300229,3604096⟩,
  ⟨3300186,3604059⟩,
  ⟨3300144,3604021⟩,
  ⟨3300101,3603984⟩,
  ⟨3300059,3603946⟩,
  ⟨3300017,3603909⟩,
  ⟨3299974,3603871⟩,
  ⟨3299932,3603834⟩,
  ⟨3299890,3603796⟩,
  ⟨3299847,3603758⟩,
  ⟨3299805,3603721⟩,
  ⟨3299763,3603683⟩,
  ⟨3299720,3603646⟩,
  ⟨3299678,3603608⟩,
  ⟨3299635,3603571⟩,
  ⟨3299593,3603533⟩,
  ⟨3299551,3603496⟩,
  ⟨3299508,3603458⟩,
  ⟨3299466,3603421⟩
]

theorem screenA213700Block13824_13856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13824 screenA213700Boundary13856 screenA213700Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13824 screenA213700Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13856_13888 : List CellEndpoint := [
  ⟨3299424,3603383⟩,
  ⟨3299381,3603346⟩,
  ⟨3299339,3603308⟩,
  ⟨3299297,3603271⟩,
  ⟨3299254,3603233⟩,
  ⟨3299212,3603196⟩,
  ⟨3299170,3603158⟩,
  ⟨3299127,3603121⟩,
  ⟨3299085,3603083⟩,
  ⟨3299043,3603046⟩,
  ⟨3299001,3603008⟩,
  ⟨3298958,3602971⟩,
  ⟨3298916,3602934⟩,
  ⟨3298874,3602896⟩,
  ⟨3298831,3602859⟩,
  ⟨3298789,3602821⟩,
  ⟨3298747,3602784⟩,
  ⟨3298704,3602746⟩,
  ⟨3298662,3602709⟩,
  ⟨3298620,3602671⟩,
  ⟨3298578,3602634⟩,
  ⟨3298535,3602596⟩,
  ⟨3298493,3602559⟩,
  ⟨3298451,3602521⟩,
  ⟨3298408,3602484⟩,
  ⟨3298366,3602447⟩,
  ⟨3298324,3602409⟩,
  ⟨3298282,3602372⟩,
  ⟨3298239,3602334⟩,
  ⟨3298197,3602297⟩,
  ⟨3298155,3602259⟩,
  ⟨3298113,3602222⟩
]

theorem screenA213700Block13856_13888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13856 screenA213700Boundary13888 screenA213700Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13856 screenA213700Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13888_13920 : List CellEndpoint := [
  ⟨3298070,3602185⟩,
  ⟨3298028,3602147⟩,
  ⟨3297986,3602110⟩,
  ⟨3297944,3602072⟩,
  ⟨3297901,3602035⟩,
  ⟨3297859,3601997⟩,
  ⟨3297817,3601960⟩,
  ⟨3297775,3601923⟩,
  ⟨3297732,3601885⟩,
  ⟨3297690,3601848⟩,
  ⟨3297648,3601810⟩,
  ⟨3297606,3601773⟩,
  ⟨3297563,3601736⟩,
  ⟨3297521,3601698⟩,
  ⟨3297479,3601661⟩,
  ⟨3297437,3601623⟩,
  ⟨3297394,3601586⟩,
  ⟨3297352,3601549⟩,
  ⟨3297310,3601511⟩,
  ⟨3297268,3601474⟩,
  ⟨3297226,3601436⟩,
  ⟨3297183,3601399⟩,
  ⟨3297141,3601362⟩,
  ⟨3297099,3601324⟩,
  ⟨3297057,3601287⟩,
  ⟨3297015,3601250⟩,
  ⟨3296972,3601212⟩,
  ⟨3296930,3601175⟩,
  ⟨3296888,3601138⟩,
  ⟨3296846,3601100⟩,
  ⟨3296804,3601063⟩,
  ⟨3296761,3601025⟩
]

theorem screenA213700Block13888_13920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13888 screenA213700Boundary13920 screenA213700Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13888 screenA213700Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13920_13952 : List CellEndpoint := [
  ⟨3296719,3600988⟩,
  ⟨3296677,3600951⟩,
  ⟨3296635,3600913⟩,
  ⟨3296593,3600876⟩,
  ⟨3296550,3600839⟩,
  ⟨3296508,3600801⟩,
  ⟨3296466,3600764⟩,
  ⟨3296424,3600727⟩,
  ⟨3296382,3600689⟩,
  ⟨3296340,3600652⟩,
  ⟨3296297,3600615⟩,
  ⟨3296255,3600577⟩,
  ⟨3296213,3600540⟩,
  ⟨3296171,3600503⟩,
  ⟨3296129,3600465⟩,
  ⟨3296087,3600428⟩,
  ⟨3296044,3600391⟩,
  ⟨3296002,3600353⟩,
  ⟨3295960,3600316⟩,
  ⟨3295918,3600279⟩,
  ⟨3295876,3600242⟩,
  ⟨3295834,3600204⟩,
  ⟨3295791,3600167⟩,
  ⟨3295749,3600130⟩,
  ⟨3295707,3600092⟩,
  ⟨3295665,3600055⟩,
  ⟨3295623,3600018⟩,
  ⟨3295581,3599981⟩,
  ⟨3295539,3599943⟩,
  ⟨3295497,3599906⟩,
  ⟨3295454,3599869⟩,
  ⟨3295412,3599831⟩
]

theorem screenA213700Block13920_13952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13920 screenA213700Boundary13952 screenA213700Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13920 screenA213700Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13952_13984 : List CellEndpoint := [
  ⟨3295370,3599794⟩,
  ⟨3295328,3599757⟩,
  ⟨3295286,3599720⟩,
  ⟨3295244,3599682⟩,
  ⟨3295202,3599645⟩,
  ⟨3295160,3599608⟩,
  ⟨3295117,3599570⟩,
  ⟨3295075,3599533⟩,
  ⟨3295033,3599496⟩,
  ⟨3294991,3599459⟩,
  ⟨3294949,3599421⟩,
  ⟨3294907,3599384⟩,
  ⟨3294865,3599347⟩,
  ⟨3294823,3599310⟩,
  ⟨3294781,3599272⟩,
  ⟨3294739,3599235⟩,
  ⟨3294697,3599198⟩,
  ⟨3294654,3599161⟩,
  ⟨3294612,3599124⟩,
  ⟨3294570,3599086⟩,
  ⟨3294528,3599049⟩,
  ⟨3294486,3599012⟩,
  ⟨3294444,3598975⟩,
  ⟨3294402,3598937⟩,
  ⟨3294360,3598900⟩,
  ⟨3294318,3598863⟩,
  ⟨3294276,3598826⟩,
  ⟨3294234,3598788⟩,
  ⟨3294192,3598751⟩,
  ⟨3294150,3598714⟩,
  ⟨3294108,3598677⟩,
  ⟨3294066,3598640⟩
]

theorem screenA213700Block13952_13984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13952 screenA213700Boundary13984 screenA213700Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13952 screenA213700Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13984_14016 : List CellEndpoint := [
  ⟨3294024,3598602⟩,
  ⟨3293982,3598565⟩,
  ⟨3293939,3598528⟩,
  ⟨3293897,3598491⟩,
  ⟨3293855,3598454⟩,
  ⟨3293813,3598416⟩,
  ⟨3293771,3598379⟩,
  ⟨3293729,3598342⟩,
  ⟨3293687,3598305⟩,
  ⟨3293645,3598268⟩,
  ⟨3293603,3598231⟩,
  ⟨3293561,3598193⟩,
  ⟨3293519,3598156⟩,
  ⟨3293477,3598119⟩,
  ⟨3293435,3598082⟩,
  ⟨3293393,3598045⟩,
  ⟨3293351,3598008⟩,
  ⟨3293309,3597970⟩,
  ⟨3293267,3597933⟩,
  ⟨3293225,3597896⟩,
  ⟨3293183,3597859⟩,
  ⟨3293141,3597822⟩,
  ⟨3293099,3597785⟩,
  ⟨3293057,3597747⟩,
  ⟨3293015,3597710⟩,
  ⟨3292973,3597673⟩,
  ⟨3292931,3597636⟩,
  ⟨3292889,3597599⟩,
  ⟨3292847,3597562⟩,
  ⟨3292805,3597525⟩,
  ⟨3292763,3597487⟩,
  ⟨3292721,3597450⟩
]

theorem screenA213700Block13984_14016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13984 screenA213700Boundary14016 screenA213700Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13984 screenA213700Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14016_14048 : List CellEndpoint := [
  ⟨3292679,3597413⟩,
  ⟨3292637,3597376⟩,
  ⟨3292596,3597339⟩,
  ⟨3292554,3597302⟩,
  ⟨3292512,3597265⟩,
  ⟨3292470,3597228⟩,
  ⟨3292428,3597190⟩,
  ⟨3292386,3597153⟩,
  ⟨3292344,3597116⟩,
  ⟨3292302,3597079⟩,
  ⟨3292260,3597042⟩,
  ⟨3292218,3597005⟩,
  ⟨3292176,3596968⟩,
  ⟨3292134,3596931⟩,
  ⟨3292092,3596894⟩,
  ⟨3292050,3596857⟩,
  ⟨3292008,3596819⟩,
  ⟨3291966,3596782⟩,
  ⟨3291924,3596745⟩,
  ⟨3291882,3596708⟩,
  ⟨3291840,3596671⟩,
  ⟨3291799,3596634⟩,
  ⟨3291757,3596597⟩,
  ⟨3291715,3596560⟩,
  ⟨3291673,3596523⟩,
  ⟨3291631,3596486⟩,
  ⟨3291589,3596449⟩,
  ⟨3291547,3596412⟩,
  ⟨3291505,3596375⟩,
  ⟨3291463,3596337⟩,
  ⟨3291421,3596300⟩,
  ⟨3291379,3596263⟩
]

theorem screenA213700Block14016_14048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14016 screenA213700Boundary14048 screenA213700Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14016 screenA213700Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14048_14080 : List CellEndpoint := [
  ⟨3291338,3596226⟩,
  ⟨3291296,3596189⟩,
  ⟨3291254,3596152⟩,
  ⟨3291212,3596115⟩,
  ⟨3291170,3596078⟩,
  ⟨3291128,3596041⟩,
  ⟨3291086,3596004⟩,
  ⟨3291044,3595967⟩,
  ⟨3291002,3595930⟩,
  ⟨3290961,3595893⟩,
  ⟨3290919,3595856⟩,
  ⟨3290877,3595819⟩,
  ⟨3290835,3595782⟩,
  ⟨3290793,3595745⟩,
  ⟨3290751,3595708⟩,
  ⟨3290709,3595671⟩,
  ⟨3290667,3595634⟩,
  ⟨3290626,3595597⟩,
  ⟨3290584,3595560⟩,
  ⟨3290542,3595523⟩,
  ⟨3290500,3595486⟩,
  ⟨3290458,3595449⟩,
  ⟨3290416,3595412⟩,
  ⟨3290374,3595375⟩,
  ⟨3290332,3595338⟩,
  ⟨3290291,3595301⟩,
  ⟨3290249,3595264⟩,
  ⟨3290207,3595227⟩,
  ⟨3290165,3595190⟩,
  ⟨3290123,3595153⟩,
  ⟨3290081,3595116⟩,
  ⟨3290040,3595079⟩
]

theorem screenA213700Block14048_14080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14048 screenA213700Boundary14080 screenA213700Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14048 screenA213700Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14080_14112 : List CellEndpoint := [
  ⟨3289998,3595042⟩,
  ⟨3289956,3595005⟩,
  ⟨3289914,3594968⟩,
  ⟨3289872,3594931⟩,
  ⟨3289830,3594894⟩,
  ⟨3289789,3594857⟩,
  ⟨3289747,3594820⟩,
  ⟨3289705,3594783⟩,
  ⟨3289663,3594746⟩,
  ⟨3289621,3594709⟩,
  ⟨3289580,3594672⟩,
  ⟨3289538,3594635⟩,
  ⟨3289496,3594598⟩,
  ⟨3289454,3594561⟩,
  ⟨3289412,3594524⟩,
  ⟨3289371,3594487⟩,
  ⟨3289329,3594450⟩,
  ⟨3289287,3594413⟩,
  ⟨3289245,3594376⟩,
  ⟨3289203,3594340⟩,
  ⟨3289162,3594303⟩,
  ⟨3289120,3594266⟩,
  ⟨3289078,3594229⟩,
  ⟨3289036,3594192⟩,
  ⟨3288994,3594155⟩,
  ⟨3288953,3594118⟩,
  ⟨3288911,3594081⟩,
  ⟨3288869,3594044⟩,
  ⟨3288827,3594007⟩,
  ⟨3288786,3593970⟩,
  ⟨3288744,3593933⟩,
  ⟨3288702,3593896⟩
]

theorem screenA213700Block14080_14112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14080 screenA213700Boundary14112 screenA213700Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14080 screenA213700Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14112_14144 : List CellEndpoint := [
  ⟨3288660,3593860⟩,
  ⟨3288619,3593823⟩,
  ⟨3288577,3593786⟩,
  ⟨3288535,3593749⟩,
  ⟨3288493,3593712⟩,
  ⟨3288452,3593675⟩,
  ⟨3288410,3593638⟩,
  ⟨3288368,3593601⟩,
  ⟨3288326,3593564⟩,
  ⟨3288285,3593527⟩,
  ⟨3288243,3593491⟩,
  ⟨3288201,3593454⟩,
  ⟨3288159,3593417⟩,
  ⟨3288118,3593380⟩,
  ⟨3288076,3593343⟩,
  ⟨3288034,3593306⟩,
  ⟨3287992,3593269⟩,
  ⟨3287951,3593232⟩,
  ⟨3287909,3593196⟩,
  ⟨3287867,3593159⟩,
  ⟨3287826,3593122⟩,
  ⟨3287784,3593085⟩,
  ⟨3287742,3593048⟩,
  ⟨3287700,3593011⟩,
  ⟨3287659,3592974⟩,
  ⟨3287617,3592938⟩,
  ⟨3287575,3592901⟩,
  ⟨3287534,3592864⟩,
  ⟨3287492,3592827⟩,
  ⟨3287450,3592790⟩,
  ⟨3287409,3592753⟩,
  ⟨3287367,3592717⟩
]

theorem screenA213700Block14112_14144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14112 screenA213700Boundary14144 screenA213700Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14112 screenA213700Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14144_14176 : List CellEndpoint := [
  ⟨3287325,3592680⟩,
  ⟨3287284,3592643⟩,
  ⟨3287242,3592606⟩,
  ⟨3287200,3592569⟩,
  ⟨3287158,3592532⟩,
  ⟨3287117,3592496⟩,
  ⟨3287075,3592459⟩,
  ⟨3287033,3592422⟩,
  ⟨3286992,3592385⟩,
  ⟨3286950,3592348⟩,
  ⟨3286908,3592311⟩,
  ⟨3286867,3592275⟩,
  ⟨3286825,3592238⟩,
  ⟨3286783,3592201⟩,
  ⟨3286742,3592164⟩,
  ⟨3286700,3592127⟩,
  ⟨3286659,3592091⟩,
  ⟨3286617,3592054⟩,
  ⟨3286575,3592017⟩,
  ⟨3286534,3591980⟩,
  ⟨3286492,3591943⟩,
  ⟨3286450,3591907⟩,
  ⟨3286409,3591870⟩,
  ⟨3286367,3591833⟩,
  ⟨3286325,3591796⟩,
  ⟨3286284,3591760⟩,
  ⟨3286242,3591723⟩,
  ⟨3286201,3591686⟩,
  ⟨3286159,3591649⟩,
  ⟨3286117,3591612⟩,
  ⟨3286076,3591576⟩,
  ⟨3286034,3591539⟩
]

theorem screenA213700Block14144_14176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14144 screenA213700Boundary14176 screenA213700Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14144 screenA213700Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14176_14208 : List CellEndpoint := [
  ⟨3285992,3591502⟩,
  ⟨3285951,3591465⟩,
  ⟨3285909,3591429⟩,
  ⟨3285868,3591392⟩,
  ⟨3285826,3591355⟩,
  ⟨3285784,3591318⟩,
  ⟨3285743,3591282⟩,
  ⟨3285701,3591245⟩,
  ⟨3285660,3591208⟩,
  ⟨3285618,3591171⟩,
  ⟨3285576,3591135⟩,
  ⟨3285535,3591098⟩,
  ⟨3285493,3591061⟩,
  ⟨3285452,3591024⟩,
  ⟨3285410,3590988⟩,
  ⟨3285369,3590951⟩,
  ⟨3285327,3590914⟩,
  ⟨3285285,3590878⟩,
  ⟨3285244,3590841⟩,
  ⟨3285202,3590804⟩,
  ⟨3285161,3590767⟩,
  ⟨3285119,3590731⟩,
  ⟨3285077,3590694⟩,
  ⟨3285036,3590657⟩,
  ⟨3284994,3590621⟩,
  ⟨3284953,3590584⟩,
  ⟨3284911,3590547⟩,
  ⟨3284870,3590510⟩,
  ⟨3284828,3590474⟩,
  ⟨3284787,3590437⟩,
  ⟨3284745,3590400⟩,
  ⟨3284703,3590364⟩
]

theorem screenA213700Block14176_14208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14176 screenA213700Boundary14208 screenA213700Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14176 screenA213700Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14208_14240 : List CellEndpoint := [
  ⟨3284662,3590327⟩,
  ⟨3284620,3590290⟩,
  ⟨3284579,3590254⟩,
  ⟨3284537,3590217⟩,
  ⟨3284496,3590180⟩,
  ⟨3284454,3590144⟩,
  ⟨3284413,3590107⟩,
  ⟨3284371,3590070⟩,
  ⟨3284330,3590034⟩,
  ⟨3284288,3589997⟩,
  ⟨3284247,3589960⟩,
  ⟨3284205,3589924⟩,
  ⟨3284163,3589887⟩,
  ⟨3284122,3589850⟩,
  ⟨3284080,3589814⟩,
  ⟨3284039,3589777⟩,
  ⟨3283997,3589740⟩,
  ⟨3283956,3589704⟩,
  ⟨3283914,3589667⟩,
  ⟨3283873,3589630⟩,
  ⟨3283831,3589594⟩,
  ⟨3283790,3589557⟩,
  ⟨3283748,3589520⟩,
  ⟨3283707,3589484⟩,
  ⟨3283665,3589447⟩,
  ⟨3283624,3589410⟩,
  ⟨3283582,3589374⟩,
  ⟨3283541,3589337⟩,
  ⟨3283499,3589301⟩,
  ⟨3283458,3589264⟩,
  ⟨3283416,3589227⟩,
  ⟨3283375,3589191⟩
]

theorem screenA213700Block14208_14240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14208 screenA213700Boundary14240 screenA213700Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14208 screenA213700Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14240_14272 : List CellEndpoint := [
  ⟨3283333,3589154⟩,
  ⟨3283292,3589117⟩,
  ⟨3283250,3589081⟩,
  ⟨3283209,3589044⟩,
  ⟨3283168,3589008⟩,
  ⟨3283126,3588971⟩,
  ⟨3283085,3588934⟩,
  ⟨3283043,3588898⟩,
  ⟨3283002,3588861⟩,
  ⟨3282960,3588825⟩,
  ⟨3282919,3588788⟩,
  ⟨3282877,3588751⟩,
  ⟨3282836,3588715⟩,
  ⟨3282794,3588678⟩,
  ⟨3282753,3588642⟩,
  ⟨3282711,3588605⟩,
  ⟨3282670,3588568⟩,
  ⟨3282629,3588532⟩,
  ⟨3282587,3588495⟩,
  ⟨3282546,3588459⟩,
  ⟨3282504,3588422⟩,
  ⟨3282463,3588386⟩,
  ⟨3282421,3588349⟩,
  ⟨3282380,3588312⟩,
  ⟨3282339,3588276⟩,
  ⟨3282297,3588239⟩,
  ⟨3282256,3588203⟩,
  ⟨3282214,3588166⟩,
  ⟨3282173,3588130⟩,
  ⟨3282131,3588093⟩,
  ⟨3282090,3588057⟩,
  ⟨3282049,3588020⟩
]

theorem screenA213700Block14240_14272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14240 screenA213700Boundary14272 screenA213700Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14240 screenA213700Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14272_14304 : List CellEndpoint := [
  ⟨3282007,3587983⟩,
  ⟨3281966,3587947⟩,
  ⟨3281924,3587910⟩,
  ⟨3281883,3587874⟩,
  ⟨3281842,3587837⟩,
  ⟨3281800,3587801⟩,
  ⟨3281759,3587764⟩,
  ⟨3281717,3587728⟩,
  ⟨3281676,3587691⟩,
  ⟨3281635,3587655⟩,
  ⟨3281593,3587618⟩,
  ⟨3281552,3587582⟩,
  ⟨3281510,3587545⟩,
  ⟨3281469,3587509⟩,
  ⟨3281428,3587472⟩,
  ⟨3281386,3587435⟩,
  ⟨3281345,3587399⟩,
  ⟨3281304,3587362⟩,
  ⟨3281262,3587326⟩,
  ⟨3281221,3587289⟩,
  ⟨3281180,3587253⟩,
  ⟨3281138,3587216⟩,
  ⟨3281097,3587180⟩,
  ⟨3281055,3587143⟩,
  ⟨3281014,3587107⟩,
  ⟨3280973,3587070⟩,
  ⟨3280931,3587034⟩,
  ⟨3280890,3586997⟩,
  ⟨3280849,3586961⟩,
  ⟨3280807,3586925⟩,
  ⟨3280766,3586888⟩,
  ⟨3280725,3586852⟩
]

theorem screenA213700Block14272_14304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14272 screenA213700Boundary14304 screenA213700Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14272 screenA213700Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows14304_14336 : List CellEndpoint := [
  ⟨3280683,3586815⟩,
  ⟨3280642,3586779⟩,
  ⟨3280601,3586742⟩,
  ⟨3280559,3586706⟩,
  ⟨3280518,3586669⟩,
  ⟨3280477,3586633⟩,
  ⟨3280435,3586596⟩,
  ⟨3280394,3586560⟩,
  ⟨3280353,3586523⟩,
  ⟨3280311,3586487⟩,
  ⟨3280270,3586450⟩,
  ⟨3280229,3586414⟩,
  ⟨3280187,3586378⟩,
  ⟨3280146,3586341⟩,
  ⟨3280105,3586305⟩,
  ⟨3280064,3586268⟩,
  ⟨3280022,3586232⟩,
  ⟨3279981,3586195⟩,
  ⟨3279940,3586159⟩,
  ⟨3279898,3586122⟩,
  ⟨3279857,3586086⟩,
  ⟨3279816,3586050⟩,
  ⟨3279774,3586013⟩,
  ⟨3279733,3585977⟩,
  ⟨3279692,3585940⟩,
  ⟨3279651,3585904⟩,
  ⟨3279609,3585867⟩,
  ⟨3279568,3585831⟩,
  ⟨3279527,3585795⟩,
  ⟨3279485,3585758⟩,
  ⟨3279444,3585722⟩,
  ⟨3279403,3585685⟩
]

theorem screenA213700Block14304_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14304 screenA213700Boundary14336 screenA213700Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 14304 screenA213700Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13824_13888 : List CellEndpoint := screenA213700Rows13824_13856++screenA213700Rows13856_13888
theorem screenA213700Block13824_13888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13824 screenA213700Boundary13888 screenA213700Rows13824_13888 :=
  screenA213700Block13824_13856.append screenA213700Block13856_13888

def screenA213700Rows13888_13952 : List CellEndpoint := screenA213700Rows13888_13920++screenA213700Rows13920_13952
theorem screenA213700Block13888_13952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13888 screenA213700Boundary13952 screenA213700Rows13888_13952 :=
  screenA213700Block13888_13920.append screenA213700Block13920_13952

def screenA213700Rows13824_13952 : List CellEndpoint := screenA213700Rows13824_13888++screenA213700Rows13888_13952
theorem screenA213700Block13824_13952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13824 screenA213700Boundary13952 screenA213700Rows13824_13952 :=
  screenA213700Block13824_13888.append screenA213700Block13888_13952

def screenA213700Rows13952_14016 : List CellEndpoint := screenA213700Rows13952_13984++screenA213700Rows13984_14016
theorem screenA213700Block13952_14016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13952 screenA213700Boundary14016 screenA213700Rows13952_14016 :=
  screenA213700Block13952_13984.append screenA213700Block13984_14016

def screenA213700Rows14016_14080 : List CellEndpoint := screenA213700Rows14016_14048++screenA213700Rows14048_14080
theorem screenA213700Block14016_14080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14016 screenA213700Boundary14080 screenA213700Rows14016_14080 :=
  screenA213700Block14016_14048.append screenA213700Block14048_14080

def screenA213700Rows13952_14080 : List CellEndpoint := screenA213700Rows13952_14016++screenA213700Rows14016_14080
theorem screenA213700Block13952_14080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13952 screenA213700Boundary14080 screenA213700Rows13952_14080 :=
  screenA213700Block13952_14016.append screenA213700Block14016_14080

def screenA213700Rows13824_14080 : List CellEndpoint := screenA213700Rows13824_13952++screenA213700Rows13952_14080
theorem screenA213700Block13824_14080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13824 screenA213700Boundary14080 screenA213700Rows13824_14080 :=
  screenA213700Block13824_13952.append screenA213700Block13952_14080

def screenA213700Rows14080_14144 : List CellEndpoint := screenA213700Rows14080_14112++screenA213700Rows14112_14144
theorem screenA213700Block14080_14144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14080 screenA213700Boundary14144 screenA213700Rows14080_14144 :=
  screenA213700Block14080_14112.append screenA213700Block14112_14144

def screenA213700Rows14144_14208 : List CellEndpoint := screenA213700Rows14144_14176++screenA213700Rows14176_14208
theorem screenA213700Block14144_14208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14144 screenA213700Boundary14208 screenA213700Rows14144_14208 :=
  screenA213700Block14144_14176.append screenA213700Block14176_14208

def screenA213700Rows14080_14208 : List CellEndpoint := screenA213700Rows14080_14144++screenA213700Rows14144_14208
theorem screenA213700Block14080_14208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14080 screenA213700Boundary14208 screenA213700Rows14080_14208 :=
  screenA213700Block14080_14144.append screenA213700Block14144_14208

def screenA213700Rows14208_14272 : List CellEndpoint := screenA213700Rows14208_14240++screenA213700Rows14240_14272
theorem screenA213700Block14208_14272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14208 screenA213700Boundary14272 screenA213700Rows14208_14272 :=
  screenA213700Block14208_14240.append screenA213700Block14240_14272

def screenA213700Rows14272_14336 : List CellEndpoint := screenA213700Rows14272_14304++screenA213700Rows14304_14336
theorem screenA213700Block14272_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14272 screenA213700Boundary14336 screenA213700Rows14272_14336 :=
  screenA213700Block14272_14304.append screenA213700Block14304_14336

def screenA213700Rows14208_14336 : List CellEndpoint := screenA213700Rows14208_14272++screenA213700Rows14272_14336
theorem screenA213700Block14208_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14208 screenA213700Boundary14336 screenA213700Rows14208_14336 :=
  screenA213700Block14208_14272.append screenA213700Block14272_14336

def screenA213700Rows14080_14336 : List CellEndpoint := screenA213700Rows14080_14208++screenA213700Rows14208_14336
theorem screenA213700Block14080_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14080 screenA213700Boundary14336 screenA213700Rows14080_14336 :=
  screenA213700Block14080_14208.append screenA213700Block14208_14336

def screenA213700Rows13824_14336 : List CellEndpoint := screenA213700Rows13824_14080++screenA213700Rows14080_14336
theorem screenA213700Block13824_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13824 screenA213700Boundary14336 screenA213700Rows13824_14336 :=
  screenA213700Block13824_14080.append screenA213700Block14080_14336

end V8.RealModel.ScreenGrid
