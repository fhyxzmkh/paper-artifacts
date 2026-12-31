import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows14336_14368 : List CellEndpoint := [
  ⟨3401237,3697693⟩,
  ⟨3401197,3697658⟩,
  ⟨3401157,3697622⟩,
  ⟨3401117,3697587⟩,
  ⟨3401078,3697552⟩,
  ⟨3401038,3697516⟩,
  ⟨3400998,3697481⟩,
  ⟨3400958,3697445⟩,
  ⟨3400918,3697410⟩,
  ⟨3400879,3697374⟩,
  ⟨3400839,3697339⟩,
  ⟨3400799,3697304⟩,
  ⟨3400759,3697268⟩,
  ⟨3400719,3697233⟩,
  ⟨3400680,3697197⟩,
  ⟨3400640,3697162⟩,
  ⟨3400600,3697127⟩,
  ⟨3400560,3697091⟩,
  ⟨3400520,3697056⟩,
  ⟨3400481,3697021⟩,
  ⟨3400441,3696985⟩,
  ⟨3400401,3696950⟩,
  ⟨3400361,3696914⟩,
  ⟨3400321,3696879⟩,
  ⟨3400282,3696844⟩,
  ⟨3400242,3696808⟩,
  ⟨3400202,3696773⟩,
  ⟨3400162,3696738⟩,
  ⟨3400123,3696702⟩,
  ⟨3400083,3696667⟩,
  ⟨3400043,3696631⟩,
  ⟨3400003,3696596⟩
]

theorem screenA322300Block14336_14368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary14368 screenA322300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14336 screenA322300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14368_14400 : List CellEndpoint := [
  ⟨3399963,3696561⟩,
  ⟨3399924,3696525⟩,
  ⟨3399884,3696490⟩,
  ⟨3399844,3696455⟩,
  ⟨3399804,3696419⟩,
  ⟨3399765,3696384⟩,
  ⟨3399725,3696349⟩,
  ⟨3399685,3696313⟩,
  ⟨3399645,3696278⟩,
  ⟨3399606,3696243⟩,
  ⟨3399566,3696207⟩,
  ⟨3399526,3696172⟩,
  ⟨3399486,3696137⟩,
  ⟨3399447,3696101⟩,
  ⟨3399407,3696066⟩,
  ⟨3399367,3696031⟩,
  ⟨3399328,3695995⟩,
  ⟨3399288,3695960⟩,
  ⟨3399248,3695925⟩,
  ⟨3399208,3695889⟩,
  ⟨3399169,3695854⟩,
  ⟨3399129,3695819⟩,
  ⟨3399089,3695783⟩,
  ⟨3399050,3695748⟩,
  ⟨3399010,3695713⟩,
  ⟨3398970,3695678⟩,
  ⟨3398930,3695642⟩,
  ⟨3398891,3695607⟩,
  ⟨3398851,3695572⟩,
  ⟨3398811,3695536⟩,
  ⟨3398772,3695501⟩,
  ⟨3398732,3695466⟩
]

theorem screenA322300Block14368_14400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14368 screenA322300Boundary14400 screenA322300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14368 screenA322300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14400_14432 : List CellEndpoint := [
  ⟨3398692,3695430⟩,
  ⟨3398653,3695395⟩,
  ⟨3398613,3695360⟩,
  ⟨3398573,3695325⟩,
  ⟨3398533,3695289⟩,
  ⟨3398494,3695254⟩,
  ⟨3398454,3695219⟩,
  ⟨3398414,3695184⟩,
  ⟨3398375,3695148⟩,
  ⟨3398335,3695113⟩,
  ⟨3398295,3695078⟩,
  ⟨3398256,3695042⟩,
  ⟨3398216,3695007⟩,
  ⟨3398176,3694972⟩,
  ⟨3398137,3694937⟩,
  ⟨3398097,3694901⟩,
  ⟨3398057,3694866⟩,
  ⟨3398018,3694831⟩,
  ⟨3397978,3694796⟩,
  ⟨3397938,3694760⟩,
  ⟨3397899,3694725⟩,
  ⟨3397859,3694690⟩,
  ⟨3397820,3694655⟩,
  ⟨3397780,3694619⟩,
  ⟨3397740,3694584⟩,
  ⟨3397701,3694549⟩,
  ⟨3397661,3694514⟩,
  ⟨3397621,3694479⟩,
  ⟨3397582,3694443⟩,
  ⟨3397542,3694408⟩,
  ⟨3397502,3694373⟩,
  ⟨3397463,3694338⟩
]

theorem screenA322300Block14400_14432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14400 screenA322300Boundary14432 screenA322300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14400 screenA322300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14432_14464 : List CellEndpoint := [
  ⟨3397423,3694302⟩,
  ⟨3397384,3694267⟩,
  ⟨3397344,3694232⟩,
  ⟨3397304,3694197⟩,
  ⟨3397265,3694162⟩,
  ⟨3397225,3694126⟩,
  ⟨3397186,3694091⟩,
  ⟨3397146,3694056⟩,
  ⟨3397106,3694021⟩,
  ⟨3397067,3693986⟩,
  ⟨3397027,3693950⟩,
  ⟨3396987,3693915⟩,
  ⟨3396948,3693880⟩,
  ⟨3396908,3693845⟩,
  ⟨3396869,3693810⟩,
  ⟨3396829,3693774⟩,
  ⟨3396789,3693739⟩,
  ⟨3396750,3693704⟩,
  ⟨3396710,3693669⟩,
  ⟨3396671,3693634⟩,
  ⟨3396631,3693599⟩,
  ⟨3396592,3693563⟩,
  ⟨3396552,3693528⟩,
  ⟨3396512,3693493⟩,
  ⟨3396473,3693458⟩,
  ⟨3396433,3693423⟩,
  ⟨3396394,3693388⟩,
  ⟨3396354,3693352⟩,
  ⟨3396314,3693317⟩,
  ⟨3396275,3693282⟩,
  ⟨3396235,3693247⟩,
  ⟨3396196,3693212⟩
]

theorem screenA322300Block14432_14464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14432 screenA322300Boundary14464 screenA322300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14432 screenA322300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14464_14496 : List CellEndpoint := [
  ⟨3396156,3693177⟩,
  ⟨3396117,3693141⟩,
  ⟨3396077,3693106⟩,
  ⟨3396038,3693071⟩,
  ⟨3395998,3693036⟩,
  ⟨3395958,3693001⟩,
  ⟨3395919,3692966⟩,
  ⟨3395879,3692931⟩,
  ⟨3395840,3692895⟩,
  ⟨3395800,3692860⟩,
  ⟨3395761,3692825⟩,
  ⟨3395721,3692790⟩,
  ⟨3395682,3692755⟩,
  ⟨3395642,3692720⟩,
  ⟨3395603,3692685⟩,
  ⟨3395563,3692650⟩,
  ⟨3395523,3692614⟩,
  ⟨3395484,3692579⟩,
  ⟨3395444,3692544⟩,
  ⟨3395405,3692509⟩,
  ⟨3395365,3692474⟩,
  ⟨3395326,3692439⟩,
  ⟨3395286,3692404⟩,
  ⟨3395247,3692369⟩,
  ⟨3395207,3692334⟩,
  ⟨3395168,3692299⟩,
  ⟨3395128,3692263⟩,
  ⟨3395089,3692228⟩,
  ⟨3395049,3692193⟩,
  ⟨3395010,3692158⟩,
  ⟨3394970,3692123⟩,
  ⟨3394931,3692088⟩
]

theorem screenA322300Block14464_14496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14464 screenA322300Boundary14496 screenA322300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14464 screenA322300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14496_14528 : List CellEndpoint := [
  ⟨3394891,3692053⟩,
  ⟨3394852,3692018⟩,
  ⟨3394812,3691983⟩,
  ⟨3394773,3691948⟩,
  ⟨3394733,3691913⟩,
  ⟨3394694,3691878⟩,
  ⟨3394654,3691842⟩,
  ⟨3394615,3691807⟩,
  ⟨3394575,3691772⟩,
  ⟨3394536,3691737⟩,
  ⟨3394496,3691702⟩,
  ⟨3394457,3691667⟩,
  ⟨3394418,3691632⟩,
  ⟨3394378,3691597⟩,
  ⟨3394339,3691562⟩,
  ⟨3394299,3691527⟩,
  ⟨3394260,3691492⟩,
  ⟨3394220,3691457⟩,
  ⟨3394181,3691422⟩,
  ⟨3394141,3691387⟩,
  ⟨3394102,3691352⟩,
  ⟨3394062,3691317⟩,
  ⟨3394023,3691282⟩,
  ⟨3393983,3691247⟩,
  ⟨3393944,3691212⟩,
  ⟨3393905,3691177⟩,
  ⟨3393865,3691142⟩,
  ⟨3393826,3691107⟩,
  ⟨3393786,3691072⟩,
  ⟨3393747,3691036⟩,
  ⟨3393707,3691001⟩,
  ⟨3393668,3690966⟩
]

theorem screenA322300Block14496_14528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14496 screenA322300Boundary14528 screenA322300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14496 screenA322300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14528_14560 : List CellEndpoint := [
  ⟨3393629,3690931⟩,
  ⟨3393589,3690896⟩,
  ⟨3393550,3690861⟩,
  ⟨3393510,3690826⟩,
  ⟨3393471,3690791⟩,
  ⟨3393431,3690756⟩,
  ⟨3393392,3690721⟩,
  ⟨3393353,3690686⟩,
  ⟨3393313,3690651⟩,
  ⟨3393274,3690616⟩,
  ⟨3393234,3690581⟩,
  ⟨3393195,3690546⟩,
  ⟨3393156,3690511⟩,
  ⟨3393116,3690476⟩,
  ⟨3393077,3690441⟩,
  ⟨3393037,3690406⟩,
  ⟨3392998,3690372⟩,
  ⟨3392959,3690337⟩,
  ⟨3392919,3690302⟩,
  ⟨3392880,3690267⟩,
  ⟨3392841,3690232⟩,
  ⟨3392801,3690197⟩,
  ⟨3392762,3690162⟩,
  ⟨3392722,3690127⟩,
  ⟨3392683,3690092⟩,
  ⟨3392644,3690057⟩,
  ⟨3392604,3690022⟩,
  ⟨3392565,3689987⟩,
  ⟨3392526,3689952⟩,
  ⟨3392486,3689917⟩,
  ⟨3392447,3689882⟩,
  ⟨3392407,3689847⟩
]

theorem screenA322300Block14528_14560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14528 screenA322300Boundary14560 screenA322300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14528 screenA322300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14560_14592 : List CellEndpoint := [
  ⟨3392368,3689812⟩,
  ⟨3392329,3689777⟩,
  ⟨3392289,3689742⟩,
  ⟨3392250,3689707⟩,
  ⟨3392211,3689672⟩,
  ⟨3392171,3689637⟩,
  ⟨3392132,3689602⟩,
  ⟨3392093,3689568⟩,
  ⟨3392053,3689533⟩,
  ⟨3392014,3689498⟩,
  ⟨3391975,3689463⟩,
  ⟨3391935,3689428⟩,
  ⟨3391896,3689393⟩,
  ⟨3391857,3689358⟩,
  ⟨3391817,3689323⟩,
  ⟨3391778,3689288⟩,
  ⟨3391739,3689253⟩,
  ⟨3391699,3689218⟩,
  ⟨3391660,3689183⟩,
  ⟨3391621,3689149⟩,
  ⟨3391581,3689114⟩,
  ⟨3391542,3689079⟩,
  ⟨3391503,3689044⟩,
  ⟨3391463,3689009⟩,
  ⟨3391424,3688974⟩,
  ⟨3391385,3688939⟩,
  ⟨3391345,3688904⟩,
  ⟨3391306,3688869⟩,
  ⟨3391267,3688834⟩,
  ⟨3391228,3688800⟩,
  ⟨3391188,3688765⟩,
  ⟨3391149,3688730⟩
]

theorem screenA322300Block14560_14592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14560 screenA322300Boundary14592 screenA322300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14560 screenA322300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14592_14624 : List CellEndpoint := [
  ⟨3391110,3688695⟩,
  ⟨3391070,3688660⟩,
  ⟨3391031,3688625⟩,
  ⟨3390992,3688590⟩,
  ⟨3390953,3688555⟩,
  ⟨3390913,3688521⟩,
  ⟨3390874,3688486⟩,
  ⟨3390835,3688451⟩,
  ⟨3390795,3688416⟩,
  ⟨3390756,3688381⟩,
  ⟨3390717,3688346⟩,
  ⟨3390678,3688311⟩,
  ⟨3390638,3688277⟩,
  ⟨3390599,3688242⟩,
  ⟨3390560,3688207⟩,
  ⟨3390520,3688172⟩,
  ⟨3390481,3688137⟩,
  ⟨3390442,3688102⟩,
  ⟨3390403,3688067⟩,
  ⟨3390363,3688033⟩,
  ⟨3390324,3687998⟩,
  ⟨3390285,3687963⟩,
  ⟨3390246,3687928⟩,
  ⟨3390206,3687893⟩,
  ⟨3390167,3687858⟩,
  ⟨3390128,3687824⟩,
  ⟨3390089,3687789⟩,
  ⟨3390049,3687754⟩,
  ⟨3390010,3687719⟩,
  ⟨3389971,3687684⟩,
  ⟨3389932,3687650⟩,
  ⟨3389892,3687615⟩
]

theorem screenA322300Block14592_14624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14592 screenA322300Boundary14624 screenA322300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14592 screenA322300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14624_14656 : List CellEndpoint := [
  ⟨3389853,3687580⟩,
  ⟨3389814,3687545⟩,
  ⟨3389775,3687510⟩,
  ⟨3389735,3687476⟩,
  ⟨3389696,3687441⟩,
  ⟨3389657,3687406⟩,
  ⟨3389618,3687371⟩,
  ⟨3389579,3687336⟩,
  ⟨3389539,3687302⟩,
  ⟨3389500,3687267⟩,
  ⟨3389461,3687232⟩,
  ⟨3389422,3687197⟩,
  ⟨3389382,3687162⟩,
  ⟨3389343,3687128⟩,
  ⟨3389304,3687093⟩,
  ⟨3389265,3687058⟩,
  ⟨3389226,3687023⟩,
  ⟨3389186,3686988⟩,
  ⟨3389147,3686954⟩,
  ⟨3389108,3686919⟩,
  ⟨3389069,3686884⟩,
  ⟨3389030,3686849⟩,
  ⟨3388991,3686815⟩,
  ⟨3388951,3686780⟩,
  ⟨3388912,3686745⟩,
  ⟨3388873,3686710⟩,
  ⟨3388834,3686676⟩,
  ⟨3388795,3686641⟩,
  ⟨3388755,3686606⟩,
  ⟨3388716,3686571⟩,
  ⟨3388677,3686537⟩,
  ⟨3388638,3686502⟩
]

theorem screenA322300Block14624_14656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14624 screenA322300Boundary14656 screenA322300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14624 screenA322300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14656_14688 : List CellEndpoint := [
  ⟨3388599,3686467⟩,
  ⟨3388560,3686432⟩,
  ⟨3388520,3686398⟩,
  ⟨3388481,3686363⟩,
  ⟨3388442,3686328⟩,
  ⟨3388403,3686293⟩,
  ⟨3388364,3686259⟩,
  ⟨3388325,3686224⟩,
  ⟨3388286,3686189⟩,
  ⟨3388246,3686154⟩,
  ⟨3388207,3686120⟩,
  ⟨3388168,3686085⟩,
  ⟨3388129,3686050⟩,
  ⟨3388090,3686016⟩,
  ⟨3388051,3685981⟩,
  ⟨3388012,3685946⟩,
  ⟨3387972,3685911⟩,
  ⟨3387933,3685877⟩,
  ⟨3387894,3685842⟩,
  ⟨3387855,3685807⟩,
  ⟨3387816,3685773⟩,
  ⟨3387777,3685738⟩,
  ⟨3387738,3685703⟩,
  ⟨3387699,3685668⟩,
  ⟨3387659,3685634⟩,
  ⟨3387620,3685599⟩,
  ⟨3387581,3685564⟩,
  ⟨3387542,3685530⟩,
  ⟨3387503,3685495⟩,
  ⟨3387464,3685460⟩,
  ⟨3387425,3685426⟩,
  ⟨3387386,3685391⟩
]

theorem screenA322300Block14656_14688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14656 screenA322300Boundary14688 screenA322300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14656 screenA322300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14688_14720 : List CellEndpoint := [
  ⟨3387347,3685356⟩,
  ⟨3387307,3685322⟩,
  ⟨3387268,3685287⟩,
  ⟨3387229,3685252⟩,
  ⟨3387190,3685218⟩,
  ⟨3387151,3685183⟩,
  ⟨3387112,3685148⟩,
  ⟨3387073,3685114⟩,
  ⟨3387034,3685079⟩,
  ⟨3386995,3685044⟩,
  ⟨3386956,3685010⟩,
  ⟨3386917,3684975⟩,
  ⟨3386878,3684940⟩,
  ⟨3386838,3684906⟩,
  ⟨3386799,3684871⟩,
  ⟨3386760,3684836⟩,
  ⟨3386721,3684802⟩,
  ⟨3386682,3684767⟩,
  ⟨3386643,3684732⟩,
  ⟨3386604,3684698⟩,
  ⟨3386565,3684663⟩,
  ⟨3386526,3684629⟩,
  ⟨3386487,3684594⟩,
  ⟨3386448,3684559⟩,
  ⟨3386409,3684525⟩,
  ⟨3386370,3684490⟩,
  ⟨3386331,3684455⟩,
  ⟨3386292,3684421⟩,
  ⟨3386253,3684386⟩,
  ⟨3386214,3684352⟩,
  ⟨3386175,3684317⟩,
  ⟨3386136,3684282⟩
]

theorem screenA322300Block14688_14720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14688 screenA322300Boundary14720 screenA322300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14688 screenA322300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14720_14752 : List CellEndpoint := [
  ⟨3386097,3684248⟩,
  ⟨3386058,3684213⟩,
  ⟨3386018,3684178⟩,
  ⟨3385979,3684144⟩,
  ⟨3385940,3684109⟩,
  ⟨3385901,3684075⟩,
  ⟨3385862,3684040⟩,
  ⟨3385823,3684005⟩,
  ⟨3385784,3683971⟩,
  ⟨3385745,3683936⟩,
  ⟨3385706,3683902⟩,
  ⟨3385667,3683867⟩,
  ⟨3385628,3683832⟩,
  ⟨3385589,3683798⟩,
  ⟨3385550,3683763⟩,
  ⟨3385511,3683729⟩,
  ⟨3385472,3683694⟩,
  ⟨3385433,3683660⟩,
  ⟨3385394,3683625⟩,
  ⟨3385355,3683590⟩,
  ⟨3385316,3683556⟩,
  ⟨3385277,3683521⟩,
  ⟨3385238,3683487⟩,
  ⟨3385199,3683452⟩,
  ⟨3385160,3683418⟩,
  ⟨3385121,3683383⟩,
  ⟨3385082,3683348⟩,
  ⟨3385043,3683314⟩,
  ⟨3385004,3683279⟩,
  ⟨3384965,3683245⟩,
  ⟨3384926,3683210⟩,
  ⟨3384887,3683176⟩
]

theorem screenA322300Block14720_14752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14720 screenA322300Boundary14752 screenA322300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14720 screenA322300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14752_14784 : List CellEndpoint := [
  ⟨3384849,3683141⟩,
  ⟨3384810,3683107⟩,
  ⟨3384771,3683072⟩,
  ⟨3384732,3683038⟩,
  ⟨3384693,3683003⟩,
  ⟨3384654,3682968⟩,
  ⟨3384615,3682934⟩,
  ⟨3384576,3682899⟩,
  ⟨3384537,3682865⟩,
  ⟨3384498,3682830⟩,
  ⟨3384459,3682796⟩,
  ⟨3384420,3682761⟩,
  ⟨3384381,3682727⟩,
  ⟨3384342,3682692⟩,
  ⟨3384303,3682658⟩,
  ⟨3384264,3682623⟩,
  ⟨3384225,3682589⟩,
  ⟨3384186,3682554⟩,
  ⟨3384147,3682520⟩,
  ⟨3384108,3682485⟩,
  ⟨3384069,3682451⟩,
  ⟨3384031,3682416⟩,
  ⟨3383992,3682382⟩,
  ⟨3383953,3682347⟩,
  ⟨3383914,3682313⟩,
  ⟨3383875,3682278⟩,
  ⟨3383836,3682244⟩,
  ⟨3383797,3682209⟩,
  ⟨3383758,3682175⟩,
  ⟨3383719,3682140⟩,
  ⟨3383680,3682106⟩,
  ⟨3383641,3682071⟩
]

theorem screenA322300Block14752_14784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14752 screenA322300Boundary14784 screenA322300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14752 screenA322300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14784_14816 : List CellEndpoint := [
  ⟨3383602,3682037⟩,
  ⟨3383563,3682002⟩,
  ⟨3383525,3681968⟩,
  ⟨3383486,3681933⟩,
  ⟨3383447,3681899⟩,
  ⟨3383408,3681864⟩,
  ⟨3383369,3681830⟩,
  ⟨3383330,3681795⟩,
  ⟨3383291,3681761⟩,
  ⟨3383252,3681726⟩,
  ⟨3383213,3681692⟩,
  ⟨3383175,3681658⟩,
  ⟨3383136,3681623⟩,
  ⟨3383097,3681589⟩,
  ⟨3383058,3681554⟩,
  ⟨3383019,3681520⟩,
  ⟨3382980,3681485⟩,
  ⟨3382941,3681451⟩,
  ⟨3382902,3681416⟩,
  ⟨3382863,3681382⟩,
  ⟨3382825,3681348⟩,
  ⟨3382786,3681313⟩,
  ⟨3382747,3681279⟩,
  ⟨3382708,3681244⟩,
  ⟨3382669,3681210⟩,
  ⟨3382630,3681175⟩,
  ⟨3382591,3681141⟩,
  ⟨3382553,3681106⟩,
  ⟨3382514,3681072⟩,
  ⟨3382475,3681038⟩,
  ⟨3382436,3681003⟩,
  ⟨3382397,3680969⟩
]

theorem screenA322300Block14784_14816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14784 screenA322300Boundary14816 screenA322300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14784 screenA322300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14816_14848 : List CellEndpoint := [
  ⟨3382358,3680934⟩,
  ⟨3382319,3680900⟩,
  ⟨3382281,3680866⟩,
  ⟨3382242,3680831⟩,
  ⟨3382203,3680797⟩,
  ⟨3382164,3680762⟩,
  ⟨3382125,3680728⟩,
  ⟨3382086,3680694⟩,
  ⟨3382048,3680659⟩,
  ⟨3382009,3680625⟩,
  ⟨3381970,3680590⟩,
  ⟨3381931,3680556⟩,
  ⟨3381892,3680522⟩,
  ⟨3381854,3680487⟩,
  ⟨3381815,3680453⟩,
  ⟨3381776,3680418⟩,
  ⟨3381737,3680384⟩,
  ⟨3381698,3680350⟩,
  ⟨3381659,3680315⟩,
  ⟨3381621,3680281⟩,
  ⟨3381582,3680247⟩,
  ⟨3381543,3680212⟩,
  ⟨3381504,3680178⟩,
  ⟨3381465,3680143⟩,
  ⟨3381427,3680109⟩,
  ⟨3381388,3680075⟩,
  ⟨3381349,3680040⟩,
  ⟨3381310,3680006⟩,
  ⟨3381272,3679972⟩,
  ⟨3381233,3679937⟩,
  ⟨3381194,3679903⟩,
  ⟨3381155,3679869⟩
]

theorem screenA322300Block14816_14848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14816 screenA322300Boundary14848 screenA322300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14816 screenA322300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14336_14400 : List CellEndpoint := screenA322300Rows14336_14368++screenA322300Rows14368_14400
theorem screenA322300Block14336_14400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary14400 screenA322300Rows14336_14400 :=
  screenA322300Block14336_14368.append screenA322300Block14368_14400

def screenA322300Rows14400_14464 : List CellEndpoint := screenA322300Rows14400_14432++screenA322300Rows14432_14464
theorem screenA322300Block14400_14464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14400 screenA322300Boundary14464 screenA322300Rows14400_14464 :=
  screenA322300Block14400_14432.append screenA322300Block14432_14464

def screenA322300Rows14336_14464 : List CellEndpoint := screenA322300Rows14336_14400++screenA322300Rows14400_14464
theorem screenA322300Block14336_14464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary14464 screenA322300Rows14336_14464 :=
  screenA322300Block14336_14400.append screenA322300Block14400_14464

def screenA322300Rows14464_14528 : List CellEndpoint := screenA322300Rows14464_14496++screenA322300Rows14496_14528
theorem screenA322300Block14464_14528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14464 screenA322300Boundary14528 screenA322300Rows14464_14528 :=
  screenA322300Block14464_14496.append screenA322300Block14496_14528

def screenA322300Rows14528_14592 : List CellEndpoint := screenA322300Rows14528_14560++screenA322300Rows14560_14592
theorem screenA322300Block14528_14592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14528 screenA322300Boundary14592 screenA322300Rows14528_14592 :=
  screenA322300Block14528_14560.append screenA322300Block14560_14592

def screenA322300Rows14464_14592 : List CellEndpoint := screenA322300Rows14464_14528++screenA322300Rows14528_14592
theorem screenA322300Block14464_14592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14464 screenA322300Boundary14592 screenA322300Rows14464_14592 :=
  screenA322300Block14464_14528.append screenA322300Block14528_14592

def screenA322300Rows14336_14592 : List CellEndpoint := screenA322300Rows14336_14464++screenA322300Rows14464_14592
theorem screenA322300Block14336_14592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary14592 screenA322300Rows14336_14592 :=
  screenA322300Block14336_14464.append screenA322300Block14464_14592

def screenA322300Rows14592_14656 : List CellEndpoint := screenA322300Rows14592_14624++screenA322300Rows14624_14656
theorem screenA322300Block14592_14656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14592 screenA322300Boundary14656 screenA322300Rows14592_14656 :=
  screenA322300Block14592_14624.append screenA322300Block14624_14656

def screenA322300Rows14656_14720 : List CellEndpoint := screenA322300Rows14656_14688++screenA322300Rows14688_14720
theorem screenA322300Block14656_14720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14656 screenA322300Boundary14720 screenA322300Rows14656_14720 :=
  screenA322300Block14656_14688.append screenA322300Block14688_14720

def screenA322300Rows14592_14720 : List CellEndpoint := screenA322300Rows14592_14656++screenA322300Rows14656_14720
theorem screenA322300Block14592_14720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14592 screenA322300Boundary14720 screenA322300Rows14592_14720 :=
  screenA322300Block14592_14656.append screenA322300Block14656_14720

def screenA322300Rows14720_14784 : List CellEndpoint := screenA322300Rows14720_14752++screenA322300Rows14752_14784
theorem screenA322300Block14720_14784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14720 screenA322300Boundary14784 screenA322300Rows14720_14784 :=
  screenA322300Block14720_14752.append screenA322300Block14752_14784

def screenA322300Rows14784_14848 : List CellEndpoint := screenA322300Rows14784_14816++screenA322300Rows14816_14848
theorem screenA322300Block14784_14848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14784 screenA322300Boundary14848 screenA322300Rows14784_14848 :=
  screenA322300Block14784_14816.append screenA322300Block14816_14848

def screenA322300Rows14720_14848 : List CellEndpoint := screenA322300Rows14720_14784++screenA322300Rows14784_14848
theorem screenA322300Block14720_14848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14720 screenA322300Boundary14848 screenA322300Rows14720_14848 :=
  screenA322300Block14720_14784.append screenA322300Block14784_14848

def screenA322300Rows14592_14848 : List CellEndpoint := screenA322300Rows14592_14720++screenA322300Rows14720_14848
theorem screenA322300Block14592_14848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14592 screenA322300Boundary14848 screenA322300Rows14592_14848 :=
  screenA322300Block14592_14720.append screenA322300Block14720_14848

def screenA322300Rows14336_14848 : List CellEndpoint := screenA322300Rows14336_14592++screenA322300Rows14592_14848
theorem screenA322300Block14336_14848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary14848 screenA322300Rows14336_14848 :=
  screenA322300Block14336_14592.append screenA322300Block14592_14848

end V8.RealModel.ScreenGrid
