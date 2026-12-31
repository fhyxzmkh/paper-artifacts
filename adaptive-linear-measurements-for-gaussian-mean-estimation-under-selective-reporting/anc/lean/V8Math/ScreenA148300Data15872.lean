import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows15872_15904 : List CellEndpoint := [
  ⟨3104075,3430795⟩,
  ⟨3104035,3430761⟩,
  ⟨3103996,3430726⟩,
  ⟨3103956,3430692⟩,
  ⟨3103916,3430658⟩,
  ⟨3103876,3430624⟩,
  ⟨3103836,3430590⟩,
  ⟨3103796,3430556⟩,
  ⟨3103756,3430521⟩,
  ⟨3103716,3430487⟩,
  ⟨3103676,3430453⟩,
  ⟨3103636,3430419⟩,
  ⟨3103596,3430385⟩,
  ⟨3103556,3430351⟩,
  ⟨3103516,3430316⟩,
  ⟨3103476,3430282⟩,
  ⟨3103436,3430248⟩,
  ⟨3103397,3430214⟩,
  ⟨3103357,3430180⟩,
  ⟨3103317,3430146⟩,
  ⟨3103277,3430111⟩,
  ⟨3103237,3430077⟩,
  ⟨3103197,3430043⟩,
  ⟨3103157,3430009⟩,
  ⟨3103117,3429975⟩,
  ⟨3103077,3429941⟩,
  ⟨3103037,3429907⟩,
  ⟨3102997,3429872⟩,
  ⟨3102958,3429838⟩,
  ⟨3102918,3429804⟩,
  ⟨3102878,3429770⟩,
  ⟨3102838,3429736⟩
]

theorem screenA148300Block15872_15904 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15872 screenA148300Boundary15904 screenA148300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15872 screenA148300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15904_15936 : List CellEndpoint := [
  ⟨3102798,3429702⟩,
  ⟨3102758,3429668⟩,
  ⟨3102718,3429634⟩,
  ⟨3102678,3429599⟩,
  ⟨3102638,3429565⟩,
  ⟨3102599,3429531⟩,
  ⟨3102559,3429497⟩,
  ⟨3102519,3429463⟩,
  ⟨3102479,3429429⟩,
  ⟨3102439,3429395⟩,
  ⟨3102399,3429361⟩,
  ⟨3102359,3429327⟩,
  ⟨3102319,3429292⟩,
  ⟨3102280,3429258⟩,
  ⟨3102240,3429224⟩,
  ⟨3102200,3429190⟩,
  ⟨3102160,3429156⟩,
  ⟨3102120,3429122⟩,
  ⟨3102080,3429088⟩,
  ⟨3102040,3429054⟩,
  ⟨3102000,3429020⟩,
  ⟨3101961,3428986⟩,
  ⟨3101921,3428952⟩,
  ⟨3101881,3428917⟩,
  ⟨3101841,3428883⟩,
  ⟨3101801,3428849⟩,
  ⟨3101761,3428815⟩,
  ⟨3101722,3428781⟩,
  ⟨3101682,3428747⟩,
  ⟨3101642,3428713⟩,
  ⟨3101602,3428679⟩,
  ⟨3101562,3428645⟩
]

theorem screenA148300Block15904_15936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15904 screenA148300Boundary15936 screenA148300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15904 screenA148300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15936_15968 : List CellEndpoint := [
  ⟨3101522,3428611⟩,
  ⟨3101483,3428577⟩,
  ⟨3101443,3428543⟩,
  ⟨3101403,3428509⟩,
  ⟨3101363,3428475⟩,
  ⟨3101323,3428441⟩,
  ⟨3101283,3428406⟩,
  ⟨3101244,3428372⟩,
  ⟨3101204,3428338⟩,
  ⟨3101164,3428304⟩,
  ⟨3101124,3428270⟩,
  ⟨3101084,3428236⟩,
  ⟨3101045,3428202⟩,
  ⟨3101005,3428168⟩,
  ⟨3100965,3428134⟩,
  ⟨3100925,3428100⟩,
  ⟨3100885,3428066⟩,
  ⟨3100845,3428032⟩,
  ⟨3100806,3427998⟩,
  ⟨3100766,3427964⟩,
  ⟨3100726,3427930⟩,
  ⟨3100686,3427896⟩,
  ⟨3100646,3427862⟩,
  ⟨3100607,3427828⟩,
  ⟨3100567,3427794⟩,
  ⟨3100527,3427760⟩,
  ⟨3100487,3427726⟩,
  ⟨3100447,3427692⟩,
  ⟨3100408,3427658⟩,
  ⟨3100368,3427624⟩,
  ⟨3100328,3427590⟩,
  ⟨3100288,3427556⟩
]

theorem screenA148300Block15936_15968 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15936 screenA148300Boundary15968 screenA148300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15936 screenA148300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15968_16000 : List CellEndpoint := [
  ⟨3100249,3427522⟩,
  ⟨3100209,3427488⟩,
  ⟨3100169,3427454⟩,
  ⟨3100129,3427420⟩,
  ⟨3100089,3427386⟩,
  ⟨3100050,3427352⟩,
  ⟨3100010,3427318⟩,
  ⟨3099970,3427284⟩,
  ⟨3099930,3427250⟩,
  ⟨3099891,3427216⟩,
  ⟨3099851,3427182⟩,
  ⟨3099811,3427148⟩,
  ⟨3099771,3427114⟩,
  ⟨3099732,3427080⟩,
  ⟨3099692,3427046⟩,
  ⟨3099652,3427012⟩,
  ⟨3099612,3426978⟩,
  ⟨3099573,3426944⟩,
  ⟨3099533,3426910⟩,
  ⟨3099493,3426876⟩,
  ⟨3099453,3426842⟩,
  ⟨3099414,3426808⟩,
  ⟨3099374,3426774⟩,
  ⟨3099334,3426740⟩,
  ⟨3099294,3426706⟩,
  ⟨3099255,3426672⟩,
  ⟨3099215,3426638⟩,
  ⟨3099175,3426604⟩,
  ⟨3099136,3426570⟩,
  ⟨3099096,3426536⟩,
  ⟨3099056,3426502⟩,
  ⟨3099016,3426468⟩
]

theorem screenA148300Block15968_16000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15968 screenA148300Boundary16000 screenA148300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15968 screenA148300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16000_16032 : List CellEndpoint := [
  ⟨3098977,3426434⟩,
  ⟨3098937,3426400⟩,
  ⟨3098897,3426366⟩,
  ⟨3098857,3426333⟩,
  ⟨3098818,3426299⟩,
  ⟨3098778,3426265⟩,
  ⟨3098738,3426231⟩,
  ⟨3098699,3426197⟩,
  ⟨3098659,3426163⟩,
  ⟨3098619,3426129⟩,
  ⟨3098580,3426095⟩,
  ⟨3098540,3426061⟩,
  ⟨3098500,3426027⟩,
  ⟨3098460,3425993⟩,
  ⟨3098421,3425959⟩,
  ⟨3098381,3425925⟩,
  ⟨3098341,3425891⟩,
  ⟨3098302,3425858⟩,
  ⟨3098262,3425824⟩,
  ⟨3098222,3425790⟩,
  ⟨3098183,3425756⟩,
  ⟨3098143,3425722⟩,
  ⟨3098103,3425688⟩,
  ⟨3098064,3425654⟩,
  ⟨3098024,3425620⟩,
  ⟨3097984,3425586⟩,
  ⟨3097944,3425552⟩,
  ⟨3097905,3425518⟩,
  ⟨3097865,3425485⟩,
  ⟨3097825,3425451⟩,
  ⟨3097786,3425417⟩,
  ⟨3097746,3425383⟩
]

theorem screenA148300Block16000_16032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16000 screenA148300Boundary16032 screenA148300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16000 screenA148300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16032_16064 : List CellEndpoint := [
  ⟨3097706,3425349⟩,
  ⟨3097667,3425315⟩,
  ⟨3097627,3425281⟩,
  ⟨3097587,3425247⟩,
  ⟨3097548,3425213⟩,
  ⟨3097508,3425180⟩,
  ⟨3097468,3425146⟩,
  ⟨3097429,3425112⟩,
  ⟨3097389,3425078⟩,
  ⟨3097350,3425044⟩,
  ⟨3097310,3425010⟩,
  ⟨3097270,3424976⟩,
  ⟨3097231,3424942⟩,
  ⟨3097191,3424909⟩,
  ⟨3097151,3424875⟩,
  ⟨3097112,3424841⟩,
  ⟨3097072,3424807⟩,
  ⟨3097032,3424773⟩,
  ⟨3096993,3424739⟩,
  ⟨3096953,3424705⟩,
  ⟨3096913,3424672⟩,
  ⟨3096874,3424638⟩,
  ⟨3096834,3424604⟩,
  ⟨3096795,3424570⟩,
  ⟨3096755,3424536⟩,
  ⟨3096715,3424502⟩,
  ⟨3096676,3424468⟩,
  ⟨3096636,3424435⟩,
  ⟨3096596,3424401⟩,
  ⟨3096557,3424367⟩,
  ⟨3096517,3424333⟩,
  ⟨3096478,3424299⟩
]

theorem screenA148300Block16032_16064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16032 screenA148300Boundary16064 screenA148300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16032 screenA148300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16064_16096 : List CellEndpoint := [
  ⟨3096438,3424265⟩,
  ⟨3096398,3424232⟩,
  ⟨3096359,3424198⟩,
  ⟨3096319,3424164⟩,
  ⟨3096280,3424130⟩,
  ⟨3096240,3424096⟩,
  ⟨3096200,3424062⟩,
  ⟨3096161,3424029⟩,
  ⟨3096121,3423995⟩,
  ⟨3096082,3423961⟩,
  ⟨3096042,3423927⟩,
  ⟨3096002,3423893⟩,
  ⟨3095963,3423860⟩,
  ⟨3095923,3423826⟩,
  ⟨3095884,3423792⟩,
  ⟨3095844,3423758⟩,
  ⟨3095804,3423724⟩,
  ⟨3095765,3423691⟩,
  ⟨3095725,3423657⟩,
  ⟨3095686,3423623⟩,
  ⟨3095646,3423589⟩,
  ⟨3095607,3423555⟩,
  ⟨3095567,3423522⟩,
  ⟨3095527,3423488⟩,
  ⟨3095488,3423454⟩,
  ⟨3095448,3423420⟩,
  ⟨3095409,3423386⟩,
  ⟨3095369,3423353⟩,
  ⟨3095330,3423319⟩,
  ⟨3095290,3423285⟩,
  ⟨3095250,3423251⟩,
  ⟨3095211,3423218⟩
]

theorem screenA148300Block16064_16096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16064 screenA148300Boundary16096 screenA148300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16064 screenA148300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16096_16128 : List CellEndpoint := [
  ⟨3095171,3423184⟩,
  ⟨3095132,3423150⟩,
  ⟨3095092,3423116⟩,
  ⟨3095053,3423082⟩,
  ⟨3095013,3423049⟩,
  ⟨3094974,3423015⟩,
  ⟨3094934,3422981⟩,
  ⟨3094894,3422947⟩,
  ⟨3094855,3422914⟩,
  ⟨3094815,3422880⟩,
  ⟨3094776,3422846⟩,
  ⟨3094736,3422812⟩,
  ⟨3094697,3422779⟩,
  ⟨3094657,3422745⟩,
  ⟨3094618,3422711⟩,
  ⟨3094578,3422677⟩,
  ⟨3094539,3422644⟩,
  ⟨3094499,3422610⟩,
  ⟨3094460,3422576⟩,
  ⟨3094420,3422542⟩,
  ⟨3094381,3422509⟩,
  ⟨3094341,3422475⟩,
  ⟨3094302,3422441⟩,
  ⟨3094262,3422407⟩,
  ⟨3094222,3422374⟩,
  ⟨3094183,3422340⟩,
  ⟨3094143,3422306⟩,
  ⟨3094104,3422272⟩,
  ⟨3094064,3422239⟩,
  ⟨3094025,3422205⟩,
  ⟨3093985,3422171⟩,
  ⟨3093946,3422138⟩
]

theorem screenA148300Block16096_16128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16096 screenA148300Boundary16128 screenA148300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16096 screenA148300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16128_16160 : List CellEndpoint := [
  ⟨3093906,3422104⟩,
  ⟨3093867,3422070⟩,
  ⟨3093827,3422036⟩,
  ⟨3093788,3422003⟩,
  ⟨3093748,3421969⟩,
  ⟨3093709,3421935⟩,
  ⟨3093669,3421902⟩,
  ⟨3093630,3421868⟩,
  ⟨3093591,3421834⟩,
  ⟨3093551,3421801⟩,
  ⟨3093512,3421767⟩,
  ⟨3093472,3421733⟩,
  ⟨3093433,3421699⟩,
  ⟨3093393,3421666⟩,
  ⟨3093354,3421632⟩,
  ⟨3093314,3421598⟩,
  ⟨3093275,3421565⟩,
  ⟨3093235,3421531⟩,
  ⟨3093196,3421497⟩,
  ⟨3093156,3421464⟩,
  ⟨3093117,3421430⟩,
  ⟨3093077,3421396⟩,
  ⟨3093038,3421363⟩,
  ⟨3092998,3421329⟩,
  ⟨3092959,3421295⟩,
  ⟨3092920,3421262⟩,
  ⟨3092880,3421228⟩,
  ⟨3092841,3421194⟩,
  ⟨3092801,3421161⟩,
  ⟨3092762,3421127⟩,
  ⟨3092722,3421093⟩,
  ⟨3092683,3421060⟩
]

theorem screenA148300Block16128_16160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16128 screenA148300Boundary16160 screenA148300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16128 screenA148300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16160_16192 : List CellEndpoint := [
  ⟨3092643,3421026⟩,
  ⟨3092604,3420992⟩,
  ⟨3092565,3420959⟩,
  ⟨3092525,3420925⟩,
  ⟨3092486,3420891⟩,
  ⟨3092446,3420858⟩,
  ⟨3092407,3420824⟩,
  ⟨3092367,3420790⟩,
  ⟨3092328,3420757⟩,
  ⟨3092289,3420723⟩,
  ⟨3092249,3420689⟩,
  ⟨3092210,3420656⟩,
  ⟨3092170,3420622⟩,
  ⟨3092131,3420588⟩,
  ⟨3092091,3420555⟩,
  ⟨3092052,3420521⟩,
  ⟨3092013,3420488⟩,
  ⟨3091973,3420454⟩,
  ⟨3091934,3420420⟩,
  ⟨3091894,3420387⟩,
  ⟨3091855,3420353⟩,
  ⟨3091816,3420319⟩,
  ⟨3091776,3420286⟩,
  ⟨3091737,3420252⟩,
  ⟨3091697,3420219⟩,
  ⟨3091658,3420185⟩,
  ⟨3091618,3420151⟩,
  ⟨3091579,3420118⟩,
  ⟨3091540,3420084⟩,
  ⟨3091500,3420051⟩,
  ⟨3091461,3420017⟩,
  ⟨3091421,3419983⟩
]

theorem screenA148300Block16160_16192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16160 screenA148300Boundary16192 screenA148300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16160 screenA148300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16192_16224 : List CellEndpoint := [
  ⟨3091382,3419950⟩,
  ⟨3091343,3419916⟩,
  ⟨3091303,3419883⟩,
  ⟨3091264,3419849⟩,
  ⟨3091225,3419815⟩,
  ⟨3091185,3419782⟩,
  ⟨3091146,3419748⟩,
  ⟨3091106,3419715⟩,
  ⟨3091067,3419681⟩,
  ⟨3091028,3419647⟩,
  ⟨3090988,3419614⟩,
  ⟨3090949,3419580⟩,
  ⟨3090909,3419547⟩,
  ⟨3090870,3419513⟩,
  ⟨3090831,3419479⟩,
  ⟨3090791,3419446⟩,
  ⟨3090752,3419412⟩,
  ⟨3090713,3419379⟩,
  ⟨3090673,3419345⟩,
  ⟨3090634,3419312⟩,
  ⟨3090595,3419278⟩,
  ⟨3090555,3419244⟩,
  ⟨3090516,3419211⟩,
  ⟨3090476,3419177⟩,
  ⟨3090437,3419144⟩,
  ⟨3090398,3419110⟩,
  ⟨3090358,3419077⟩,
  ⟨3090319,3419043⟩,
  ⟨3090280,3419010⟩,
  ⟨3090240,3418976⟩,
  ⟨3090201,3418942⟩,
  ⟨3090162,3418909⟩
]

theorem screenA148300Block16192_16224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16192 screenA148300Boundary16224 screenA148300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16192 screenA148300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16224_16256 : List CellEndpoint := [
  ⟨3090122,3418875⟩,
  ⟨3090083,3418842⟩,
  ⟨3090044,3418808⟩,
  ⟨3090004,3418775⟩,
  ⟨3089965,3418741⟩,
  ⟨3089926,3418708⟩,
  ⟨3089886,3418674⟩,
  ⟨3089847,3418641⟩,
  ⟨3089808,3418607⟩,
  ⟨3089768,3418574⟩,
  ⟨3089729,3418540⟩,
  ⟨3089690,3418507⟩,
  ⟨3089650,3418473⟩,
  ⟨3089611,3418439⟩,
  ⟨3089572,3418406⟩,
  ⟨3089533,3418372⟩,
  ⟨3089493,3418339⟩,
  ⟨3089454,3418305⟩,
  ⟨3089415,3418272⟩,
  ⟨3089375,3418238⟩,
  ⟨3089336,3418205⟩,
  ⟨3089297,3418171⟩,
  ⟨3089257,3418138⟩,
  ⟨3089218,3418104⟩,
  ⟨3089179,3418071⟩,
  ⟨3089140,3418037⟩,
  ⟨3089100,3418004⟩,
  ⟨3089061,3417970⟩,
  ⟨3089022,3417937⟩,
  ⟨3088982,3417903⟩,
  ⟨3088943,3417870⟩,
  ⟨3088904,3417836⟩
]

theorem screenA148300Block16224_16256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16224 screenA148300Boundary16256 screenA148300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16224 screenA148300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16256_16288 : List CellEndpoint := [
  ⟨3088865,3417803⟩,
  ⟨3088825,3417769⟩,
  ⟨3088786,3417736⟩,
  ⟨3088747,3417702⟩,
  ⟨3088707,3417669⟩,
  ⟨3088668,3417635⟩,
  ⟨3088629,3417602⟩,
  ⟨3088590,3417569⟩,
  ⟨3088550,3417535⟩,
  ⟨3088511,3417502⟩,
  ⟨3088472,3417468⟩,
  ⟨3088433,3417435⟩,
  ⟨3088393,3417401⟩,
  ⟨3088354,3417368⟩,
  ⟨3088315,3417334⟩,
  ⟨3088275,3417301⟩,
  ⟨3088236,3417267⟩,
  ⟨3088197,3417234⟩,
  ⟨3088158,3417200⟩,
  ⟨3088118,3417167⟩,
  ⟨3088079,3417133⟩,
  ⟨3088040,3417100⟩,
  ⟨3088001,3417067⟩,
  ⟨3087962,3417033⟩,
  ⟨3087922,3417000⟩,
  ⟨3087883,3416966⟩,
  ⟨3087844,3416933⟩,
  ⟨3087805,3416899⟩,
  ⟨3087765,3416866⟩,
  ⟨3087726,3416833⟩,
  ⟨3087687,3416799⟩,
  ⟨3087648,3416766⟩
]

theorem screenA148300Block16256_16288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16256 screenA148300Boundary16288 screenA148300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16256 screenA148300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16288_16320 : List CellEndpoint := [
  ⟨3087608,3416732⟩,
  ⟨3087569,3416699⟩,
  ⟨3087530,3416665⟩,
  ⟨3087491,3416632⟩,
  ⟨3087452,3416598⟩,
  ⟨3087412,3416565⟩,
  ⟨3087373,3416532⟩,
  ⟨3087334,3416498⟩,
  ⟨3087295,3416465⟩,
  ⟨3087255,3416431⟩,
  ⟨3087216,3416398⟩,
  ⟨3087177,3416365⟩,
  ⟨3087138,3416331⟩,
  ⟨3087099,3416298⟩,
  ⟨3087059,3416264⟩,
  ⟨3087020,3416231⟩,
  ⟨3086981,3416198⟩,
  ⟨3086942,3416164⟩,
  ⟨3086903,3416131⟩,
  ⟨3086863,3416097⟩,
  ⟨3086824,3416064⟩,
  ⟨3086785,3416031⟩,
  ⟨3086746,3415997⟩,
  ⟨3086707,3415964⟩,
  ⟨3086668,3415930⟩,
  ⟨3086628,3415897⟩,
  ⟨3086589,3415864⟩,
  ⟨3086550,3415830⟩,
  ⟨3086511,3415797⟩,
  ⟨3086472,3415763⟩,
  ⟨3086432,3415730⟩,
  ⟨3086393,3415697⟩
]

theorem screenA148300Block16288_16320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16288 screenA148300Boundary16320 screenA148300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16288 screenA148300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16320_16352 : List CellEndpoint := [
  ⟨3086354,3415663⟩,
  ⟨3086315,3415630⟩,
  ⟨3086276,3415597⟩,
  ⟨3086237,3415563⟩,
  ⟨3086197,3415530⟩,
  ⟨3086158,3415496⟩,
  ⟨3086119,3415463⟩,
  ⟨3086080,3415430⟩,
  ⟨3086041,3415396⟩,
  ⟨3086002,3415363⟩,
  ⟨3085963,3415330⟩,
  ⟨3085923,3415296⟩,
  ⟨3085884,3415263⟩,
  ⟨3085845,3415230⟩,
  ⟨3085806,3415196⟩,
  ⟨3085767,3415163⟩,
  ⟨3085728,3415130⟩,
  ⟨3085688,3415096⟩,
  ⟨3085649,3415063⟩,
  ⟨3085610,3415030⟩,
  ⟨3085571,3414996⟩,
  ⟨3085532,3414963⟩,
  ⟨3085493,3414930⟩,
  ⟨3085454,3414896⟩,
  ⟨3085414,3414863⟩,
  ⟨3085375,3414830⟩,
  ⟨3085336,3414796⟩,
  ⟨3085297,3414763⟩,
  ⟨3085258,3414730⟩,
  ⟨3085219,3414696⟩,
  ⟨3085180,3414663⟩,
  ⟨3085141,3414630⟩
]

theorem screenA148300Block16320_16352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16320 screenA148300Boundary16352 screenA148300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16320 screenA148300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows16352_16384 : List CellEndpoint := [
  ⟨3085101,3414596⟩,
  ⟨3085062,3414563⟩,
  ⟨3085023,3414530⟩,
  ⟨3084984,3414496⟩,
  ⟨3084945,3414463⟩,
  ⟨3084906,3414430⟩,
  ⟨3084867,3414396⟩,
  ⟨3084828,3414363⟩,
  ⟨3084789,3414330⟩,
  ⟨3084749,3414296⟩,
  ⟨3084710,3414263⟩,
  ⟨3084671,3414230⟩,
  ⟨3084632,3414197⟩,
  ⟨3084593,3414163⟩,
  ⟨3084554,3414130⟩,
  ⟨3084515,3414097⟩,
  ⟨3084476,3414063⟩,
  ⟨3084437,3414030⟩,
  ⟨3084398,3413997⟩,
  ⟨3084358,3413964⟩,
  ⟨3084319,3413930⟩,
  ⟨3084280,3413897⟩,
  ⟨3084241,3413864⟩,
  ⟨3084202,3413830⟩,
  ⟨3084163,3413797⟩,
  ⟨3084124,3413764⟩,
  ⟨3084085,3413731⟩,
  ⟨3084046,3413697⟩,
  ⟨3084007,3413664⟩,
  ⟨3083968,3413631⟩,
  ⟨3083929,3413597⟩,
  ⟨3083889,3413564⟩
]

theorem screenA148300Block16352_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16352 screenA148300Boundary16384 screenA148300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 16352 screenA148300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15872_15936 : List CellEndpoint := screenA148300Rows15872_15904++screenA148300Rows15904_15936
theorem screenA148300Block15872_15936 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15872 screenA148300Boundary15936 screenA148300Rows15872_15936 :=
  screenA148300Block15872_15904.append screenA148300Block15904_15936

def screenA148300Rows15936_16000 : List CellEndpoint := screenA148300Rows15936_15968++screenA148300Rows15968_16000
theorem screenA148300Block15936_16000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15936 screenA148300Boundary16000 screenA148300Rows15936_16000 :=
  screenA148300Block15936_15968.append screenA148300Block15968_16000

def screenA148300Rows15872_16000 : List CellEndpoint := screenA148300Rows15872_15936++screenA148300Rows15936_16000
theorem screenA148300Block15872_16000 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15872 screenA148300Boundary16000 screenA148300Rows15872_16000 :=
  screenA148300Block15872_15936.append screenA148300Block15936_16000

def screenA148300Rows16000_16064 : List CellEndpoint := screenA148300Rows16000_16032++screenA148300Rows16032_16064
theorem screenA148300Block16000_16064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16000 screenA148300Boundary16064 screenA148300Rows16000_16064 :=
  screenA148300Block16000_16032.append screenA148300Block16032_16064

def screenA148300Rows16064_16128 : List CellEndpoint := screenA148300Rows16064_16096++screenA148300Rows16096_16128
theorem screenA148300Block16064_16128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16064 screenA148300Boundary16128 screenA148300Rows16064_16128 :=
  screenA148300Block16064_16096.append screenA148300Block16096_16128

def screenA148300Rows16000_16128 : List CellEndpoint := screenA148300Rows16000_16064++screenA148300Rows16064_16128
theorem screenA148300Block16000_16128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16000 screenA148300Boundary16128 screenA148300Rows16000_16128 :=
  screenA148300Block16000_16064.append screenA148300Block16064_16128

def screenA148300Rows15872_16128 : List CellEndpoint := screenA148300Rows15872_16000++screenA148300Rows16000_16128
theorem screenA148300Block15872_16128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15872 screenA148300Boundary16128 screenA148300Rows15872_16128 :=
  screenA148300Block15872_16000.append screenA148300Block16000_16128

def screenA148300Rows16128_16192 : List CellEndpoint := screenA148300Rows16128_16160++screenA148300Rows16160_16192
theorem screenA148300Block16128_16192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16128 screenA148300Boundary16192 screenA148300Rows16128_16192 :=
  screenA148300Block16128_16160.append screenA148300Block16160_16192

def screenA148300Rows16192_16256 : List CellEndpoint := screenA148300Rows16192_16224++screenA148300Rows16224_16256
theorem screenA148300Block16192_16256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16192 screenA148300Boundary16256 screenA148300Rows16192_16256 :=
  screenA148300Block16192_16224.append screenA148300Block16224_16256

def screenA148300Rows16128_16256 : List CellEndpoint := screenA148300Rows16128_16192++screenA148300Rows16192_16256
theorem screenA148300Block16128_16256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16128 screenA148300Boundary16256 screenA148300Rows16128_16256 :=
  screenA148300Block16128_16192.append screenA148300Block16192_16256

def screenA148300Rows16256_16320 : List CellEndpoint := screenA148300Rows16256_16288++screenA148300Rows16288_16320
theorem screenA148300Block16256_16320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16256 screenA148300Boundary16320 screenA148300Rows16256_16320 :=
  screenA148300Block16256_16288.append screenA148300Block16288_16320

def screenA148300Rows16320_16384 : List CellEndpoint := screenA148300Rows16320_16352++screenA148300Rows16352_16384
theorem screenA148300Block16320_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16320 screenA148300Boundary16384 screenA148300Rows16320_16384 :=
  screenA148300Block16320_16352.append screenA148300Block16352_16384

def screenA148300Rows16256_16384 : List CellEndpoint := screenA148300Rows16256_16320++screenA148300Rows16320_16384
theorem screenA148300Block16256_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16256 screenA148300Boundary16384 screenA148300Rows16256_16384 :=
  screenA148300Block16256_16320.append screenA148300Block16320_16384

def screenA148300Rows16128_16384 : List CellEndpoint := screenA148300Rows16128_16256++screenA148300Rows16256_16384
theorem screenA148300Block16128_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary16128 screenA148300Boundary16384 screenA148300Rows16128_16384 :=
  screenA148300Block16128_16256.append screenA148300Block16256_16384

def screenA148300Rows15872_16384 : List CellEndpoint := screenA148300Rows15872_16128++screenA148300Rows16128_16384
theorem screenA148300Block15872_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15872 screenA148300Boundary16384 screenA148300Rows15872_16384 :=
  screenA148300Block15872_16128.append screenA148300Block16128_16384

end V8.RealModel.ScreenGrid
