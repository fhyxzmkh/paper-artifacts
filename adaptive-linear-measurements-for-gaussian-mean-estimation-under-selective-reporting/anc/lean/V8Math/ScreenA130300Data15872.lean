import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows15872_15904 : List CellEndpoint := [
  ⟨3062354,3391966⟩,
  ⟨3062314,3391932⟩,
  ⟨3062274,3391897⟩,
  ⟨3062233,3391862⟩,
  ⟨3062193,3391828⟩,
  ⟨3062153,3391793⟩,
  ⟨3062112,3391759⟩,
  ⟨3062072,3391724⟩,
  ⟨3062032,3391690⟩,
  ⟨3061991,3391655⟩,
  ⟨3061951,3391621⟩,
  ⟨3061910,3391586⟩,
  ⟨3061870,3391552⟩,
  ⟨3061830,3391517⟩,
  ⟨3061789,3391483⟩,
  ⟨3061749,3391448⟩,
  ⟨3061709,3391414⟩,
  ⟨3061668,3391379⟩,
  ⟨3061628,3391345⟩,
  ⟨3061588,3391310⟩,
  ⟨3061547,3391276⟩,
  ⟨3061507,3391241⟩,
  ⟨3061467,3391207⟩,
  ⟨3061426,3391172⟩,
  ⟨3061386,3391138⟩,
  ⟨3061346,3391103⟩,
  ⟨3061305,3391069⟩,
  ⟨3061265,3391035⟩,
  ⟨3061225,3391000⟩,
  ⟨3061184,3390966⟩,
  ⟨3061144,3390931⟩,
  ⟨3061104,3390897⟩
]

theorem screenA130300Block15872_15904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15872 screenA130300Boundary15904 screenA130300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15872 screenA130300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15904_15936 : List CellEndpoint := [
  ⟨3061063,3390862⟩,
  ⟨3061023,3390828⟩,
  ⟨3060983,3390793⟩,
  ⟨3060943,3390759⟩,
  ⟨3060902,3390724⟩,
  ⟨3060862,3390690⟩,
  ⟨3060822,3390655⟩,
  ⟨3060781,3390621⟩,
  ⟨3060741,3390587⟩,
  ⟨3060701,3390552⟩,
  ⟨3060660,3390518⟩,
  ⟨3060620,3390483⟩,
  ⟨3060580,3390449⟩,
  ⟨3060539,3390414⟩,
  ⟨3060499,3390380⟩,
  ⟨3060459,3390345⟩,
  ⟨3060419,3390311⟩,
  ⟨3060378,3390277⟩,
  ⟨3060338,3390242⟩,
  ⟨3060298,3390208⟩,
  ⟨3060257,3390173⟩,
  ⟨3060217,3390139⟩,
  ⟨3060177,3390104⟩,
  ⟨3060137,3390070⟩,
  ⟨3060096,3390036⟩,
  ⟨3060056,3390001⟩,
  ⟨3060016,3389967⟩,
  ⟨3059975,3389932⟩,
  ⟨3059935,3389898⟩,
  ⟨3059895,3389863⟩,
  ⟨3059855,3389829⟩,
  ⟨3059814,3389795⟩
]

theorem screenA130300Block15904_15936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15904 screenA130300Boundary15936 screenA130300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15904 screenA130300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15936_15968 : List CellEndpoint := [
  ⟨3059774,3389760⟩,
  ⟨3059734,3389726⟩,
  ⟨3059694,3389691⟩,
  ⟨3059653,3389657⟩,
  ⟨3059613,3389623⟩,
  ⟨3059573,3389588⟩,
  ⟨3059533,3389554⟩,
  ⟨3059492,3389519⟩,
  ⟨3059452,3389485⟩,
  ⟨3059412,3389451⟩,
  ⟨3059372,3389416⟩,
  ⟨3059331,3389382⟩,
  ⟨3059291,3389347⟩,
  ⟨3059251,3389313⟩,
  ⟨3059211,3389279⟩,
  ⟨3059170,3389244⟩,
  ⟨3059130,3389210⟩,
  ⟨3059090,3389176⟩,
  ⟨3059050,3389141⟩,
  ⟨3059009,3389107⟩,
  ⟨3058969,3389072⟩,
  ⟨3058929,3389038⟩,
  ⟨3058889,3389004⟩,
  ⟨3058849,3388969⟩,
  ⟨3058808,3388935⟩,
  ⟨3058768,3388901⟩,
  ⟨3058728,3388866⟩,
  ⟨3058688,3388832⟩,
  ⟨3058647,3388798⟩,
  ⟨3058607,3388763⟩,
  ⟨3058567,3388729⟩,
  ⟨3058527,3388694⟩
]

theorem screenA130300Block15936_15968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15936 screenA130300Boundary15968 screenA130300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15936 screenA130300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15968_16000 : List CellEndpoint := [
  ⟨3058487,3388660⟩,
  ⟨3058446,3388626⟩,
  ⟨3058406,3388591⟩,
  ⟨3058366,3388557⟩,
  ⟨3058326,3388523⟩,
  ⟨3058286,3388488⟩,
  ⟨3058245,3388454⟩,
  ⟨3058205,3388420⟩,
  ⟨3058165,3388385⟩,
  ⟨3058125,3388351⟩,
  ⟨3058085,3388317⟩,
  ⟨3058044,3388282⟩,
  ⟨3058004,3388248⟩,
  ⟨3057964,3388214⟩,
  ⟨3057924,3388179⟩,
  ⟨3057884,3388145⟩,
  ⟨3057844,3388111⟩,
  ⟨3057803,3388076⟩,
  ⟨3057763,3388042⟩,
  ⟨3057723,3388008⟩,
  ⟨3057683,3387974⟩,
  ⟨3057643,3387939⟩,
  ⟨3057603,3387905⟩,
  ⟨3057562,3387871⟩,
  ⟨3057522,3387836⟩,
  ⟨3057482,3387802⟩,
  ⟨3057442,3387768⟩,
  ⟨3057402,3387733⟩,
  ⟨3057362,3387699⟩,
  ⟨3057321,3387665⟩,
  ⟨3057281,3387631⟩,
  ⟨3057241,3387596⟩
]

theorem screenA130300Block15968_16000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15968 screenA130300Boundary16000 screenA130300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15968 screenA130300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16000_16032 : List CellEndpoint := [
  ⟨3057201,3387562⟩,
  ⟨3057161,3387528⟩,
  ⟨3057121,3387493⟩,
  ⟨3057081,3387459⟩,
  ⟨3057040,3387425⟩,
  ⟨3057000,3387391⟩,
  ⟨3056960,3387356⟩,
  ⟨3056920,3387322⟩,
  ⟨3056880,3387288⟩,
  ⟨3056840,3387253⟩,
  ⟨3056800,3387219⟩,
  ⟨3056760,3387185⟩,
  ⟨3056719,3387151⟩,
  ⟨3056679,3387116⟩,
  ⟨3056639,3387082⟩,
  ⟨3056599,3387048⟩,
  ⟨3056559,3387014⟩,
  ⟨3056519,3386979⟩,
  ⟨3056479,3386945⟩,
  ⟨3056439,3386911⟩,
  ⟨3056398,3386877⟩,
  ⟨3056358,3386842⟩,
  ⟨3056318,3386808⟩,
  ⟨3056278,3386774⟩,
  ⟨3056238,3386740⟩,
  ⟨3056198,3386705⟩,
  ⟨3056158,3386671⟩,
  ⟨3056118,3386637⟩,
  ⟨3056078,3386603⟩,
  ⟨3056038,3386568⟩,
  ⟨3055997,3386534⟩,
  ⟨3055957,3386500⟩
]

theorem screenA130300Block16000_16032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16000 screenA130300Boundary16032 screenA130300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16000 screenA130300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16032_16064 : List CellEndpoint := [
  ⟨3055917,3386466⟩,
  ⟨3055877,3386431⟩,
  ⟨3055837,3386397⟩,
  ⟨3055797,3386363⟩,
  ⟨3055757,3386329⟩,
  ⟨3055717,3386295⟩,
  ⟨3055677,3386260⟩,
  ⟨3055637,3386226⟩,
  ⟨3055597,3386192⟩,
  ⟨3055557,3386158⟩,
  ⟨3055516,3386123⟩,
  ⟨3055476,3386089⟩,
  ⟨3055436,3386055⟩,
  ⟨3055396,3386021⟩,
  ⟨3055356,3385987⟩,
  ⟨3055316,3385952⟩,
  ⟨3055276,3385918⟩,
  ⟨3055236,3385884⟩,
  ⟨3055196,3385850⟩,
  ⟨3055156,3385816⟩,
  ⟨3055116,3385781⟩,
  ⟨3055076,3385747⟩,
  ⟨3055036,3385713⟩,
  ⟨3054996,3385679⟩,
  ⟨3054956,3385645⟩,
  ⟨3054916,3385610⟩,
  ⟨3054876,3385576⟩,
  ⟨3054835,3385542⟩,
  ⟨3054795,3385508⟩,
  ⟨3054755,3385474⟩,
  ⟨3054715,3385440⟩,
  ⟨3054675,3385405⟩
]

theorem screenA130300Block16032_16064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16032 screenA130300Boundary16064 screenA130300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16032 screenA130300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16064_16096 : List CellEndpoint := [
  ⟨3054635,3385371⟩,
  ⟨3054595,3385337⟩,
  ⟨3054555,3385303⟩,
  ⟨3054515,3385269⟩,
  ⟨3054475,3385235⟩,
  ⟨3054435,3385200⟩,
  ⟨3054395,3385166⟩,
  ⟨3054355,3385132⟩,
  ⟨3054315,3385098⟩,
  ⟨3054275,3385064⟩,
  ⟨3054235,3385030⟩,
  ⟨3054195,3384995⟩,
  ⟨3054155,3384961⟩,
  ⟨3054115,3384927⟩,
  ⟨3054075,3384893⟩,
  ⟨3054035,3384859⟩,
  ⟨3053995,3384825⟩,
  ⟨3053955,3384791⟩,
  ⟨3053915,3384756⟩,
  ⟨3053875,3384722⟩,
  ⟨3053835,3384688⟩,
  ⟨3053795,3384654⟩,
  ⟨3053755,3384620⟩,
  ⟨3053715,3384586⟩,
  ⟨3053675,3384552⟩,
  ⟨3053635,3384517⟩,
  ⟨3053595,3384483⟩,
  ⟨3053555,3384449⟩,
  ⟨3053515,3384415⟩,
  ⟨3053475,3384381⟩,
  ⟨3053435,3384347⟩,
  ⟨3053395,3384313⟩
]

theorem screenA130300Block16064_16096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16064 screenA130300Boundary16096 screenA130300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16064 screenA130300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16096_16128 : List CellEndpoint := [
  ⟨3053355,3384279⟩,
  ⟨3053315,3384245⟩,
  ⟨3053275,3384210⟩,
  ⟨3053235,3384176⟩,
  ⟨3053195,3384142⟩,
  ⟨3053155,3384108⟩,
  ⟨3053115,3384074⟩,
  ⟨3053075,3384040⟩,
  ⟨3053035,3384006⟩,
  ⟨3052995,3383972⟩,
  ⟨3052955,3383938⟩,
  ⟨3052915,3383904⟩,
  ⟨3052875,3383869⟩,
  ⟨3052835,3383835⟩,
  ⟨3052795,3383801⟩,
  ⟨3052755,3383767⟩,
  ⟨3052715,3383733⟩,
  ⟨3052675,3383699⟩,
  ⟨3052636,3383665⟩,
  ⟨3052596,3383631⟩,
  ⟨3052556,3383597⟩,
  ⟨3052516,3383563⟩,
  ⟨3052476,3383529⟩,
  ⟨3052436,3383495⟩,
  ⟨3052396,3383460⟩,
  ⟨3052356,3383426⟩,
  ⟨3052316,3383392⟩,
  ⟨3052276,3383358⟩,
  ⟨3052236,3383324⟩,
  ⟨3052196,3383290⟩,
  ⟨3052156,3383256⟩,
  ⟨3052116,3383222⟩
]

theorem screenA130300Block16096_16128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16096 screenA130300Boundary16128 screenA130300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16096 screenA130300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16128_16160 : List CellEndpoint := [
  ⟨3052076,3383188⟩,
  ⟨3052036,3383154⟩,
  ⟨3051997,3383120⟩,
  ⟨3051957,3383086⟩,
  ⟨3051917,3383052⟩,
  ⟨3051877,3383018⟩,
  ⟨3051837,3382984⟩,
  ⟨3051797,3382950⟩,
  ⟨3051757,3382916⟩,
  ⟨3051717,3382882⟩,
  ⟨3051677,3382848⟩,
  ⟨3051637,3382813⟩,
  ⟨3051597,3382779⟩,
  ⟨3051558,3382745⟩,
  ⟨3051518,3382711⟩,
  ⟨3051478,3382677⟩,
  ⟨3051438,3382643⟩,
  ⟨3051398,3382609⟩,
  ⟨3051358,3382575⟩,
  ⟨3051318,3382541⟩,
  ⟨3051278,3382507⟩,
  ⟨3051238,3382473⟩,
  ⟨3051199,3382439⟩,
  ⟨3051159,3382405⟩,
  ⟨3051119,3382371⟩,
  ⟨3051079,3382337⟩,
  ⟨3051039,3382303⟩,
  ⟨3050999,3382269⟩,
  ⟨3050959,3382235⟩,
  ⟨3050919,3382201⟩,
  ⟨3050879,3382167⟩,
  ⟨3050840,3382133⟩
]

theorem screenA130300Block16128_16160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16128 screenA130300Boundary16160 screenA130300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16128 screenA130300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16160_16192 : List CellEndpoint := [
  ⟨3050800,3382099⟩,
  ⟨3050760,3382065⟩,
  ⟨3050720,3382031⟩,
  ⟨3050680,3381997⟩,
  ⟨3050640,3381963⟩,
  ⟨3050600,3381929⟩,
  ⟨3050561,3381895⟩,
  ⟨3050521,3381861⟩,
  ⟨3050481,3381827⟩,
  ⟨3050441,3381793⟩,
  ⟨3050401,3381759⟩,
  ⟨3050361,3381725⟩,
  ⟨3050321,3381691⟩,
  ⟨3050282,3381657⟩,
  ⟨3050242,3381623⟩,
  ⟨3050202,3381589⟩,
  ⟨3050162,3381555⟩,
  ⟨3050122,3381521⟩,
  ⟨3050082,3381487⟩,
  ⟨3050042,3381454⟩,
  ⟨3050003,3381420⟩,
  ⟨3049963,3381386⟩,
  ⟨3049923,3381352⟩,
  ⟨3049883,3381318⟩,
  ⟨3049843,3381284⟩,
  ⟨3049804,3381250⟩,
  ⟨3049764,3381216⟩,
  ⟨3049724,3381182⟩,
  ⟨3049684,3381148⟩,
  ⟨3049644,3381114⟩,
  ⟨3049604,3381080⟩,
  ⟨3049565,3381046⟩
]

theorem screenA130300Block16160_16192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16160 screenA130300Boundary16192 screenA130300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16160 screenA130300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16192_16224 : List CellEndpoint := [
  ⟨3049525,3381012⟩,
  ⟨3049485,3380978⟩,
  ⟨3049445,3380944⟩,
  ⟨3049405,3380910⟩,
  ⟨3049366,3380876⟩,
  ⟨3049326,3380842⟩,
  ⟨3049286,3380809⟩,
  ⟨3049246,3380775⟩,
  ⟨3049206,3380741⟩,
  ⟨3049167,3380707⟩,
  ⟨3049127,3380673⟩,
  ⟨3049087,3380639⟩,
  ⟨3049047,3380605⟩,
  ⟨3049007,3380571⟩,
  ⟨3048968,3380537⟩,
  ⟨3048928,3380503⟩,
  ⟨3048888,3380469⟩,
  ⟨3048848,3380435⟩,
  ⟨3048808,3380402⟩,
  ⟨3048769,3380368⟩,
  ⟨3048729,3380334⟩,
  ⟨3048689,3380300⟩,
  ⟨3048649,3380266⟩,
  ⟨3048610,3380232⟩,
  ⟨3048570,3380198⟩,
  ⟨3048530,3380164⟩,
  ⟨3048490,3380130⟩,
  ⟨3048450,3380096⟩,
  ⟨3048411,3380063⟩,
  ⟨3048371,3380029⟩,
  ⟨3048331,3379995⟩,
  ⟨3048291,3379961⟩
]

theorem screenA130300Block16192_16224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16192 screenA130300Boundary16224 screenA130300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16192 screenA130300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16224_16256 : List CellEndpoint := [
  ⟨3048252,3379927⟩,
  ⟨3048212,3379893⟩,
  ⟨3048172,3379859⟩,
  ⟨3048132,3379825⟩,
  ⟨3048093,3379791⟩,
  ⟨3048053,3379758⟩,
  ⟨3048013,3379724⟩,
  ⟨3047973,3379690⟩,
  ⟨3047934,3379656⟩,
  ⟨3047894,3379622⟩,
  ⟨3047854,3379588⟩,
  ⟨3047814,3379554⟩,
  ⟨3047775,3379521⟩,
  ⟨3047735,3379487⟩,
  ⟨3047695,3379453⟩,
  ⟨3047655,3379419⟩,
  ⟨3047616,3379385⟩,
  ⟨3047576,3379351⟩,
  ⟨3047536,3379317⟩,
  ⟨3047496,3379284⟩,
  ⟨3047457,3379250⟩,
  ⟨3047417,3379216⟩,
  ⟨3047377,3379182⟩,
  ⟨3047338,3379148⟩,
  ⟨3047298,3379114⟩,
  ⟨3047258,3379081⟩,
  ⟨3047218,3379047⟩,
  ⟨3047179,3379013⟩,
  ⟨3047139,3378979⟩,
  ⟨3047099,3378945⟩,
  ⟨3047060,3378911⟩,
  ⟨3047020,3378878⟩
]

theorem screenA130300Block16224_16256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16224 screenA130300Boundary16256 screenA130300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16224 screenA130300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16256_16288 : List CellEndpoint := [
  ⟨3046980,3378844⟩,
  ⟨3046940,3378810⟩,
  ⟨3046901,3378776⟩,
  ⟨3046861,3378742⟩,
  ⟨3046821,3378708⟩,
  ⟨3046782,3378675⟩,
  ⟨3046742,3378641⟩,
  ⟨3046702,3378607⟩,
  ⟨3046663,3378573⟩,
  ⟨3046623,3378539⟩,
  ⟨3046583,3378506⟩,
  ⟨3046543,3378472⟩,
  ⟨3046504,3378438⟩,
  ⟨3046464,3378404⟩,
  ⟨3046424,3378370⟩,
  ⟨3046385,3378337⟩,
  ⟨3046345,3378303⟩,
  ⟨3046305,3378269⟩,
  ⟨3046266,3378235⟩,
  ⟨3046226,3378201⟩,
  ⟨3046186,3378168⟩,
  ⟨3046147,3378134⟩,
  ⟨3046107,3378100⟩,
  ⟨3046067,3378066⟩,
  ⟨3046028,3378032⟩,
  ⟨3045988,3377999⟩,
  ⟨3045948,3377965⟩,
  ⟨3045909,3377931⟩,
  ⟨3045869,3377897⟩,
  ⟨3045829,3377864⟩,
  ⟨3045790,3377830⟩,
  ⟨3045750,3377796⟩
]

theorem screenA130300Block16256_16288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16256 screenA130300Boundary16288 screenA130300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16256 screenA130300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16288_16320 : List CellEndpoint := [
  ⟨3045710,3377762⟩,
  ⟨3045671,3377728⟩,
  ⟨3045631,3377695⟩,
  ⟨3045591,3377661⟩,
  ⟨3045552,3377627⟩,
  ⟨3045512,3377593⟩,
  ⟨3045472,3377560⟩,
  ⟨3045433,3377526⟩,
  ⟨3045393,3377492⟩,
  ⟨3045354,3377458⟩,
  ⟨3045314,3377425⟩,
  ⟨3045274,3377391⟩,
  ⟨3045235,3377357⟩,
  ⟨3045195,3377323⟩,
  ⟨3045155,3377290⟩,
  ⟨3045116,3377256⟩,
  ⟨3045076,3377222⟩,
  ⟨3045037,3377188⟩,
  ⟨3044997,3377155⟩,
  ⟨3044957,3377121⟩,
  ⟨3044918,3377087⟩,
  ⟨3044878,3377053⟩,
  ⟨3044838,3377020⟩,
  ⟨3044799,3376986⟩,
  ⟨3044759,3376952⟩,
  ⟨3044720,3376919⟩,
  ⟨3044680,3376885⟩,
  ⟨3044640,3376851⟩,
  ⟨3044601,3376817⟩,
  ⟨3044561,3376784⟩,
  ⟨3044522,3376750⟩,
  ⟨3044482,3376716⟩
]

theorem screenA130300Block16288_16320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16288 screenA130300Boundary16320 screenA130300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16288 screenA130300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16320_16352 : List CellEndpoint := [
  ⟨3044442,3376683⟩,
  ⟨3044403,3376649⟩,
  ⟨3044363,3376615⟩,
  ⟨3044324,3376581⟩,
  ⟨3044284,3376548⟩,
  ⟨3044244,3376514⟩,
  ⟨3044205,3376480⟩,
  ⟨3044165,3376447⟩,
  ⟨3044126,3376413⟩,
  ⟨3044086,3376379⟩,
  ⟨3044046,3376346⟩,
  ⟨3044007,3376312⟩,
  ⟨3043967,3376278⟩,
  ⟨3043928,3376244⟩,
  ⟨3043888,3376211⟩,
  ⟨3043849,3376177⟩,
  ⟨3043809,3376143⟩,
  ⟨3043769,3376110⟩,
  ⟨3043730,3376076⟩,
  ⟨3043690,3376042⟩,
  ⟨3043651,3376009⟩,
  ⟨3043611,3375975⟩,
  ⟨3043572,3375941⟩,
  ⟨3043532,3375908⟩,
  ⟨3043493,3375874⟩,
  ⟨3043453,3375840⟩,
  ⟨3043413,3375807⟩,
  ⟨3043374,3375773⟩,
  ⟨3043334,3375739⟩,
  ⟨3043295,3375706⟩,
  ⟨3043255,3375672⟩,
  ⟨3043216,3375638⟩
]

theorem screenA130300Block16320_16352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16320 screenA130300Boundary16352 screenA130300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16320 screenA130300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows16352_16384 : List CellEndpoint := [
  ⟨3043176,3375605⟩,
  ⟨3043137,3375571⟩,
  ⟨3043097,3375537⟩,
  ⟨3043058,3375504⟩,
  ⟨3043018,3375470⟩,
  ⟨3042978,3375436⟩,
  ⟨3042939,3375403⟩,
  ⟨3042899,3375369⟩,
  ⟨3042860,3375336⟩,
  ⟨3042820,3375302⟩,
  ⟨3042781,3375268⟩,
  ⟨3042741,3375235⟩,
  ⟨3042702,3375201⟩,
  ⟨3042662,3375167⟩,
  ⟨3042623,3375134⟩,
  ⟨3042583,3375100⟩,
  ⟨3042544,3375066⟩,
  ⟨3042504,3375033⟩,
  ⟨3042465,3374999⟩,
  ⟨3042425,3374966⟩,
  ⟨3042386,3374932⟩,
  ⟨3042346,3374898⟩,
  ⟨3042307,3374865⟩,
  ⟨3042267,3374831⟩,
  ⟨3042228,3374797⟩,
  ⟨3042188,3374764⟩,
  ⟨3042149,3374730⟩,
  ⟨3042109,3374697⟩,
  ⟨3042070,3374663⟩,
  ⟨3042030,3374629⟩,
  ⟨3041991,3374596⟩,
  ⟨3041951,3374562⟩
]

theorem screenA130300Block16352_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16352 screenA130300Boundary16384 screenA130300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 16352 screenA130300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15872_15936 : List CellEndpoint := screenA130300Rows15872_15904++screenA130300Rows15904_15936
theorem screenA130300Block15872_15936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15872 screenA130300Boundary15936 screenA130300Rows15872_15936 :=
  screenA130300Block15872_15904.append screenA130300Block15904_15936

def screenA130300Rows15936_16000 : List CellEndpoint := screenA130300Rows15936_15968++screenA130300Rows15968_16000
theorem screenA130300Block15936_16000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15936 screenA130300Boundary16000 screenA130300Rows15936_16000 :=
  screenA130300Block15936_15968.append screenA130300Block15968_16000

def screenA130300Rows15872_16000 : List CellEndpoint := screenA130300Rows15872_15936++screenA130300Rows15936_16000
theorem screenA130300Block15872_16000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15872 screenA130300Boundary16000 screenA130300Rows15872_16000 :=
  screenA130300Block15872_15936.append screenA130300Block15936_16000

def screenA130300Rows16000_16064 : List CellEndpoint := screenA130300Rows16000_16032++screenA130300Rows16032_16064
theorem screenA130300Block16000_16064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16000 screenA130300Boundary16064 screenA130300Rows16000_16064 :=
  screenA130300Block16000_16032.append screenA130300Block16032_16064

def screenA130300Rows16064_16128 : List CellEndpoint := screenA130300Rows16064_16096++screenA130300Rows16096_16128
theorem screenA130300Block16064_16128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16064 screenA130300Boundary16128 screenA130300Rows16064_16128 :=
  screenA130300Block16064_16096.append screenA130300Block16096_16128

def screenA130300Rows16000_16128 : List CellEndpoint := screenA130300Rows16000_16064++screenA130300Rows16064_16128
theorem screenA130300Block16000_16128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16000 screenA130300Boundary16128 screenA130300Rows16000_16128 :=
  screenA130300Block16000_16064.append screenA130300Block16064_16128

def screenA130300Rows15872_16128 : List CellEndpoint := screenA130300Rows15872_16000++screenA130300Rows16000_16128
theorem screenA130300Block15872_16128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15872 screenA130300Boundary16128 screenA130300Rows15872_16128 :=
  screenA130300Block15872_16000.append screenA130300Block16000_16128

def screenA130300Rows16128_16192 : List CellEndpoint := screenA130300Rows16128_16160++screenA130300Rows16160_16192
theorem screenA130300Block16128_16192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16128 screenA130300Boundary16192 screenA130300Rows16128_16192 :=
  screenA130300Block16128_16160.append screenA130300Block16160_16192

def screenA130300Rows16192_16256 : List CellEndpoint := screenA130300Rows16192_16224++screenA130300Rows16224_16256
theorem screenA130300Block16192_16256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16192 screenA130300Boundary16256 screenA130300Rows16192_16256 :=
  screenA130300Block16192_16224.append screenA130300Block16224_16256

def screenA130300Rows16128_16256 : List CellEndpoint := screenA130300Rows16128_16192++screenA130300Rows16192_16256
theorem screenA130300Block16128_16256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16128 screenA130300Boundary16256 screenA130300Rows16128_16256 :=
  screenA130300Block16128_16192.append screenA130300Block16192_16256

def screenA130300Rows16256_16320 : List CellEndpoint := screenA130300Rows16256_16288++screenA130300Rows16288_16320
theorem screenA130300Block16256_16320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16256 screenA130300Boundary16320 screenA130300Rows16256_16320 :=
  screenA130300Block16256_16288.append screenA130300Block16288_16320

def screenA130300Rows16320_16384 : List CellEndpoint := screenA130300Rows16320_16352++screenA130300Rows16352_16384
theorem screenA130300Block16320_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16320 screenA130300Boundary16384 screenA130300Rows16320_16384 :=
  screenA130300Block16320_16352.append screenA130300Block16352_16384

def screenA130300Rows16256_16384 : List CellEndpoint := screenA130300Rows16256_16320++screenA130300Rows16320_16384
theorem screenA130300Block16256_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16256 screenA130300Boundary16384 screenA130300Rows16256_16384 :=
  screenA130300Block16256_16320.append screenA130300Block16320_16384

def screenA130300Rows16128_16384 : List CellEndpoint := screenA130300Rows16128_16256++screenA130300Rows16256_16384
theorem screenA130300Block16128_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary16128 screenA130300Boundary16384 screenA130300Rows16128_16384 :=
  screenA130300Block16128_16256.append screenA130300Block16256_16384

def screenA130300Rows15872_16384 : List CellEndpoint := screenA130300Rows15872_16128++screenA130300Rows16128_16384
theorem screenA130300Block15872_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15872 screenA130300Boundary16384 screenA130300Rows15872_16384 :=
  screenA130300Block15872_16128.append screenA130300Block16128_16384

end V8.RealModel.ScreenGrid
