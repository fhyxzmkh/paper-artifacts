import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows15872_15904 : List CellEndpoint := [
  ⟨3090325,3415966⟩,
  ⟨3090286,3415931⟩,
  ⟨3090246,3415897⟩,
  ⟨3090206,3415863⟩,
  ⟨3090166,3415829⟩,
  ⟨3090126,3415794⟩,
  ⟨3090086,3415760⟩,
  ⟨3090046,3415726⟩,
  ⟨3090007,3415691⟩,
  ⟨3089967,3415657⟩,
  ⟨3089927,3415623⟩,
  ⟨3089887,3415588⟩,
  ⟨3089847,3415554⟩,
  ⟨3089807,3415520⟩,
  ⟨3089768,3415486⟩,
  ⟨3089728,3415451⟩,
  ⟨3089688,3415417⟩,
  ⟨3089648,3415383⟩,
  ⟨3089608,3415348⟩,
  ⟨3089568,3415314⟩,
  ⟨3089529,3415280⟩,
  ⟨3089489,3415246⟩,
  ⟨3089449,3415211⟩,
  ⟨3089409,3415177⟩,
  ⟨3089369,3415143⟩,
  ⟨3089330,3415108⟩,
  ⟨3089290,3415074⟩,
  ⟨3089250,3415040⟩,
  ⟨3089210,3415006⟩,
  ⟨3089170,3414971⟩,
  ⟨3089131,3414937⟩,
  ⟨3089091,3414903⟩
]

theorem screenA142000Block15872_15904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15872 screenA142000Boundary15904 screenA142000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15872 screenA142000Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15904_15936 : List CellEndpoint := [
  ⟨3089051,3414869⟩,
  ⟨3089011,3414834⟩,
  ⟨3088971,3414800⟩,
  ⟨3088932,3414766⟩,
  ⟨3088892,3414732⟩,
  ⟨3088852,3414697⟩,
  ⟨3088812,3414663⟩,
  ⟨3088772,3414629⟩,
  ⟨3088733,3414595⟩,
  ⟨3088693,3414560⟩,
  ⟨3088653,3414526⟩,
  ⟨3088613,3414492⟩,
  ⟨3088574,3414458⟩,
  ⟨3088534,3414424⟩,
  ⟨3088494,3414389⟩,
  ⟨3088454,3414355⟩,
  ⟨3088414,3414321⟩,
  ⟨3088375,3414287⟩,
  ⟨3088335,3414252⟩,
  ⟨3088295,3414218⟩,
  ⟨3088255,3414184⟩,
  ⟨3088216,3414150⟩,
  ⟨3088176,3414116⟩,
  ⟨3088136,3414081⟩,
  ⟨3088096,3414047⟩,
  ⟨3088057,3414013⟩,
  ⟨3088017,3413979⟩,
  ⟨3087977,3413944⟩,
  ⟨3087937,3413910⟩,
  ⟨3087898,3413876⟩,
  ⟨3087858,3413842⟩,
  ⟨3087818,3413808⟩
]

theorem screenA142000Block15904_15936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15904 screenA142000Boundary15936 screenA142000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15904 screenA142000Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15936_15968 : List CellEndpoint := [
  ⟨3087778,3413773⟩,
  ⟨3087739,3413739⟩,
  ⟨3087699,3413705⟩,
  ⟨3087659,3413671⟩,
  ⟨3087619,3413637⟩,
  ⟨3087580,3413603⟩,
  ⟨3087540,3413568⟩,
  ⟨3087500,3413534⟩,
  ⟨3087460,3413500⟩,
  ⟨3087421,3413466⟩,
  ⟨3087381,3413432⟩,
  ⟨3087341,3413397⟩,
  ⟨3087302,3413363⟩,
  ⟨3087262,3413329⟩,
  ⟨3087222,3413295⟩,
  ⟨3087182,3413261⟩,
  ⟨3087143,3413227⟩,
  ⟨3087103,3413192⟩,
  ⟨3087063,3413158⟩,
  ⟨3087024,3413124⟩,
  ⟨3086984,3413090⟩,
  ⟨3086944,3413056⟩,
  ⟨3086904,3413022⟩,
  ⟨3086865,3412987⟩,
  ⟨3086825,3412953⟩,
  ⟨3086785,3412919⟩,
  ⟨3086746,3412885⟩,
  ⟨3086706,3412851⟩,
  ⟨3086666,3412817⟩,
  ⟨3086627,3412783⟩,
  ⟨3086587,3412748⟩,
  ⟨3086547,3412714⟩
]

theorem screenA142000Block15936_15968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15936 screenA142000Boundary15968 screenA142000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15936 screenA142000Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15968_16000 : List CellEndpoint := [
  ⟨3086508,3412680⟩,
  ⟨3086468,3412646⟩,
  ⟨3086428,3412612⟩,
  ⟨3086389,3412578⟩,
  ⟨3086349,3412544⟩,
  ⟨3086309,3412510⟩,
  ⟨3086269,3412475⟩,
  ⟨3086230,3412441⟩,
  ⟨3086190,3412407⟩,
  ⟨3086150,3412373⟩,
  ⟨3086111,3412339⟩,
  ⟨3086071,3412305⟩,
  ⟨3086031,3412271⟩,
  ⟨3085992,3412237⟩,
  ⟨3085952,3412202⟩,
  ⟨3085912,3412168⟩,
  ⟨3085873,3412134⟩,
  ⟨3085833,3412100⟩,
  ⟨3085794,3412066⟩,
  ⟨3085754,3412032⟩,
  ⟨3085714,3411998⟩,
  ⟨3085675,3411964⟩,
  ⟨3085635,3411930⟩,
  ⟨3085595,3411896⟩,
  ⟨3085556,3411861⟩,
  ⟨3085516,3411827⟩,
  ⟨3085476,3411793⟩,
  ⟨3085437,3411759⟩,
  ⟨3085397,3411725⟩,
  ⟨3085357,3411691⟩,
  ⟨3085318,3411657⟩,
  ⟨3085278,3411623⟩
]

theorem screenA142000Block15968_16000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15968 screenA142000Boundary16000 screenA142000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15968 screenA142000Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16000_16032 : List CellEndpoint := [
  ⟨3085238,3411589⟩,
  ⟨3085199,3411555⟩,
  ⟨3085159,3411521⟩,
  ⟨3085120,3411487⟩,
  ⟨3085080,3411452⟩,
  ⟨3085040,3411418⟩,
  ⟨3085001,3411384⟩,
  ⟨3084961,3411350⟩,
  ⟨3084921,3411316⟩,
  ⟨3084882,3411282⟩,
  ⟨3084842,3411248⟩,
  ⟨3084803,3411214⟩,
  ⟨3084763,3411180⟩,
  ⟨3084723,3411146⟩,
  ⟨3084684,3411112⟩,
  ⟨3084644,3411078⟩,
  ⟨3084605,3411044⟩,
  ⟨3084565,3411010⟩,
  ⟨3084525,3410976⟩,
  ⟨3084486,3410942⟩,
  ⟨3084446,3410908⟩,
  ⟨3084407,3410874⟩,
  ⟨3084367,3410839⟩,
  ⟨3084327,3410805⟩,
  ⟨3084288,3410771⟩,
  ⟨3084248,3410737⟩,
  ⟨3084209,3410703⟩,
  ⟨3084169,3410669⟩,
  ⟨3084130,3410635⟩,
  ⟨3084090,3410601⟩,
  ⟨3084050,3410567⟩,
  ⟨3084011,3410533⟩
]

theorem screenA142000Block16000_16032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16000 screenA142000Boundary16032 screenA142000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16000 screenA142000Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16032_16064 : List CellEndpoint := [
  ⟨3083971,3410499⟩,
  ⟨3083932,3410465⟩,
  ⟨3083892,3410431⟩,
  ⟨3083853,3410397⟩,
  ⟨3083813,3410363⟩,
  ⟨3083773,3410329⟩,
  ⟨3083734,3410295⟩,
  ⟨3083694,3410261⟩,
  ⟨3083655,3410227⟩,
  ⟨3083615,3410193⟩,
  ⟨3083576,3410159⟩,
  ⟨3083536,3410125⟩,
  ⟨3083496,3410091⟩,
  ⟨3083457,3410057⟩,
  ⟨3083417,3410023⟩,
  ⟨3083378,3409989⟩,
  ⟨3083338,3409955⟩,
  ⟨3083299,3409921⟩,
  ⟨3083259,3409887⟩,
  ⟨3083220,3409853⟩,
  ⟨3083180,3409819⟩,
  ⟨3083141,3409785⟩,
  ⟨3083101,3409751⟩,
  ⟨3083062,3409717⟩,
  ⟨3083022,3409683⟩,
  ⟨3082982,3409649⟩,
  ⟨3082943,3409615⟩,
  ⟨3082903,3409581⟩,
  ⟨3082864,3409547⟩,
  ⟨3082824,3409513⟩,
  ⟨3082785,3409479⟩,
  ⟨3082745,3409445⟩
]

theorem screenA142000Block16032_16064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16032 screenA142000Boundary16064 screenA142000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16032 screenA142000Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16064_16096 : List CellEndpoint := [
  ⟨3082706,3409412⟩,
  ⟨3082666,3409378⟩,
  ⟨3082627,3409344⟩,
  ⟨3082587,3409310⟩,
  ⟨3082548,3409276⟩,
  ⟨3082508,3409242⟩,
  ⟨3082469,3409208⟩,
  ⟨3082429,3409174⟩,
  ⟨3082390,3409140⟩,
  ⟨3082350,3409106⟩,
  ⟨3082311,3409072⟩,
  ⟨3082271,3409038⟩,
  ⟨3082232,3409004⟩,
  ⟨3082192,3408970⟩,
  ⟨3082153,3408936⟩,
  ⟨3082113,3408902⟩,
  ⟨3082074,3408868⟩,
  ⟨3082034,3408834⟩,
  ⟨3081995,3408801⟩,
  ⟨3081955,3408767⟩,
  ⟨3081916,3408733⟩,
  ⟨3081876,3408699⟩,
  ⟨3081837,3408665⟩,
  ⟨3081798,3408631⟩,
  ⟨3081758,3408597⟩,
  ⟨3081719,3408563⟩,
  ⟨3081679,3408529⟩,
  ⟨3081640,3408495⟩,
  ⟨3081600,3408461⟩,
  ⟨3081561,3408427⟩,
  ⟨3081521,3408394⟩,
  ⟨3081482,3408360⟩
]

theorem screenA142000Block16064_16096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16064 screenA142000Boundary16096 screenA142000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16064 screenA142000Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16096_16128 : List CellEndpoint := [
  ⟨3081442,3408326⟩,
  ⟨3081403,3408292⟩,
  ⟨3081363,3408258⟩,
  ⟨3081324,3408224⟩,
  ⟨3081285,3408190⟩,
  ⟨3081245,3408156⟩,
  ⟨3081206,3408122⟩,
  ⟨3081166,3408088⟩,
  ⟨3081127,3408055⟩,
  ⟨3081087,3408021⟩,
  ⟨3081048,3407987⟩,
  ⟨3081008,3407953⟩,
  ⟨3080969,3407919⟩,
  ⟨3080930,3407885⟩,
  ⟨3080890,3407851⟩,
  ⟨3080851,3407817⟩,
  ⟨3080811,3407784⟩,
  ⟨3080772,3407750⟩,
  ⟨3080732,3407716⟩,
  ⟨3080693,3407682⟩,
  ⟨3080653,3407648⟩,
  ⟨3080614,3407614⟩,
  ⟨3080575,3407580⟩,
  ⟨3080535,3407546⟩,
  ⟨3080496,3407513⟩,
  ⟨3080456,3407479⟩,
  ⟨3080417,3407445⟩,
  ⟨3080377,3407411⟩,
  ⟨3080338,3407377⟩,
  ⟨3080299,3407343⟩,
  ⟨3080259,3407309⟩,
  ⟨3080220,3407276⟩
]

theorem screenA142000Block16096_16128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16096 screenA142000Boundary16128 screenA142000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16096 screenA142000Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16128_16160 : List CellEndpoint := [
  ⟨3080180,3407242⟩,
  ⟨3080141,3407208⟩,
  ⟨3080102,3407174⟩,
  ⟨3080062,3407140⟩,
  ⟨3080023,3407106⟩,
  ⟨3079983,3407073⟩,
  ⟨3079944,3407039⟩,
  ⟨3079905,3407005⟩,
  ⟨3079865,3406971⟩,
  ⟨3079826,3406937⟩,
  ⟨3079786,3406903⟩,
  ⟨3079747,3406870⟩,
  ⟨3079708,3406836⟩,
  ⟨3079668,3406802⟩,
  ⟨3079629,3406768⟩,
  ⟨3079589,3406734⟩,
  ⟨3079550,3406700⟩,
  ⟨3079511,3406667⟩,
  ⟨3079471,3406633⟩,
  ⟨3079432,3406599⟩,
  ⟨3079393,3406565⟩,
  ⟨3079353,3406531⟩,
  ⟨3079314,3406498⟩,
  ⟨3079274,3406464⟩,
  ⟨3079235,3406430⟩,
  ⟨3079196,3406396⟩,
  ⟨3079156,3406362⟩,
  ⟨3079117,3406329⟩,
  ⟨3079078,3406295⟩,
  ⟨3079038,3406261⟩,
  ⟨3078999,3406227⟩,
  ⟨3078960,3406193⟩
]

theorem screenA142000Block16128_16160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16128 screenA142000Boundary16160 screenA142000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16128 screenA142000Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16160_16192 : List CellEndpoint := [
  ⟨3078920,3406160⟩,
  ⟨3078881,3406126⟩,
  ⟨3078842,3406092⟩,
  ⟨3078802,3406058⟩,
  ⟨3078763,3406025⟩,
  ⟨3078723,3405991⟩,
  ⟨3078684,3405957⟩,
  ⟨3078645,3405923⟩,
  ⟨3078605,3405889⟩,
  ⟨3078566,3405856⟩,
  ⟨3078527,3405822⟩,
  ⟨3078487,3405788⟩,
  ⟨3078448,3405754⟩,
  ⟨3078409,3405721⟩,
  ⟨3078369,3405687⟩,
  ⟨3078330,3405653⟩,
  ⟨3078291,3405619⟩,
  ⟨3078251,3405586⟩,
  ⟨3078212,3405552⟩,
  ⟨3078173,3405518⟩,
  ⟨3078134,3405484⟩,
  ⟨3078094,3405451⟩,
  ⟨3078055,3405417⟩,
  ⟨3078016,3405383⟩,
  ⟨3077976,3405349⟩,
  ⟨3077937,3405316⟩,
  ⟨3077898,3405282⟩,
  ⟨3077858,3405248⟩,
  ⟨3077819,3405214⟩,
  ⟨3077780,3405181⟩,
  ⟨3077740,3405147⟩,
  ⟨3077701,3405113⟩
]

theorem screenA142000Block16160_16192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16160 screenA142000Boundary16192 screenA142000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16160 screenA142000Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16192_16224 : List CellEndpoint := [
  ⟨3077662,3405079⟩,
  ⟨3077623,3405046⟩,
  ⟨3077583,3405012⟩,
  ⟨3077544,3404978⟩,
  ⟨3077505,3404944⟩,
  ⟨3077465,3404911⟩,
  ⟨3077426,3404877⟩,
  ⟨3077387,3404843⟩,
  ⟨3077348,3404810⟩,
  ⟨3077308,3404776⟩,
  ⟨3077269,3404742⟩,
  ⟨3077230,3404708⟩,
  ⟨3077190,3404675⟩,
  ⟨3077151,3404641⟩,
  ⟨3077112,3404607⟩,
  ⟨3077073,3404574⟩,
  ⟨3077033,3404540⟩,
  ⟨3076994,3404506⟩,
  ⟨3076955,3404473⟩,
  ⟨3076916,3404439⟩,
  ⟨3076876,3404405⟩,
  ⟨3076837,3404371⟩,
  ⟨3076798,3404338⟩,
  ⟨3076759,3404304⟩,
  ⟨3076719,3404270⟩,
  ⟨3076680,3404237⟩,
  ⟨3076641,3404203⟩,
  ⟨3076602,3404169⟩,
  ⟨3076562,3404136⟩,
  ⟨3076523,3404102⟩,
  ⟨3076484,3404068⟩,
  ⟨3076445,3404035⟩
]

theorem screenA142000Block16192_16224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16192 screenA142000Boundary16224 screenA142000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16192 screenA142000Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16224_16256 : List CellEndpoint := [
  ⟨3076405,3404001⟩,
  ⟨3076366,3403967⟩,
  ⟨3076327,3403934⟩,
  ⟨3076288,3403900⟩,
  ⟨3076248,3403866⟩,
  ⟨3076209,3403833⟩,
  ⟨3076170,3403799⟩,
  ⟨3076131,3403765⟩,
  ⟨3076091,3403732⟩,
  ⟨3076052,3403698⟩,
  ⟨3076013,3403664⟩,
  ⟨3075974,3403631⟩,
  ⟨3075935,3403597⟩,
  ⟨3075895,3403563⟩,
  ⟨3075856,3403530⟩,
  ⟨3075817,3403496⟩,
  ⟨3075778,3403462⟩,
  ⟨3075739,3403429⟩,
  ⟨3075699,3403395⟩,
  ⟨3075660,3403361⟩,
  ⟨3075621,3403328⟩,
  ⟨3075582,3403294⟩,
  ⟨3075543,3403261⟩,
  ⟨3075503,3403227⟩,
  ⟨3075464,3403193⟩,
  ⟨3075425,3403160⟩,
  ⟨3075386,3403126⟩,
  ⟨3075347,3403092⟩,
  ⟨3075307,3403059⟩,
  ⟨3075268,3403025⟩,
  ⟨3075229,3402992⟩,
  ⟨3075190,3402958⟩
]

theorem screenA142000Block16224_16256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16224 screenA142000Boundary16256 screenA142000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16224 screenA142000Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16256_16288 : List CellEndpoint := [
  ⟨3075151,3402924⟩,
  ⟨3075111,3402891⟩,
  ⟨3075072,3402857⟩,
  ⟨3075033,3402823⟩,
  ⟨3074994,3402790⟩,
  ⟨3074955,3402756⟩,
  ⟨3074915,3402723⟩,
  ⟨3074876,3402689⟩,
  ⟨3074837,3402655⟩,
  ⟨3074798,3402622⟩,
  ⟨3074759,3402588⟩,
  ⟨3074720,3402555⟩,
  ⟨3074680,3402521⟩,
  ⟨3074641,3402487⟩,
  ⟨3074602,3402454⟩,
  ⟨3074563,3402420⟩,
  ⟨3074524,3402387⟩,
  ⟨3074485,3402353⟩,
  ⟨3074445,3402320⟩,
  ⟨3074406,3402286⟩,
  ⟨3074367,3402252⟩,
  ⟨3074328,3402219⟩,
  ⟨3074289,3402185⟩,
  ⟨3074250,3402152⟩,
  ⟨3074211,3402118⟩,
  ⟨3074171,3402084⟩,
  ⟨3074132,3402051⟩,
  ⟨3074093,3402017⟩,
  ⟨3074054,3401984⟩,
  ⟨3074015,3401950⟩,
  ⟨3073976,3401917⟩,
  ⟨3073937,3401883⟩
]

theorem screenA142000Block16256_16288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16256 screenA142000Boundary16288 screenA142000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16256 screenA142000Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16288_16320 : List CellEndpoint := [
  ⟨3073897,3401850⟩,
  ⟨3073858,3401816⟩,
  ⟨3073819,3401782⟩,
  ⟨3073780,3401749⟩,
  ⟨3073741,3401715⟩,
  ⟨3073702,3401682⟩,
  ⟨3073663,3401648⟩,
  ⟨3073624,3401615⟩,
  ⟨3073584,3401581⟩,
  ⟨3073545,3401548⟩,
  ⟨3073506,3401514⟩,
  ⟨3073467,3401481⟩,
  ⟨3073428,3401447⟩,
  ⟨3073389,3401413⟩,
  ⟨3073350,3401380⟩,
  ⟨3073311,3401346⟩,
  ⟨3073271,3401313⟩,
  ⟨3073232,3401279⟩,
  ⟨3073193,3401246⟩,
  ⟨3073154,3401212⟩,
  ⟨3073115,3401179⟩,
  ⟨3073076,3401145⟩,
  ⟨3073037,3401112⟩,
  ⟨3072998,3401078⟩,
  ⟨3072959,3401045⟩,
  ⟨3072920,3401011⟩,
  ⟨3072881,3400978⟩,
  ⟨3072841,3400944⟩,
  ⟨3072802,3400911⟩,
  ⟨3072763,3400877⟩,
  ⟨3072724,3400844⟩,
  ⟨3072685,3400810⟩
]

theorem screenA142000Block16288_16320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16288 screenA142000Boundary16320 screenA142000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16288 screenA142000Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16320_16352 : List CellEndpoint := [
  ⟨3072646,3400777⟩,
  ⟨3072607,3400743⟩,
  ⟨3072568,3400710⟩,
  ⟨3072529,3400676⟩,
  ⟨3072490,3400643⟩,
  ⟨3072451,3400609⟩,
  ⟨3072412,3400576⟩,
  ⟨3072372,3400542⟩,
  ⟨3072333,3400509⟩,
  ⟨3072294,3400475⟩,
  ⟨3072255,3400442⟩,
  ⟨3072216,3400408⟩,
  ⟨3072177,3400375⟩,
  ⟨3072138,3400341⟩,
  ⟨3072099,3400308⟩,
  ⟨3072060,3400274⟩,
  ⟨3072021,3400241⟩,
  ⟨3071982,3400207⟩,
  ⟨3071943,3400174⟩,
  ⟨3071904,3400140⟩,
  ⟨3071865,3400107⟩,
  ⟨3071826,3400073⟩,
  ⟨3071787,3400040⟩,
  ⟨3071748,3400006⟩,
  ⟨3071709,3399973⟩,
  ⟨3071670,3399940⟩,
  ⟨3071631,3399906⟩,
  ⟨3071591,3399873⟩,
  ⟨3071552,3399839⟩,
  ⟨3071513,3399806⟩,
  ⟨3071474,3399772⟩,
  ⟨3071435,3399739⟩
]

theorem screenA142000Block16320_16352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16320 screenA142000Boundary16352 screenA142000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16320 screenA142000Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows16352_16384 : List CellEndpoint := [
  ⟨3071396,3399705⟩,
  ⟨3071357,3399672⟩,
  ⟨3071318,3399639⟩,
  ⟨3071279,3399605⟩,
  ⟨3071240,3399572⟩,
  ⟨3071201,3399538⟩,
  ⟨3071162,3399505⟩,
  ⟨3071123,3399471⟩,
  ⟨3071084,3399438⟩,
  ⟨3071045,3399404⟩,
  ⟨3071006,3399371⟩,
  ⟨3070967,3399338⟩,
  ⟨3070928,3399304⟩,
  ⟨3070889,3399271⟩,
  ⟨3070850,3399237⟩,
  ⟨3070811,3399204⟩,
  ⟨3070772,3399170⟩,
  ⟨3070733,3399137⟩,
  ⟨3070694,3399104⟩,
  ⟨3070655,3399070⟩,
  ⟨3070616,3399037⟩,
  ⟨3070577,3399003⟩,
  ⟨3070538,3398970⟩,
  ⟨3070499,3398937⟩,
  ⟨3070460,3398903⟩,
  ⟨3070421,3398870⟩,
  ⟨3070382,3398836⟩,
  ⟨3070343,3398803⟩,
  ⟨3070304,3398770⟩,
  ⟨3070265,3398736⟩,
  ⟨3070226,3398703⟩,
  ⟨3070187,3398669⟩
]

theorem screenA142000Block16352_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16352 screenA142000Boundary16384 screenA142000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 16352 screenA142000Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15872_15936 : List CellEndpoint := screenA142000Rows15872_15904++screenA142000Rows15904_15936
theorem screenA142000Block15872_15936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15872 screenA142000Boundary15936 screenA142000Rows15872_15936 :=
  screenA142000Block15872_15904.append screenA142000Block15904_15936

def screenA142000Rows15936_16000 : List CellEndpoint := screenA142000Rows15936_15968++screenA142000Rows15968_16000
theorem screenA142000Block15936_16000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15936 screenA142000Boundary16000 screenA142000Rows15936_16000 :=
  screenA142000Block15936_15968.append screenA142000Block15968_16000

def screenA142000Rows15872_16000 : List CellEndpoint := screenA142000Rows15872_15936++screenA142000Rows15936_16000
theorem screenA142000Block15872_16000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15872 screenA142000Boundary16000 screenA142000Rows15872_16000 :=
  screenA142000Block15872_15936.append screenA142000Block15936_16000

def screenA142000Rows16000_16064 : List CellEndpoint := screenA142000Rows16000_16032++screenA142000Rows16032_16064
theorem screenA142000Block16000_16064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16000 screenA142000Boundary16064 screenA142000Rows16000_16064 :=
  screenA142000Block16000_16032.append screenA142000Block16032_16064

def screenA142000Rows16064_16128 : List CellEndpoint := screenA142000Rows16064_16096++screenA142000Rows16096_16128
theorem screenA142000Block16064_16128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16064 screenA142000Boundary16128 screenA142000Rows16064_16128 :=
  screenA142000Block16064_16096.append screenA142000Block16096_16128

def screenA142000Rows16000_16128 : List CellEndpoint := screenA142000Rows16000_16064++screenA142000Rows16064_16128
theorem screenA142000Block16000_16128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16000 screenA142000Boundary16128 screenA142000Rows16000_16128 :=
  screenA142000Block16000_16064.append screenA142000Block16064_16128

def screenA142000Rows15872_16128 : List CellEndpoint := screenA142000Rows15872_16000++screenA142000Rows16000_16128
theorem screenA142000Block15872_16128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15872 screenA142000Boundary16128 screenA142000Rows15872_16128 :=
  screenA142000Block15872_16000.append screenA142000Block16000_16128

def screenA142000Rows16128_16192 : List CellEndpoint := screenA142000Rows16128_16160++screenA142000Rows16160_16192
theorem screenA142000Block16128_16192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16128 screenA142000Boundary16192 screenA142000Rows16128_16192 :=
  screenA142000Block16128_16160.append screenA142000Block16160_16192

def screenA142000Rows16192_16256 : List CellEndpoint := screenA142000Rows16192_16224++screenA142000Rows16224_16256
theorem screenA142000Block16192_16256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16192 screenA142000Boundary16256 screenA142000Rows16192_16256 :=
  screenA142000Block16192_16224.append screenA142000Block16224_16256

def screenA142000Rows16128_16256 : List CellEndpoint := screenA142000Rows16128_16192++screenA142000Rows16192_16256
theorem screenA142000Block16128_16256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16128 screenA142000Boundary16256 screenA142000Rows16128_16256 :=
  screenA142000Block16128_16192.append screenA142000Block16192_16256

def screenA142000Rows16256_16320 : List CellEndpoint := screenA142000Rows16256_16288++screenA142000Rows16288_16320
theorem screenA142000Block16256_16320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16256 screenA142000Boundary16320 screenA142000Rows16256_16320 :=
  screenA142000Block16256_16288.append screenA142000Block16288_16320

def screenA142000Rows16320_16384 : List CellEndpoint := screenA142000Rows16320_16352++screenA142000Rows16352_16384
theorem screenA142000Block16320_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16320 screenA142000Boundary16384 screenA142000Rows16320_16384 :=
  screenA142000Block16320_16352.append screenA142000Block16352_16384

def screenA142000Rows16256_16384 : List CellEndpoint := screenA142000Rows16256_16320++screenA142000Rows16320_16384
theorem screenA142000Block16256_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16256 screenA142000Boundary16384 screenA142000Rows16256_16384 :=
  screenA142000Block16256_16320.append screenA142000Block16320_16384

def screenA142000Rows16128_16384 : List CellEndpoint := screenA142000Rows16128_16256++screenA142000Rows16256_16384
theorem screenA142000Block16128_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary16128 screenA142000Boundary16384 screenA142000Rows16128_16384 :=
  screenA142000Block16128_16256.append screenA142000Block16256_16384

def screenA142000Rows15872_16384 : List CellEndpoint := screenA142000Rows15872_16128++screenA142000Rows16128_16384
theorem screenA142000Block15872_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15872 screenA142000Boundary16384 screenA142000Rows15872_16384 :=
  screenA142000Block15872_16128.append screenA142000Block16128_16384

end V8.RealModel.ScreenGrid
