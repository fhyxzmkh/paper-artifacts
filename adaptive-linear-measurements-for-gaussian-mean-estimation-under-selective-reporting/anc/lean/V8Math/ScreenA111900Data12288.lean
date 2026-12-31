import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows12288_12320 : List CellEndpoint := [
  ⟨3172768,3485569⟩,
  ⟨3172718,3485525⟩,
  ⟨3172669,3485482⟩,
  ⟨3172620,3485438⟩,
  ⟨3172571,3485395⟩,
  ⟨3172521,3485351⟩,
  ⟨3172472,3485308⟩,
  ⟨3172423,3485264⟩,
  ⟨3172374,3485220⟩,
  ⟨3172325,3485177⟩,
  ⟨3172276,3485133⟩,
  ⟨3172226,3485090⟩,
  ⟨3172177,3485046⟩,
  ⟨3172128,3485003⟩,
  ⟨3172079,3484959⟩,
  ⟨3172030,3484916⟩,
  ⟨3171980,3484872⟩,
  ⟨3171931,3484829⟩,
  ⟨3171882,3484785⟩,
  ⟨3171833,3484742⟩,
  ⟨3171784,3484698⟩,
  ⟨3171735,3484655⟩,
  ⟨3171685,3484611⟩,
  ⟨3171636,3484568⟩,
  ⟨3171587,3484525⟩,
  ⟨3171538,3484481⟩,
  ⟨3171489,3484438⟩,
  ⟨3171440,3484394⟩,
  ⟨3171391,3484351⟩,
  ⟨3171342,3484307⟩,
  ⟨3171292,3484264⟩,
  ⟨3171243,3484220⟩
]

theorem screenA111900Block12288_12320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12288 screenA111900Boundary12320 screenA111900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12288 screenA111900Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12320_12352 : List CellEndpoint := [
  ⟨3171194,3484177⟩,
  ⟨3171145,3484133⟩,
  ⟨3171096,3484090⟩,
  ⟨3171047,3484047⟩,
  ⟨3170998,3484003⟩,
  ⟨3170949,3483960⟩,
  ⟨3170899,3483916⟩,
  ⟨3170850,3483873⟩,
  ⟨3170801,3483829⟩,
  ⟨3170752,3483786⟩,
  ⟨3170703,3483743⟩,
  ⟨3170654,3483699⟩,
  ⟨3170605,3483656⟩,
  ⟨3170556,3483612⟩,
  ⟨3170507,3483569⟩,
  ⟨3170458,3483526⟩,
  ⟨3170409,3483482⟩,
  ⟨3170359,3483439⟩,
  ⟨3170310,3483395⟩,
  ⟨3170261,3483352⟩,
  ⟨3170212,3483309⟩,
  ⟨3170163,3483265⟩,
  ⟨3170114,3483222⟩,
  ⟨3170065,3483178⟩,
  ⟨3170016,3483135⟩,
  ⟨3169967,3483092⟩,
  ⟨3169918,3483048⟩,
  ⟨3169869,3483005⟩,
  ⟨3169820,3482962⟩,
  ⟨3169771,3482918⟩,
  ⟨3169722,3482875⟩,
  ⟨3169673,3482831⟩
]

theorem screenA111900Block12320_12352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12320 screenA111900Boundary12352 screenA111900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12320 screenA111900Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12352_12384 : List CellEndpoint := [
  ⟨3169624,3482788⟩,
  ⟨3169575,3482745⟩,
  ⟨3169526,3482701⟩,
  ⟨3169477,3482658⟩,
  ⟨3169428,3482615⟩,
  ⟨3169379,3482571⟩,
  ⟨3169330,3482528⟩,
  ⟨3169281,3482485⟩,
  ⟨3169232,3482441⟩,
  ⟨3169183,3482398⟩,
  ⟨3169134,3482355⟩,
  ⟨3169085,3482311⟩,
  ⟨3169036,3482268⟩,
  ⟨3168987,3482225⟩,
  ⟨3168938,3482182⟩,
  ⟨3168889,3482138⟩,
  ⟨3168840,3482095⟩,
  ⟨3168791,3482052⟩,
  ⟨3168742,3482008⟩,
  ⟨3168693,3481965⟩,
  ⟨3168644,3481922⟩,
  ⟨3168595,3481878⟩,
  ⟨3168546,3481835⟩,
  ⟨3168497,3481792⟩,
  ⟨3168448,3481749⟩,
  ⟨3168399,3481705⟩,
  ⟨3168350,3481662⟩,
  ⟨3168301,3481619⟩,
  ⟨3168252,3481576⟩,
  ⟨3168203,3481532⟩,
  ⟨3168154,3481489⟩,
  ⟨3168105,3481446⟩
]

theorem screenA111900Block12352_12384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12352 screenA111900Boundary12384 screenA111900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12352 screenA111900Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12384_12416 : List CellEndpoint := [
  ⟨3168056,3481402⟩,
  ⟨3168008,3481359⟩,
  ⟨3167959,3481316⟩,
  ⟨3167910,3481273⟩,
  ⟨3167861,3481230⟩,
  ⟨3167812,3481186⟩,
  ⟨3167763,3481143⟩,
  ⟨3167714,3481100⟩,
  ⟨3167665,3481057⟩,
  ⟨3167616,3481013⟩,
  ⟨3167567,3480970⟩,
  ⟨3167518,3480927⟩,
  ⟨3167470,3480884⟩,
  ⟨3167421,3480840⟩,
  ⟨3167372,3480797⟩,
  ⟨3167323,3480754⟩,
  ⟨3167274,3480711⟩,
  ⟨3167225,3480668⟩,
  ⟨3167176,3480624⟩,
  ⟨3167127,3480581⟩,
  ⟨3167078,3480538⟩,
  ⟨3167030,3480495⟩,
  ⟨3166981,3480452⟩,
  ⟨3166932,3480408⟩,
  ⟨3166883,3480365⟩,
  ⟨3166834,3480322⟩,
  ⟨3166785,3480279⟩,
  ⟨3166736,3480236⟩,
  ⟨3166688,3480193⟩,
  ⟨3166639,3480149⟩,
  ⟨3166590,3480106⟩,
  ⟨3166541,3480063⟩
]

theorem screenA111900Block12384_12416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12384 screenA111900Boundary12416 screenA111900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12384 screenA111900Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12416_12448 : List CellEndpoint := [
  ⟨3166492,3480020⟩,
  ⟨3166443,3479977⟩,
  ⟨3166394,3479934⟩,
  ⟨3166346,3479891⟩,
  ⟨3166297,3479847⟩,
  ⟨3166248,3479804⟩,
  ⟨3166199,3479761⟩,
  ⟨3166150,3479718⟩,
  ⟨3166102,3479675⟩,
  ⟨3166053,3479632⟩,
  ⟨3166004,3479589⟩,
  ⟨3165955,3479545⟩,
  ⟨3165906,3479502⟩,
  ⟨3165857,3479459⟩,
  ⟨3165809,3479416⟩,
  ⟨3165760,3479373⟩,
  ⟨3165711,3479330⟩,
  ⟨3165662,3479287⟩,
  ⟨3165614,3479244⟩,
  ⟨3165565,3479201⟩,
  ⟨3165516,3479157⟩,
  ⟨3165467,3479114⟩,
  ⟨3165418,3479071⟩,
  ⟨3165370,3479028⟩,
  ⟨3165321,3478985⟩,
  ⟨3165272,3478942⟩,
  ⟨3165223,3478899⟩,
  ⟨3165174,3478856⟩,
  ⟨3165126,3478813⟩,
  ⟨3165077,3478770⟩,
  ⟨3165028,3478727⟩,
  ⟨3164979,3478684⟩
]

theorem screenA111900Block12416_12448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12416 screenA111900Boundary12448 screenA111900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12416 screenA111900Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12448_12480 : List CellEndpoint := [
  ⟨3164931,3478640⟩,
  ⟨3164882,3478597⟩,
  ⟨3164833,3478554⟩,
  ⟨3164784,3478511⟩,
  ⟨3164736,3478468⟩,
  ⟨3164687,3478425⟩,
  ⟨3164638,3478382⟩,
  ⟨3164589,3478339⟩,
  ⟨3164541,3478296⟩,
  ⟨3164492,3478253⟩,
  ⟨3164443,3478210⟩,
  ⟨3164395,3478167⟩,
  ⟨3164346,3478124⟩,
  ⟨3164297,3478081⟩,
  ⟨3164248,3478038⟩,
  ⟨3164200,3477995⟩,
  ⟨3164151,3477952⟩,
  ⟨3164102,3477909⟩,
  ⟨3164054,3477866⟩,
  ⟨3164005,3477823⟩,
  ⟨3163956,3477780⟩,
  ⟨3163908,3477737⟩,
  ⟨3163859,3477694⟩,
  ⟨3163810,3477651⟩,
  ⟨3163761,3477608⟩,
  ⟨3163713,3477565⟩,
  ⟨3163664,3477522⟩,
  ⟨3163615,3477479⟩,
  ⟨3163567,3477436⟩,
  ⟨3163518,3477393⟩,
  ⟨3163469,3477350⟩,
  ⟨3163421,3477307⟩
]

theorem screenA111900Block12448_12480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12448 screenA111900Boundary12480 screenA111900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12448 screenA111900Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12480_12512 : List CellEndpoint := [
  ⟨3163372,3477264⟩,
  ⟨3163323,3477221⟩,
  ⟨3163275,3477178⟩,
  ⟨3163226,3477135⟩,
  ⟨3163178,3477092⟩,
  ⟨3163129,3477049⟩,
  ⟨3163080,3477006⟩,
  ⟨3163032,3476963⟩,
  ⟨3162983,3476920⟩,
  ⟨3162934,3476878⟩,
  ⟨3162886,3476835⟩,
  ⟨3162837,3476792⟩,
  ⟨3162789,3476749⟩,
  ⟨3162740,3476706⟩,
  ⟨3162691,3476663⟩,
  ⟨3162643,3476620⟩,
  ⟨3162594,3476577⟩,
  ⟨3162545,3476534⟩,
  ⟨3162497,3476491⟩,
  ⟨3162448,3476448⟩,
  ⟨3162400,3476405⟩,
  ⟨3162351,3476362⟩,
  ⟨3162302,3476320⟩,
  ⟨3162254,3476277⟩,
  ⟨3162205,3476234⟩,
  ⟨3162157,3476191⟩,
  ⟨3162108,3476148⟩,
  ⟨3162060,3476105⟩,
  ⟨3162011,3476062⟩,
  ⟨3161962,3476019⟩,
  ⟨3161914,3475976⟩,
  ⟨3161865,3475934⟩
]

theorem screenA111900Block12480_12512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12480 screenA111900Boundary12512 screenA111900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12480 screenA111900Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12512_12544 : List CellEndpoint := [
  ⟨3161817,3475891⟩,
  ⟨3161768,3475848⟩,
  ⟨3161720,3475805⟩,
  ⟨3161671,3475762⟩,
  ⟨3161623,3475719⟩,
  ⟨3161574,3475676⟩,
  ⟨3161525,3475634⟩,
  ⟨3161477,3475591⟩,
  ⟨3161428,3475548⟩,
  ⟨3161380,3475505⟩,
  ⟨3161331,3475462⟩,
  ⟨3161283,3475419⟩,
  ⟨3161234,3475377⟩,
  ⟨3161186,3475334⟩,
  ⟨3161137,3475291⟩,
  ⟨3161089,3475248⟩,
  ⟨3161040,3475205⟩,
  ⟨3160992,3475162⟩,
  ⟨3160943,3475120⟩,
  ⟨3160895,3475077⟩,
  ⟨3160846,3475034⟩,
  ⟨3160798,3474991⟩,
  ⟨3160749,3474948⟩,
  ⟨3160701,3474906⟩,
  ⟨3160652,3474863⟩,
  ⟨3160604,3474820⟩,
  ⟨3160555,3474777⟩,
  ⟨3160507,3474734⟩,
  ⟨3160458,3474692⟩,
  ⟨3160410,3474649⟩,
  ⟨3160361,3474606⟩,
  ⟨3160313,3474563⟩
]

theorem screenA111900Block12512_12544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12512 screenA111900Boundary12544 screenA111900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12512 screenA111900Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12544_12576 : List CellEndpoint := [
  ⟨3160264,3474520⟩,
  ⟨3160216,3474478⟩,
  ⟨3160167,3474435⟩,
  ⟨3160119,3474392⟩,
  ⟨3160070,3474349⟩,
  ⟨3160022,3474307⟩,
  ⟨3159973,3474264⟩,
  ⟨3159925,3474221⟩,
  ⟨3159877,3474178⟩,
  ⟨3159828,3474136⟩,
  ⟨3159780,3474093⟩,
  ⟨3159731,3474050⟩,
  ⟨3159683,3474007⟩,
  ⟨3159634,3473965⟩,
  ⟨3159586,3473922⟩,
  ⟨3159537,3473879⟩,
  ⟨3159489,3473836⟩,
  ⟨3159441,3473794⟩,
  ⟨3159392,3473751⟩,
  ⟨3159344,3473708⟩,
  ⟨3159295,3473666⟩,
  ⟨3159247,3473623⟩,
  ⟨3159199,3473580⟩,
  ⟨3159150,3473537⟩,
  ⟨3159102,3473495⟩,
  ⟨3159053,3473452⟩,
  ⟨3159005,3473409⟩,
  ⟨3158957,3473367⟩,
  ⟨3158908,3473324⟩,
  ⟨3158860,3473281⟩,
  ⟨3158811,3473239⟩,
  ⟨3158763,3473196⟩
]

theorem screenA111900Block12544_12576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12544 screenA111900Boundary12576 screenA111900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12544 screenA111900Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12576_12608 : List CellEndpoint := [
  ⟨3158715,3473153⟩,
  ⟨3158666,3473110⟩,
  ⟨3158618,3473068⟩,
  ⟨3158569,3473025⟩,
  ⟨3158521,3472982⟩,
  ⟨3158473,3472940⟩,
  ⟨3158424,3472897⟩,
  ⟨3158376,3472854⟩,
  ⟨3158328,3472812⟩,
  ⟨3158279,3472769⟩,
  ⟨3158231,3472726⟩,
  ⟨3158182,3472684⟩,
  ⟨3158134,3472641⟩,
  ⟨3158086,3472599⟩,
  ⟨3158037,3472556⟩,
  ⟨3157989,3472513⟩,
  ⟨3157941,3472471⟩,
  ⟨3157892,3472428⟩,
  ⟨3157844,3472385⟩,
  ⟨3157796,3472343⟩,
  ⟨3157747,3472300⟩,
  ⟨3157699,3472257⟩,
  ⟨3157651,3472215⟩,
  ⟨3157602,3472172⟩,
  ⟨3157554,3472130⟩,
  ⟨3157506,3472087⟩,
  ⟨3157458,3472044⟩,
  ⟨3157409,3472002⟩,
  ⟨3157361,3471959⟩,
  ⟨3157313,3471917⟩,
  ⟨3157264,3471874⟩,
  ⟨3157216,3471831⟩
]

theorem screenA111900Block12576_12608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12576 screenA111900Boundary12608 screenA111900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12576 screenA111900Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12608_12640 : List CellEndpoint := [
  ⟨3157168,3471789⟩,
  ⟨3157119,3471746⟩,
  ⟨3157071,3471704⟩,
  ⟨3157023,3471661⟩,
  ⟨3156975,3471619⟩,
  ⟨3156926,3471576⟩,
  ⟨3156878,3471533⟩,
  ⟨3156830,3471491⟩,
  ⟨3156782,3471448⟩,
  ⟨3156733,3471406⟩,
  ⟨3156685,3471363⟩,
  ⟨3156637,3471321⟩,
  ⟨3156588,3471278⟩,
  ⟨3156540,3471235⟩,
  ⟨3156492,3471193⟩,
  ⟨3156444,3471150⟩,
  ⟨3156395,3471108⟩,
  ⟨3156347,3471065⟩,
  ⟨3156299,3471023⟩,
  ⟨3156251,3470980⟩,
  ⟨3156202,3470938⟩,
  ⟨3156154,3470895⟩,
  ⟨3156106,3470853⟩,
  ⟨3156058,3470810⟩,
  ⟨3156010,3470768⟩,
  ⟨3155961,3470725⟩,
  ⟨3155913,3470683⟩,
  ⟨3155865,3470640⟩,
  ⟨3155817,3470598⟩,
  ⟨3155768,3470555⟩,
  ⟨3155720,3470513⟩,
  ⟨3155672,3470470⟩
]

theorem screenA111900Block12608_12640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12608 screenA111900Boundary12640 screenA111900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12608 screenA111900Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12640_12672 : List CellEndpoint := [
  ⟨3155624,3470428⟩,
  ⟨3155576,3470385⟩,
  ⟨3155527,3470343⟩,
  ⟨3155479,3470300⟩,
  ⟨3155431,3470258⟩,
  ⟨3155383,3470215⟩,
  ⟨3155335,3470173⟩,
  ⟨3155286,3470130⟩,
  ⟨3155238,3470088⟩,
  ⟨3155190,3470045⟩,
  ⟨3155142,3470003⟩,
  ⟨3155094,3469960⟩,
  ⟨3155046,3469918⟩,
  ⟨3154997,3469875⟩,
  ⟨3154949,3469833⟩,
  ⟨3154901,3469790⟩,
  ⟨3154853,3469748⟩,
  ⟨3154805,3469706⟩,
  ⟨3154757,3469663⟩,
  ⟨3154708,3469621⟩,
  ⟨3154660,3469578⟩,
  ⟨3154612,3469536⟩,
  ⟨3154564,3469493⟩,
  ⟨3154516,3469451⟩,
  ⟨3154468,3469409⟩,
  ⟨3154420,3469366⟩,
  ⟨3154372,3469324⟩,
  ⟨3154323,3469281⟩,
  ⟨3154275,3469239⟩,
  ⟨3154227,3469196⟩,
  ⟨3154179,3469154⟩,
  ⟨3154131,3469112⟩
]

theorem screenA111900Block12640_12672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12640 screenA111900Boundary12672 screenA111900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12640 screenA111900Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12672_12704 : List CellEndpoint := [
  ⟨3154083,3469069⟩,
  ⟨3154035,3469027⟩,
  ⟨3153987,3468984⟩,
  ⟨3153938,3468942⟩,
  ⟨3153890,3468900⟩,
  ⟨3153842,3468857⟩,
  ⟨3153794,3468815⟩,
  ⟨3153746,3468772⟩,
  ⟨3153698,3468730⟩,
  ⟨3153650,3468688⟩,
  ⟨3153602,3468645⟩,
  ⟨3153554,3468603⟩,
  ⟨3153506,3468561⟩,
  ⟨3153458,3468518⟩,
  ⟨3153410,3468476⟩,
  ⟨3153362,3468434⟩,
  ⟨3153313,3468391⟩,
  ⟨3153265,3468349⟩,
  ⟨3153217,3468306⟩,
  ⟨3153169,3468264⟩,
  ⟨3153121,3468222⟩,
  ⟨3153073,3468179⟩,
  ⟨3153025,3468137⟩,
  ⟨3152977,3468095⟩,
  ⟨3152929,3468052⟩,
  ⟨3152881,3468010⟩,
  ⟨3152833,3467968⟩,
  ⟨3152785,3467925⟩,
  ⟨3152737,3467883⟩,
  ⟨3152689,3467841⟩,
  ⟨3152641,3467798⟩,
  ⟨3152593,3467756⟩
]

theorem screenA111900Block12672_12704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12672 screenA111900Boundary12704 screenA111900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12672 screenA111900Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12704_12736 : List CellEndpoint := [
  ⟨3152545,3467714⟩,
  ⟨3152497,3467672⟩,
  ⟨3152449,3467629⟩,
  ⟨3152401,3467587⟩,
  ⟨3152353,3467545⟩,
  ⟨3152305,3467502⟩,
  ⟨3152257,3467460⟩,
  ⟨3152209,3467418⟩,
  ⟨3152161,3467375⟩,
  ⟨3152113,3467333⟩,
  ⟨3152065,3467291⟩,
  ⟨3152017,3467249⟩,
  ⟨3151969,3467206⟩,
  ⟨3151921,3467164⟩,
  ⟨3151873,3467122⟩,
  ⟨3151825,3467080⟩,
  ⟨3151777,3467037⟩,
  ⟨3151729,3466995⟩,
  ⟨3151681,3466953⟩,
  ⟨3151633,3466910⟩,
  ⟨3151585,3466868⟩,
  ⟨3151537,3466826⟩,
  ⟨3151489,3466784⟩,
  ⟨3151441,3466741⟩,
  ⟨3151393,3466699⟩,
  ⟨3151345,3466657⟩,
  ⟨3151297,3466615⟩,
  ⟨3151249,3466573⟩,
  ⟨3151201,3466530⟩,
  ⟨3151153,3466488⟩,
  ⟨3151105,3466446⟩,
  ⟨3151057,3466404⟩
]

theorem screenA111900Block12704_12736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12704 screenA111900Boundary12736 screenA111900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12704 screenA111900Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12736_12768 : List CellEndpoint := [
  ⟨3151009,3466361⟩,
  ⟨3150961,3466319⟩,
  ⟨3150914,3466277⟩,
  ⟨3150866,3466235⟩,
  ⟨3150818,3466193⟩,
  ⟨3150770,3466150⟩,
  ⟨3150722,3466108⟩,
  ⟨3150674,3466066⟩,
  ⟨3150626,3466024⟩,
  ⟨3150578,3465982⟩,
  ⟨3150530,3465939⟩,
  ⟨3150482,3465897⟩,
  ⟨3150434,3465855⟩,
  ⟨3150386,3465813⟩,
  ⟨3150339,3465771⟩,
  ⟨3150291,3465728⟩,
  ⟨3150243,3465686⟩,
  ⟨3150195,3465644⟩,
  ⟨3150147,3465602⟩,
  ⟨3150099,3465560⟩,
  ⟨3150051,3465518⟩,
  ⟨3150003,3465475⟩,
  ⟨3149955,3465433⟩,
  ⟨3149908,3465391⟩,
  ⟨3149860,3465349⟩,
  ⟨3149812,3465307⟩,
  ⟨3149764,3465265⟩,
  ⟨3149716,3465223⟩,
  ⟨3149668,3465180⟩,
  ⟨3149620,3465138⟩,
  ⟨3149572,3465096⟩,
  ⟨3149525,3465054⟩
]

theorem screenA111900Block12736_12768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12736 screenA111900Boundary12768 screenA111900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12736 screenA111900Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12768_12800 : List CellEndpoint := [
  ⟨3149477,3465012⟩,
  ⟨3149429,3464970⟩,
  ⟨3149381,3464928⟩,
  ⟨3149333,3464886⟩,
  ⟨3149285,3464843⟩,
  ⟨3149238,3464801⟩,
  ⟨3149190,3464759⟩,
  ⟨3149142,3464717⟩,
  ⟨3149094,3464675⟩,
  ⟨3149046,3464633⟩,
  ⟨3148998,3464591⟩,
  ⟨3148951,3464549⟩,
  ⟨3148903,3464507⟩,
  ⟨3148855,3464465⟩,
  ⟨3148807,3464422⟩,
  ⟨3148759,3464380⟩,
  ⟨3148712,3464338⟩,
  ⟨3148664,3464296⟩,
  ⟨3148616,3464254⟩,
  ⟨3148568,3464212⟩,
  ⟨3148520,3464170⟩,
  ⟨3148473,3464128⟩,
  ⟨3148425,3464086⟩,
  ⟨3148377,3464044⟩,
  ⟨3148329,3464002⟩,
  ⟨3148282,3463960⟩,
  ⟨3148234,3463918⟩,
  ⟨3148186,3463876⟩,
  ⟨3148138,3463834⟩,
  ⟨3148090,3463791⟩,
  ⟨3148043,3463749⟩,
  ⟨3147995,3463707⟩
]

theorem screenA111900Block12768_12800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12768 screenA111900Boundary12800 screenA111900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12768 screenA111900Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12288_12352 : List CellEndpoint := screenA111900Rows12288_12320++screenA111900Rows12320_12352
theorem screenA111900Block12288_12352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12288 screenA111900Boundary12352 screenA111900Rows12288_12352 :=
  screenA111900Block12288_12320.append screenA111900Block12320_12352

def screenA111900Rows12352_12416 : List CellEndpoint := screenA111900Rows12352_12384++screenA111900Rows12384_12416
theorem screenA111900Block12352_12416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12352 screenA111900Boundary12416 screenA111900Rows12352_12416 :=
  screenA111900Block12352_12384.append screenA111900Block12384_12416

def screenA111900Rows12288_12416 : List CellEndpoint := screenA111900Rows12288_12352++screenA111900Rows12352_12416
theorem screenA111900Block12288_12416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12288 screenA111900Boundary12416 screenA111900Rows12288_12416 :=
  screenA111900Block12288_12352.append screenA111900Block12352_12416

def screenA111900Rows12416_12480 : List CellEndpoint := screenA111900Rows12416_12448++screenA111900Rows12448_12480
theorem screenA111900Block12416_12480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12416 screenA111900Boundary12480 screenA111900Rows12416_12480 :=
  screenA111900Block12416_12448.append screenA111900Block12448_12480

def screenA111900Rows12480_12544 : List CellEndpoint := screenA111900Rows12480_12512++screenA111900Rows12512_12544
theorem screenA111900Block12480_12544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12480 screenA111900Boundary12544 screenA111900Rows12480_12544 :=
  screenA111900Block12480_12512.append screenA111900Block12512_12544

def screenA111900Rows12416_12544 : List CellEndpoint := screenA111900Rows12416_12480++screenA111900Rows12480_12544
theorem screenA111900Block12416_12544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12416 screenA111900Boundary12544 screenA111900Rows12416_12544 :=
  screenA111900Block12416_12480.append screenA111900Block12480_12544

def screenA111900Rows12288_12544 : List CellEndpoint := screenA111900Rows12288_12416++screenA111900Rows12416_12544
theorem screenA111900Block12288_12544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12288 screenA111900Boundary12544 screenA111900Rows12288_12544 :=
  screenA111900Block12288_12416.append screenA111900Block12416_12544

def screenA111900Rows12544_12608 : List CellEndpoint := screenA111900Rows12544_12576++screenA111900Rows12576_12608
theorem screenA111900Block12544_12608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12544 screenA111900Boundary12608 screenA111900Rows12544_12608 :=
  screenA111900Block12544_12576.append screenA111900Block12576_12608

def screenA111900Rows12608_12672 : List CellEndpoint := screenA111900Rows12608_12640++screenA111900Rows12640_12672
theorem screenA111900Block12608_12672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12608 screenA111900Boundary12672 screenA111900Rows12608_12672 :=
  screenA111900Block12608_12640.append screenA111900Block12640_12672

def screenA111900Rows12544_12672 : List CellEndpoint := screenA111900Rows12544_12608++screenA111900Rows12608_12672
theorem screenA111900Block12544_12672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12544 screenA111900Boundary12672 screenA111900Rows12544_12672 :=
  screenA111900Block12544_12608.append screenA111900Block12608_12672

def screenA111900Rows12672_12736 : List CellEndpoint := screenA111900Rows12672_12704++screenA111900Rows12704_12736
theorem screenA111900Block12672_12736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12672 screenA111900Boundary12736 screenA111900Rows12672_12736 :=
  screenA111900Block12672_12704.append screenA111900Block12704_12736

def screenA111900Rows12736_12800 : List CellEndpoint := screenA111900Rows12736_12768++screenA111900Rows12768_12800
theorem screenA111900Block12736_12800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12736 screenA111900Boundary12800 screenA111900Rows12736_12800 :=
  screenA111900Block12736_12768.append screenA111900Block12768_12800

def screenA111900Rows12672_12800 : List CellEndpoint := screenA111900Rows12672_12736++screenA111900Rows12736_12800
theorem screenA111900Block12672_12800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12672 screenA111900Boundary12800 screenA111900Rows12672_12800 :=
  screenA111900Block12672_12736.append screenA111900Block12736_12800

def screenA111900Rows12544_12800 : List CellEndpoint := screenA111900Rows12544_12672++screenA111900Rows12672_12800
theorem screenA111900Block12544_12800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12544 screenA111900Boundary12800 screenA111900Rows12544_12800 :=
  screenA111900Block12544_12672.append screenA111900Block12672_12800

def screenA111900Rows12288_12800 : List CellEndpoint := screenA111900Rows12288_12544++screenA111900Rows12544_12800
theorem screenA111900Block12288_12800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12288 screenA111900Boundary12800 screenA111900Rows12288_12800 :=
  screenA111900Block12288_12544.append screenA111900Block12544_12800

end V8.RealModel.ScreenGrid
