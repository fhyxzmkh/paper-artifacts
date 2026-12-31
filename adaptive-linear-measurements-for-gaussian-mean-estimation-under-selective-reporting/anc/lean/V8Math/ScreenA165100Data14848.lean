import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows14848_14880 : List CellEndpoint := [
  ⟨3179569,3495978⟩,
  ⟨3179527,3495942⟩,
  ⟨3179486,3495906⟩,
  ⟨3179445,3495870⟩,
  ⟨3179404,3495834⟩,
  ⟨3179362,3495798⟩,
  ⟨3179321,3495762⟩,
  ⟨3179280,3495726⟩,
  ⟨3179239,3495690⟩,
  ⟨3179197,3495654⟩,
  ⟨3179156,3495618⟩,
  ⟨3179115,3495582⟩,
  ⟨3179074,3495546⟩,
  ⟨3179032,3495511⟩,
  ⟨3178991,3495475⟩,
  ⟨3178950,3495439⟩,
  ⟨3178909,3495403⟩,
  ⟨3178867,3495367⟩,
  ⟨3178826,3495331⟩,
  ⟨3178785,3495295⟩,
  ⟨3178744,3495259⟩,
  ⟨3178703,3495223⟩,
  ⟨3178661,3495187⟩,
  ⟨3178620,3495152⟩,
  ⟨3178579,3495116⟩,
  ⟨3178538,3495080⟩,
  ⟨3178497,3495044⟩,
  ⟨3178455,3495008⟩,
  ⟨3178414,3494972⟩,
  ⟨3178373,3494936⟩,
  ⟨3178332,3494900⟩,
  ⟨3178290,3494864⟩
]

theorem screenA165100Block14848_14880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14848 screenA165100Boundary14880 screenA165100Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14848 screenA165100Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14880_14912 : List CellEndpoint := [
  ⟨3178249,3494829⟩,
  ⟨3178208,3494793⟩,
  ⟨3178167,3494757⟩,
  ⟨3178126,3494721⟩,
  ⟨3178084,3494685⟩,
  ⟨3178043,3494649⟩,
  ⟨3178002,3494613⟩,
  ⟨3177961,3494577⟩,
  ⟨3177920,3494542⟩,
  ⟨3177879,3494506⟩,
  ⟨3177837,3494470⟩,
  ⟨3177796,3494434⟩,
  ⟨3177755,3494398⟩,
  ⟨3177714,3494362⟩,
  ⟨3177673,3494326⟩,
  ⟨3177631,3494291⟩,
  ⟨3177590,3494255⟩,
  ⟨3177549,3494219⟩,
  ⟨3177508,3494183⟩,
  ⟨3177467,3494147⟩,
  ⟨3177426,3494111⟩,
  ⟨3177384,3494076⟩,
  ⟨3177343,3494040⟩,
  ⟨3177302,3494004⟩,
  ⟨3177261,3493968⟩,
  ⟨3177220,3493932⟩,
  ⟨3177179,3493896⟩,
  ⟨3177138,3493861⟩,
  ⟨3177096,3493825⟩,
  ⟨3177055,3493789⟩,
  ⟨3177014,3493753⟩,
  ⟨3176973,3493717⟩
]

theorem screenA165100Block14880_14912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14880 screenA165100Boundary14912 screenA165100Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14880 screenA165100Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14912_14944 : List CellEndpoint := [
  ⟨3176932,3493682⟩,
  ⟨3176891,3493646⟩,
  ⟨3176850,3493610⟩,
  ⟨3176808,3493574⟩,
  ⟨3176767,3493538⟩,
  ⟨3176726,3493503⟩,
  ⟨3176685,3493467⟩,
  ⟨3176644,3493431⟩,
  ⟨3176603,3493395⟩,
  ⟨3176562,3493359⟩,
  ⟨3176521,3493324⟩,
  ⟨3176479,3493288⟩,
  ⟨3176438,3493252⟩,
  ⟨3176397,3493216⟩,
  ⟨3176356,3493180⟩,
  ⟨3176315,3493145⟩,
  ⟨3176274,3493109⟩,
  ⟨3176233,3493073⟩,
  ⟨3176192,3493037⟩,
  ⟨3176151,3493002⟩,
  ⟨3176109,3492966⟩,
  ⟨3176068,3492930⟩,
  ⟨3176027,3492894⟩,
  ⟨3175986,3492859⟩,
  ⟨3175945,3492823⟩,
  ⟨3175904,3492787⟩,
  ⟨3175863,3492751⟩,
  ⟨3175822,3492715⟩,
  ⟨3175781,3492680⟩,
  ⟨3175740,3492644⟩,
  ⟨3175699,3492608⟩,
  ⟨3175658,3492573⟩
]

theorem screenA165100Block14912_14944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14912 screenA165100Boundary14944 screenA165100Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14912 screenA165100Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14944_14976 : List CellEndpoint := [
  ⟨3175616,3492537⟩,
  ⟨3175575,3492501⟩,
  ⟨3175534,3492465⟩,
  ⟨3175493,3492430⟩,
  ⟨3175452,3492394⟩,
  ⟨3175411,3492358⟩,
  ⟨3175370,3492322⟩,
  ⟨3175329,3492287⟩,
  ⟨3175288,3492251⟩,
  ⟨3175247,3492215⟩,
  ⟨3175206,3492179⟩,
  ⟨3175165,3492144⟩,
  ⟨3175124,3492108⟩,
  ⟨3175083,3492072⟩,
  ⟨3175042,3492037⟩,
  ⟨3175001,3492001⟩,
  ⟨3174960,3491965⟩,
  ⟨3174919,3491929⟩,
  ⟨3174878,3491894⟩,
  ⟨3174836,3491858⟩,
  ⟨3174795,3491822⟩,
  ⟨3174754,3491787⟩,
  ⟨3174713,3491751⟩,
  ⟨3174672,3491715⟩,
  ⟨3174631,3491680⟩,
  ⟨3174590,3491644⟩,
  ⟨3174549,3491608⟩,
  ⟨3174508,3491572⟩,
  ⟨3174467,3491537⟩,
  ⟨3174426,3491501⟩,
  ⟨3174385,3491465⟩,
  ⟨3174344,3491430⟩
]

theorem screenA165100Block14944_14976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14944 screenA165100Boundary14976 screenA165100Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14944 screenA165100Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14976_15008 : List CellEndpoint := [
  ⟨3174303,3491394⟩,
  ⟨3174262,3491358⟩,
  ⟨3174221,3491323⟩,
  ⟨3174180,3491287⟩,
  ⟨3174139,3491251⟩,
  ⟨3174098,3491216⟩,
  ⟨3174057,3491180⟩,
  ⟨3174016,3491144⟩,
  ⟨3173975,3491109⟩,
  ⟨3173934,3491073⟩,
  ⟨3173893,3491037⟩,
  ⟨3173852,3491002⟩,
  ⟨3173811,3490966⟩,
  ⟨3173770,3490930⟩,
  ⟨3173729,3490895⟩,
  ⟨3173688,3490859⟩,
  ⟨3173647,3490823⟩,
  ⟨3173606,3490788⟩,
  ⟨3173566,3490752⟩,
  ⟨3173525,3490717⟩,
  ⟨3173484,3490681⟩,
  ⟨3173443,3490645⟩,
  ⟨3173402,3490610⟩,
  ⟨3173361,3490574⟩,
  ⟨3173320,3490538⟩,
  ⟨3173279,3490503⟩,
  ⟨3173238,3490467⟩,
  ⟨3173197,3490432⟩,
  ⟨3173156,3490396⟩,
  ⟨3173115,3490360⟩,
  ⟨3173074,3490325⟩,
  ⟨3173033,3490289⟩
]

theorem screenA165100Block14976_15008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14976 screenA165100Boundary15008 screenA165100Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14976 screenA165100Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15008_15040 : List CellEndpoint := [
  ⟨3172992,3490253⟩,
  ⟨3172951,3490218⟩,
  ⟨3172910,3490182⟩,
  ⟨3172869,3490147⟩,
  ⟨3172828,3490111⟩,
  ⟨3172787,3490075⟩,
  ⟨3172747,3490040⟩,
  ⟨3172706,3490004⟩,
  ⟨3172665,3489969⟩,
  ⟨3172624,3489933⟩,
  ⟨3172583,3489897⟩,
  ⟨3172542,3489862⟩,
  ⟨3172501,3489826⟩,
  ⟨3172460,3489791⟩,
  ⟨3172419,3489755⟩,
  ⟨3172378,3489720⟩,
  ⟨3172337,3489684⟩,
  ⟨3172296,3489648⟩,
  ⟨3172255,3489613⟩,
  ⟨3172214,3489577⟩,
  ⟨3172174,3489542⟩,
  ⟨3172133,3489506⟩,
  ⟨3172092,3489471⟩,
  ⟨3172051,3489435⟩,
  ⟨3172010,3489399⟩,
  ⟨3171969,3489364⟩,
  ⟨3171928,3489328⟩,
  ⟨3171887,3489293⟩,
  ⟨3171846,3489257⟩,
  ⟨3171805,3489222⟩,
  ⟨3171765,3489186⟩,
  ⟨3171724,3489151⟩
]

theorem screenA165100Block15008_15040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15008 screenA165100Boundary15040 screenA165100Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15008 screenA165100Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15040_15072 : List CellEndpoint := [
  ⟨3171683,3489115⟩,
  ⟨3171642,3489079⟩,
  ⟨3171601,3489044⟩,
  ⟨3171560,3489008⟩,
  ⟨3171519,3488973⟩,
  ⟨3171478,3488937⟩,
  ⟨3171438,3488902⟩,
  ⟨3171397,3488866⟩,
  ⟨3171356,3488831⟩,
  ⟨3171315,3488795⟩,
  ⟨3171274,3488760⟩,
  ⟨3171233,3488724⟩,
  ⟨3171192,3488689⟩,
  ⟨3171151,3488653⟩,
  ⟨3171111,3488618⟩,
  ⟨3171070,3488582⟩,
  ⟨3171029,3488547⟩,
  ⟨3170988,3488511⟩,
  ⟨3170947,3488475⟩,
  ⟨3170906,3488440⟩,
  ⟨3170865,3488404⟩,
  ⟨3170825,3488369⟩,
  ⟨3170784,3488333⟩,
  ⟨3170743,3488298⟩,
  ⟨3170702,3488262⟩,
  ⟨3170661,3488227⟩,
  ⟨3170620,3488191⟩,
  ⟨3170580,3488156⟩,
  ⟨3170539,3488121⟩,
  ⟨3170498,3488085⟩,
  ⟨3170457,3488050⟩,
  ⟨3170416,3488014⟩
]

theorem screenA165100Block15040_15072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15040 screenA165100Boundary15072 screenA165100Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15040 screenA165100Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15072_15104 : List CellEndpoint := [
  ⟨3170376,3487979⟩,
  ⟨3170335,3487943⟩,
  ⟨3170294,3487908⟩,
  ⟨3170253,3487872⟩,
  ⟨3170212,3487837⟩,
  ⟨3170171,3487801⟩,
  ⟨3170131,3487766⟩,
  ⟨3170090,3487730⟩,
  ⟨3170049,3487695⟩,
  ⟨3170008,3487659⟩,
  ⟨3169967,3487624⟩,
  ⟨3169927,3487588⟩,
  ⟨3169886,3487553⟩,
  ⟨3169845,3487518⟩,
  ⟨3169804,3487482⟩,
  ⟨3169763,3487447⟩,
  ⟨3169723,3487411⟩,
  ⟨3169682,3487376⟩,
  ⟨3169641,3487340⟩,
  ⟨3169600,3487305⟩,
  ⟨3169560,3487269⟩,
  ⟨3169519,3487234⟩,
  ⟨3169478,3487199⟩,
  ⟨3169437,3487163⟩,
  ⟨3169396,3487128⟩,
  ⟨3169356,3487092⟩,
  ⟨3169315,3487057⟩,
  ⟨3169274,3487021⟩,
  ⟨3169233,3486986⟩,
  ⟨3169193,3486951⟩,
  ⟨3169152,3486915⟩,
  ⟨3169111,3486880⟩
]

theorem screenA165100Block15072_15104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15072 screenA165100Boundary15104 screenA165100Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15072 screenA165100Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15104_15136 : List CellEndpoint := [
  ⟨3169070,3486844⟩,
  ⟨3169030,3486809⟩,
  ⟨3168989,3486773⟩,
  ⟨3168948,3486738⟩,
  ⟨3168907,3486703⟩,
  ⟨3168867,3486667⟩,
  ⟨3168826,3486632⟩,
  ⟨3168785,3486596⟩,
  ⟨3168744,3486561⟩,
  ⟨3168704,3486526⟩,
  ⟨3168663,3486490⟩,
  ⟨3168622,3486455⟩,
  ⟨3168581,3486419⟩,
  ⟨3168541,3486384⟩,
  ⟨3168500,3486349⟩,
  ⟨3168459,3486313⟩,
  ⟨3168419,3486278⟩,
  ⟨3168378,3486242⟩,
  ⟨3168337,3486207⟩,
  ⟨3168296,3486172⟩,
  ⟨3168256,3486136⟩,
  ⟨3168215,3486101⟩,
  ⟨3168174,3486066⟩,
  ⟨3168134,3486030⟩,
  ⟨3168093,3485995⟩,
  ⟨3168052,3485960⟩,
  ⟨3168011,3485924⟩,
  ⟨3167971,3485889⟩,
  ⟨3167930,3485853⟩,
  ⟨3167889,3485818⟩,
  ⟨3167849,3485783⟩,
  ⟨3167808,3485747⟩
]

theorem screenA165100Block15104_15136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15104 screenA165100Boundary15136 screenA165100Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15104 screenA165100Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15136_15168 : List CellEndpoint := [
  ⟨3167767,3485712⟩,
  ⟨3167727,3485677⟩,
  ⟨3167686,3485641⟩,
  ⟨3167645,3485606⟩,
  ⟨3167605,3485571⟩,
  ⟨3167564,3485535⟩,
  ⟨3167523,3485500⟩,
  ⟨3167482,3485465⟩,
  ⟨3167442,3485429⟩,
  ⟨3167401,3485394⟩,
  ⟨3167360,3485359⟩,
  ⟨3167320,3485323⟩,
  ⟨3167279,3485288⟩,
  ⟨3167238,3485253⟩,
  ⟨3167198,3485217⟩,
  ⟨3167157,3485182⟩,
  ⟨3167116,3485147⟩,
  ⟨3167076,3485111⟩,
  ⟨3167035,3485076⟩,
  ⟨3166994,3485041⟩,
  ⟨3166954,3485005⟩,
  ⟨3166913,3484970⟩,
  ⟨3166872,3484935⟩,
  ⟨3166832,3484900⟩,
  ⟨3166791,3484864⟩,
  ⟨3166751,3484829⟩,
  ⟨3166710,3484794⟩,
  ⟨3166669,3484758⟩,
  ⟨3166629,3484723⟩,
  ⟨3166588,3484688⟩,
  ⟨3166547,3484652⟩,
  ⟨3166507,3484617⟩
]

theorem screenA165100Block15136_15168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15136 screenA165100Boundary15168 screenA165100Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15136 screenA165100Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15168_15200 : List CellEndpoint := [
  ⟨3166466,3484582⟩,
  ⟨3166425,3484547⟩,
  ⟨3166385,3484511⟩,
  ⟨3166344,3484476⟩,
  ⟨3166304,3484441⟩,
  ⟨3166263,3484405⟩,
  ⟨3166222,3484370⟩,
  ⟨3166182,3484335⟩,
  ⟨3166141,3484300⟩,
  ⟨3166100,3484264⟩,
  ⟨3166060,3484229⟩,
  ⟨3166019,3484194⟩,
  ⟨3165979,3484159⟩,
  ⟨3165938,3484123⟩,
  ⟨3165897,3484088⟩,
  ⟨3165857,3484053⟩,
  ⟨3165816,3484018⟩,
  ⟨3165776,3483982⟩,
  ⟨3165735,3483947⟩,
  ⟨3165694,3483912⟩,
  ⟨3165654,3483877⟩,
  ⟨3165613,3483841⟩,
  ⟨3165573,3483806⟩,
  ⟨3165532,3483771⟩,
  ⟨3165491,3483736⟩,
  ⟨3165451,3483700⟩,
  ⟨3165410,3483665⟩,
  ⟨3165370,3483630⟩,
  ⟨3165329,3483595⟩,
  ⟨3165289,3483559⟩,
  ⟨3165248,3483524⟩,
  ⟨3165207,3483489⟩
]

theorem screenA165100Block15168_15200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15168 screenA165100Boundary15200 screenA165100Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15168 screenA165100Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15200_15232 : List CellEndpoint := [
  ⟨3165167,3483454⟩,
  ⟨3165126,3483419⟩,
  ⟨3165086,3483383⟩,
  ⟨3165045,3483348⟩,
  ⟨3165005,3483313⟩,
  ⟨3164964,3483278⟩,
  ⟨3164923,3483242⟩,
  ⟨3164883,3483207⟩,
  ⟨3164842,3483172⟩,
  ⟨3164802,3483137⟩,
  ⟨3164761,3483102⟩,
  ⟨3164721,3483066⟩,
  ⟨3164680,3483031⟩,
  ⟨3164640,3482996⟩,
  ⟨3164599,3482961⟩,
  ⟨3164558,3482926⟩,
  ⟨3164518,3482890⟩,
  ⟨3164477,3482855⟩,
  ⟨3164437,3482820⟩,
  ⟨3164396,3482785⟩,
  ⟨3164356,3482750⟩,
  ⟨3164315,3482715⟩,
  ⟨3164275,3482679⟩,
  ⟨3164234,3482644⟩,
  ⟨3164194,3482609⟩,
  ⟨3164153,3482574⟩,
  ⟨3164113,3482539⟩,
  ⟨3164072,3482504⟩,
  ⟨3164032,3482468⟩,
  ⟨3163991,3482433⟩,
  ⟨3163951,3482398⟩,
  ⟨3163910,3482363⟩
]

theorem screenA165100Block15200_15232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15200 screenA165100Boundary15232 screenA165100Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15200 screenA165100Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15232_15264 : List CellEndpoint := [
  ⟨3163870,3482328⟩,
  ⟨3163829,3482293⟩,
  ⟨3163789,3482257⟩,
  ⟨3163748,3482222⟩,
  ⟨3163708,3482187⟩,
  ⟨3163667,3482152⟩,
  ⟨3163627,3482117⟩,
  ⟨3163586,3482082⟩,
  ⟨3163546,3482047⟩,
  ⟨3163505,3482011⟩,
  ⟨3163465,3481976⟩,
  ⟨3163424,3481941⟩,
  ⟨3163384,3481906⟩,
  ⟨3163343,3481871⟩,
  ⟨3163303,3481836⟩,
  ⟨3163262,3481801⟩,
  ⟨3163222,3481765⟩,
  ⟨3163181,3481730⟩,
  ⟨3163141,3481695⟩,
  ⟨3163100,3481660⟩,
  ⟨3163060,3481625⟩,
  ⟨3163019,3481590⟩,
  ⟨3162979,3481555⟩,
  ⟨3162938,3481520⟩,
  ⟨3162898,3481484⟩,
  ⟨3162857,3481449⟩,
  ⟨3162817,3481414⟩,
  ⟨3162777,3481379⟩,
  ⟨3162736,3481344⟩,
  ⟨3162696,3481309⟩,
  ⟨3162655,3481274⟩,
  ⟨3162615,3481239⟩
]

theorem screenA165100Block15232_15264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15232 screenA165100Boundary15264 screenA165100Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15232 screenA165100Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15264_15296 : List CellEndpoint := [
  ⟨3162574,3481204⟩,
  ⟨3162534,3481169⟩,
  ⟨3162493,3481134⟩,
  ⟨3162453,3481098⟩,
  ⟨3162413,3481063⟩,
  ⟨3162372,3481028⟩,
  ⟨3162332,3480993⟩,
  ⟨3162291,3480958⟩,
  ⟨3162251,3480923⟩,
  ⟨3162210,3480888⟩,
  ⟨3162170,3480853⟩,
  ⟨3162130,3480818⟩,
  ⟨3162089,3480783⟩,
  ⟨3162049,3480748⟩,
  ⟨3162008,3480713⟩,
  ⟨3161968,3480678⟩,
  ⟨3161927,3480642⟩,
  ⟨3161887,3480607⟩,
  ⟨3161847,3480572⟩,
  ⟨3161806,3480537⟩,
  ⟨3161766,3480502⟩,
  ⟨3161725,3480467⟩,
  ⟨3161685,3480432⟩,
  ⟨3161645,3480397⟩,
  ⟨3161604,3480362⟩,
  ⟨3161564,3480327⟩,
  ⟨3161523,3480292⟩,
  ⟨3161483,3480257⟩,
  ⟨3161443,3480222⟩,
  ⟨3161402,3480187⟩,
  ⟨3161362,3480152⟩,
  ⟨3161321,3480117⟩
]

theorem screenA165100Block15264_15296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15264 screenA165100Boundary15296 screenA165100Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15264 screenA165100Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15296_15328 : List CellEndpoint := [
  ⟨3161281,3480082⟩,
  ⟨3161241,3480047⟩,
  ⟨3161200,3480012⟩,
  ⟨3161160,3479977⟩,
  ⟨3161119,3479942⟩,
  ⟨3161079,3479907⟩,
  ⟨3161039,3479872⟩,
  ⟨3160998,3479837⟩,
  ⟨3160958,3479802⟩,
  ⟨3160918,3479767⟩,
  ⟨3160877,3479732⟩,
  ⟨3160837,3479697⟩,
  ⟨3160797,3479661⟩,
  ⟨3160756,3479626⟩,
  ⟨3160716,3479591⟩,
  ⟨3160675,3479556⟩,
  ⟨3160635,3479521⟩,
  ⟨3160595,3479486⟩,
  ⟨3160554,3479451⟩,
  ⟨3160514,3479417⟩,
  ⟨3160474,3479382⟩,
  ⟨3160433,3479347⟩,
  ⟨3160393,3479312⟩,
  ⟨3160353,3479277⟩,
  ⟨3160312,3479242⟩,
  ⟨3160272,3479207⟩,
  ⟨3160232,3479172⟩,
  ⟨3160191,3479137⟩,
  ⟨3160151,3479102⟩,
  ⟨3160111,3479067⟩,
  ⟨3160070,3479032⟩,
  ⟨3160030,3478997⟩
]

theorem screenA165100Block15296_15328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15296 screenA165100Boundary15328 screenA165100Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15296 screenA165100Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15328_15360 : List CellEndpoint := [
  ⟨3159990,3478962⟩,
  ⟨3159949,3478927⟩,
  ⟨3159909,3478892⟩,
  ⟨3159869,3478857⟩,
  ⟨3159828,3478822⟩,
  ⟨3159788,3478787⟩,
  ⟨3159748,3478752⟩,
  ⟨3159707,3478717⟩,
  ⟨3159667,3478682⟩,
  ⟨3159627,3478647⟩,
  ⟨3159587,3478612⟩,
  ⟨3159546,3478577⟩,
  ⟨3159506,3478542⟩,
  ⟨3159466,3478507⟩,
  ⟨3159425,3478472⟩,
  ⟨3159385,3478437⟩,
  ⟨3159345,3478403⟩,
  ⟨3159304,3478368⟩,
  ⟨3159264,3478333⟩,
  ⟨3159224,3478298⟩,
  ⟨3159184,3478263⟩,
  ⟨3159143,3478228⟩,
  ⟨3159103,3478193⟩,
  ⟨3159063,3478158⟩,
  ⟨3159023,3478123⟩,
  ⟨3158982,3478088⟩,
  ⟨3158942,3478053⟩,
  ⟨3158902,3478018⟩,
  ⟨3158861,3477983⟩,
  ⟨3158821,3477949⟩,
  ⟨3158781,3477914⟩,
  ⟨3158741,3477879⟩
]

theorem screenA165100Block15328_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15328 screenA165100Boundary15360 screenA165100Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15328 screenA165100Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14848_14912 : List CellEndpoint := screenA165100Rows14848_14880++screenA165100Rows14880_14912
theorem screenA165100Block14848_14912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14848 screenA165100Boundary14912 screenA165100Rows14848_14912 :=
  screenA165100Block14848_14880.append screenA165100Block14880_14912

def screenA165100Rows14912_14976 : List CellEndpoint := screenA165100Rows14912_14944++screenA165100Rows14944_14976
theorem screenA165100Block14912_14976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14912 screenA165100Boundary14976 screenA165100Rows14912_14976 :=
  screenA165100Block14912_14944.append screenA165100Block14944_14976

def screenA165100Rows14848_14976 : List CellEndpoint := screenA165100Rows14848_14912++screenA165100Rows14912_14976
theorem screenA165100Block14848_14976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14848 screenA165100Boundary14976 screenA165100Rows14848_14976 :=
  screenA165100Block14848_14912.append screenA165100Block14912_14976

def screenA165100Rows14976_15040 : List CellEndpoint := screenA165100Rows14976_15008++screenA165100Rows15008_15040
theorem screenA165100Block14976_15040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14976 screenA165100Boundary15040 screenA165100Rows14976_15040 :=
  screenA165100Block14976_15008.append screenA165100Block15008_15040

def screenA165100Rows15040_15104 : List CellEndpoint := screenA165100Rows15040_15072++screenA165100Rows15072_15104
theorem screenA165100Block15040_15104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15040 screenA165100Boundary15104 screenA165100Rows15040_15104 :=
  screenA165100Block15040_15072.append screenA165100Block15072_15104

def screenA165100Rows14976_15104 : List CellEndpoint := screenA165100Rows14976_15040++screenA165100Rows15040_15104
theorem screenA165100Block14976_15104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14976 screenA165100Boundary15104 screenA165100Rows14976_15104 :=
  screenA165100Block14976_15040.append screenA165100Block15040_15104

def screenA165100Rows14848_15104 : List CellEndpoint := screenA165100Rows14848_14976++screenA165100Rows14976_15104
theorem screenA165100Block14848_15104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14848 screenA165100Boundary15104 screenA165100Rows14848_15104 :=
  screenA165100Block14848_14976.append screenA165100Block14976_15104

def screenA165100Rows15104_15168 : List CellEndpoint := screenA165100Rows15104_15136++screenA165100Rows15136_15168
theorem screenA165100Block15104_15168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15104 screenA165100Boundary15168 screenA165100Rows15104_15168 :=
  screenA165100Block15104_15136.append screenA165100Block15136_15168

def screenA165100Rows15168_15232 : List CellEndpoint := screenA165100Rows15168_15200++screenA165100Rows15200_15232
theorem screenA165100Block15168_15232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15168 screenA165100Boundary15232 screenA165100Rows15168_15232 :=
  screenA165100Block15168_15200.append screenA165100Block15200_15232

def screenA165100Rows15104_15232 : List CellEndpoint := screenA165100Rows15104_15168++screenA165100Rows15168_15232
theorem screenA165100Block15104_15232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15104 screenA165100Boundary15232 screenA165100Rows15104_15232 :=
  screenA165100Block15104_15168.append screenA165100Block15168_15232

def screenA165100Rows15232_15296 : List CellEndpoint := screenA165100Rows15232_15264++screenA165100Rows15264_15296
theorem screenA165100Block15232_15296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15232 screenA165100Boundary15296 screenA165100Rows15232_15296 :=
  screenA165100Block15232_15264.append screenA165100Block15264_15296

def screenA165100Rows15296_15360 : List CellEndpoint := screenA165100Rows15296_15328++screenA165100Rows15328_15360
theorem screenA165100Block15296_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15296 screenA165100Boundary15360 screenA165100Rows15296_15360 :=
  screenA165100Block15296_15328.append screenA165100Block15328_15360

def screenA165100Rows15232_15360 : List CellEndpoint := screenA165100Rows15232_15296++screenA165100Rows15296_15360
theorem screenA165100Block15232_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15232 screenA165100Boundary15360 screenA165100Rows15232_15360 :=
  screenA165100Block15232_15296.append screenA165100Block15296_15360

def screenA165100Rows15104_15360 : List CellEndpoint := screenA165100Rows15104_15232++screenA165100Rows15232_15360
theorem screenA165100Block15104_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15104 screenA165100Boundary15360 screenA165100Rows15104_15360 :=
  screenA165100Block15104_15232.append screenA165100Block15232_15360

def screenA165100Rows14848_15360 : List CellEndpoint := screenA165100Rows14848_15104++screenA165100Rows15104_15360
theorem screenA165100Block14848_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14848 screenA165100Boundary15360 screenA165100Rows14848_15360 :=
  screenA165100Block14848_15104.append screenA165100Block15104_15360

end V8.RealModel.ScreenGrid
