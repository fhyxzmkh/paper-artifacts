import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows12800_12832 : List CellEndpoint := [
  ⟨3147947,3463665⟩,
  ⟨3147899,3463623⟩,
  ⟨3147852,3463581⟩,
  ⟨3147804,3463539⟩,
  ⟨3147756,3463497⟩,
  ⟨3147708,3463455⟩,
  ⟨3147661,3463413⟩,
  ⟨3147613,3463371⟩,
  ⟨3147565,3463329⟩,
  ⟨3147517,3463287⟩,
  ⟨3147470,3463245⟩,
  ⟨3147422,3463203⟩,
  ⟨3147374,3463161⟩,
  ⟨3147327,3463119⟩,
  ⟨3147279,3463077⟩,
  ⟨3147231,3463035⟩,
  ⟨3147183,3462993⟩,
  ⟨3147136,3462951⟩,
  ⟨3147088,3462909⟩,
  ⟨3147040,3462867⟩,
  ⟨3146993,3462825⟩,
  ⟨3146945,3462783⟩,
  ⟨3146897,3462741⟩,
  ⟨3146849,3462699⟩,
  ⟨3146802,3462657⟩,
  ⟨3146754,3462615⟩,
  ⟨3146706,3462573⟩,
  ⟨3146659,3462531⟩,
  ⟨3146611,3462489⟩,
  ⟨3146563,3462448⟩,
  ⟨3146516,3462406⟩,
  ⟨3146468,3462364⟩
]

theorem screenA111900Block12800_12832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12800 screenA111900Boundary12832 screenA111900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12800 screenA111900Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12832_12864 : List CellEndpoint := [
  ⟨3146420,3462322⟩,
  ⟨3146373,3462280⟩,
  ⟨3146325,3462238⟩,
  ⟨3146277,3462196⟩,
  ⟨3146230,3462154⟩,
  ⟨3146182,3462112⟩,
  ⟨3146134,3462070⟩,
  ⟨3146087,3462028⟩,
  ⟨3146039,3461986⟩,
  ⟨3145991,3461944⟩,
  ⟨3145944,3461902⟩,
  ⟨3145896,3461860⟩,
  ⟨3145848,3461819⟩,
  ⟨3145801,3461777⟩,
  ⟨3145753,3461735⟩,
  ⟨3145705,3461693⟩,
  ⟨3145658,3461651⟩,
  ⟨3145610,3461609⟩,
  ⟨3145563,3461567⟩,
  ⟨3145515,3461525⟩,
  ⟨3145467,3461483⟩,
  ⟨3145420,3461441⟩,
  ⟨3145372,3461400⟩,
  ⟨3145324,3461358⟩,
  ⟨3145277,3461316⟩,
  ⟨3145229,3461274⟩,
  ⟨3145182,3461232⟩,
  ⟨3145134,3461190⟩,
  ⟨3145086,3461148⟩,
  ⟨3145039,3461106⟩,
  ⟨3144991,3461065⟩,
  ⟨3144944,3461023⟩
]

theorem screenA111900Block12832_12864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12832 screenA111900Boundary12864 screenA111900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12832 screenA111900Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12864_12896 : List CellEndpoint := [
  ⟨3144896,3460981⟩,
  ⟨3144848,3460939⟩,
  ⟨3144801,3460897⟩,
  ⟨3144753,3460855⟩,
  ⟨3144706,3460813⟩,
  ⟨3144658,3460772⟩,
  ⟨3144611,3460730⟩,
  ⟨3144563,3460688⟩,
  ⟨3144515,3460646⟩,
  ⟨3144468,3460604⟩,
  ⟨3144420,3460562⟩,
  ⟨3144373,3460521⟩,
  ⟨3144325,3460479⟩,
  ⟨3144278,3460437⟩,
  ⟨3144230,3460395⟩,
  ⟨3144183,3460353⟩,
  ⟨3144135,3460312⟩,
  ⟨3144088,3460270⟩,
  ⟨3144040,3460228⟩,
  ⟨3143992,3460186⟩,
  ⟨3143945,3460144⟩,
  ⟨3143897,3460103⟩,
  ⟨3143850,3460061⟩,
  ⟨3143802,3460019⟩,
  ⟨3143755,3459977⟩,
  ⟨3143707,3459935⟩,
  ⟨3143660,3459894⟩,
  ⟨3143612,3459852⟩,
  ⟨3143565,3459810⟩,
  ⟨3143517,3459768⟩,
  ⟨3143470,3459727⟩,
  ⟨3143422,3459685⟩
]

theorem screenA111900Block12864_12896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12864 screenA111900Boundary12896 screenA111900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12864 screenA111900Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12896_12928 : List CellEndpoint := [
  ⟨3143375,3459643⟩,
  ⟨3143327,3459601⟩,
  ⟨3143280,3459559⟩,
  ⟨3143232,3459518⟩,
  ⟨3143185,3459476⟩,
  ⟨3143137,3459434⟩,
  ⟨3143090,3459392⟩,
  ⟨3143042,3459351⟩,
  ⟨3142995,3459309⟩,
  ⟨3142947,3459267⟩,
  ⟨3142900,3459225⟩,
  ⟨3142853,3459184⟩,
  ⟨3142805,3459142⟩,
  ⟨3142758,3459100⟩,
  ⟨3142710,3459059⟩,
  ⟨3142663,3459017⟩,
  ⟨3142615,3458975⟩,
  ⟨3142568,3458933⟩,
  ⟨3142520,3458892⟩,
  ⟨3142473,3458850⟩,
  ⟨3142425,3458808⟩,
  ⟨3142378,3458767⟩,
  ⟨3142331,3458725⟩,
  ⟨3142283,3458683⟩,
  ⟨3142236,3458641⟩,
  ⟨3142188,3458600⟩,
  ⟨3142141,3458558⟩,
  ⟨3142093,3458516⟩,
  ⟨3142046,3458475⟩,
  ⟨3141999,3458433⟩,
  ⟨3141951,3458391⟩,
  ⟨3141904,3458350⟩
]

theorem screenA111900Block12896_12928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12896 screenA111900Boundary12928 screenA111900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12896 screenA111900Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12928_12960 : List CellEndpoint := [
  ⟨3141856,3458308⟩,
  ⟨3141809,3458266⟩,
  ⟨3141761,3458225⟩,
  ⟨3141714,3458183⟩,
  ⟨3141667,3458141⟩,
  ⟨3141619,3458100⟩,
  ⟨3141572,3458058⟩,
  ⟨3141524,3458016⟩,
  ⟨3141477,3457975⟩,
  ⟨3141430,3457933⟩,
  ⟨3141382,3457891⟩,
  ⟨3141335,3457850⟩,
  ⟨3141288,3457808⟩,
  ⟨3141240,3457766⟩,
  ⟨3141193,3457725⟩,
  ⟨3141145,3457683⟩,
  ⟨3141098,3457641⟩,
  ⟨3141051,3457600⟩,
  ⟨3141003,3457558⟩,
  ⟨3140956,3457517⟩,
  ⟨3140909,3457475⟩,
  ⟨3140861,3457433⟩,
  ⟨3140814,3457392⟩,
  ⟨3140766,3457350⟩,
  ⟨3140719,3457309⟩,
  ⟨3140672,3457267⟩,
  ⟨3140624,3457225⟩,
  ⟨3140577,3457184⟩,
  ⟨3140530,3457142⟩,
  ⟨3140482,3457101⟩,
  ⟨3140435,3457059⟩,
  ⟨3140388,3457017⟩
]

theorem screenA111900Block12928_12960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12928 screenA111900Boundary12960 screenA111900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12928 screenA111900Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12960_12992 : List CellEndpoint := [
  ⟨3140340,3456976⟩,
  ⟨3140293,3456934⟩,
  ⟨3140246,3456893⟩,
  ⟨3140198,3456851⟩,
  ⟨3140151,3456809⟩,
  ⟨3140104,3456768⟩,
  ⟨3140056,3456726⟩,
  ⟨3140009,3456685⟩,
  ⟨3139962,3456643⟩,
  ⟨3139914,3456602⟩,
  ⟨3139867,3456560⟩,
  ⟨3139820,3456518⟩,
  ⟨3139773,3456477⟩,
  ⟨3139725,3456435⟩,
  ⟨3139678,3456394⟩,
  ⟨3139631,3456352⟩,
  ⟨3139583,3456311⟩,
  ⟨3139536,3456269⟩,
  ⟨3139489,3456228⟩,
  ⟨3139442,3456186⟩,
  ⟨3139394,3456145⟩,
  ⟨3139347,3456103⟩,
  ⟨3139300,3456062⟩,
  ⟨3139252,3456020⟩,
  ⟨3139205,3455978⟩,
  ⟨3139158,3455937⟩,
  ⟨3139111,3455895⟩,
  ⟨3139063,3455854⟩,
  ⟨3139016,3455812⟩,
  ⟨3138969,3455771⟩,
  ⟨3138922,3455729⟩,
  ⟨3138874,3455688⟩
]

theorem screenA111900Block12960_12992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12960 screenA111900Boundary12992 screenA111900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12960 screenA111900Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12992_13024 : List CellEndpoint := [
  ⟨3138827,3455646⟩,
  ⟨3138780,3455605⟩,
  ⟨3138733,3455563⟩,
  ⟨3138685,3455522⟩,
  ⟨3138638,3455480⟩,
  ⟨3138591,3455439⟩,
  ⟨3138544,3455397⟩,
  ⟨3138497,3455356⟩,
  ⟨3138449,3455315⟩,
  ⟨3138402,3455273⟩,
  ⟨3138355,3455232⟩,
  ⟨3138308,3455190⟩,
  ⟨3138260,3455149⟩,
  ⟨3138213,3455107⟩,
  ⟨3138166,3455066⟩,
  ⟨3138119,3455024⟩,
  ⟨3138072,3454983⟩,
  ⟨3138024,3454941⟩,
  ⟨3137977,3454900⟩,
  ⟨3137930,3454858⟩,
  ⟨3137883,3454817⟩,
  ⟨3137836,3454776⟩,
  ⟨3137789,3454734⟩,
  ⟨3137741,3454693⟩,
  ⟨3137694,3454651⟩,
  ⟨3137647,3454610⟩,
  ⟨3137600,3454568⟩,
  ⟨3137553,3454527⟩,
  ⟨3137505,3454486⟩,
  ⟨3137458,3454444⟩,
  ⟨3137411,3454403⟩,
  ⟨3137364,3454361⟩
]

theorem screenA111900Block12992_13024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12992 screenA111900Boundary13024 screenA111900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12992 screenA111900Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13024_13056 : List CellEndpoint := [
  ⟨3137317,3454320⟩,
  ⟨3137270,3454278⟩,
  ⟨3137222,3454237⟩,
  ⟨3137175,3454196⟩,
  ⟨3137128,3454154⟩,
  ⟨3137081,3454113⟩,
  ⟨3137034,3454071⟩,
  ⟨3136987,3454030⟩,
  ⟨3136940,3453989⟩,
  ⟨3136893,3453947⟩,
  ⟨3136845,3453906⟩,
  ⟨3136798,3453865⟩,
  ⟨3136751,3453823⟩,
  ⟨3136704,3453782⟩,
  ⟨3136657,3453740⟩,
  ⟨3136610,3453699⟩,
  ⟨3136563,3453658⟩,
  ⟨3136516,3453616⟩,
  ⟨3136468,3453575⟩,
  ⟨3136421,3453534⟩,
  ⟨3136374,3453492⟩,
  ⟨3136327,3453451⟩,
  ⟨3136280,3453410⟩,
  ⟨3136233,3453368⟩,
  ⟨3136186,3453327⟩,
  ⟨3136139,3453285⟩,
  ⟨3136092,3453244⟩,
  ⟨3136045,3453203⟩,
  ⟨3135998,3453161⟩,
  ⟨3135950,3453120⟩,
  ⟨3135903,3453079⟩,
  ⟨3135856,3453037⟩
]

theorem screenA111900Block13024_13056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13024 screenA111900Boundary13056 screenA111900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13024 screenA111900Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13056_13088 : List CellEndpoint := [
  ⟨3135809,3452996⟩,
  ⟨3135762,3452955⟩,
  ⟨3135715,3452914⟩,
  ⟨3135668,3452872⟩,
  ⟨3135621,3452831⟩,
  ⟨3135574,3452790⟩,
  ⟨3135527,3452748⟩,
  ⟨3135480,3452707⟩,
  ⟨3135433,3452666⟩,
  ⟨3135386,3452624⟩,
  ⟨3135339,3452583⟩,
  ⟨3135292,3452542⟩,
  ⟨3135245,3452500⟩,
  ⟨3135198,3452459⟩,
  ⟨3135151,3452418⟩,
  ⟨3135103,3452377⟩,
  ⟨3135056,3452335⟩,
  ⟨3135009,3452294⟩,
  ⟨3134962,3452253⟩,
  ⟨3134915,3452212⟩,
  ⟨3134868,3452170⟩,
  ⟨3134821,3452129⟩,
  ⟨3134774,3452088⟩,
  ⟨3134727,3452046⟩,
  ⟨3134680,3452005⟩,
  ⟨3134633,3451964⟩,
  ⟨3134586,3451923⟩,
  ⟨3134539,3451881⟩,
  ⟨3134492,3451840⟩,
  ⟨3134445,3451799⟩,
  ⟨3134398,3451758⟩,
  ⟨3134351,3451716⟩
]

theorem screenA111900Block13056_13088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13056 screenA111900Boundary13088 screenA111900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13056 screenA111900Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13088_13120 : List CellEndpoint := [
  ⟨3134304,3451675⟩,
  ⟨3134257,3451634⟩,
  ⟨3134210,3451593⟩,
  ⟨3134163,3451552⟩,
  ⟨3134116,3451510⟩,
  ⟨3134069,3451469⟩,
  ⟨3134022,3451428⟩,
  ⟨3133975,3451387⟩,
  ⟨3133928,3451345⟩,
  ⟨3133881,3451304⟩,
  ⟨3133834,3451263⟩,
  ⟨3133787,3451222⟩,
  ⟨3133741,3451181⟩,
  ⟨3133694,3451139⟩,
  ⟨3133647,3451098⟩,
  ⟨3133600,3451057⟩,
  ⟨3133553,3451016⟩,
  ⟨3133506,3450975⟩,
  ⟨3133459,3450933⟩,
  ⟨3133412,3450892⟩,
  ⟨3133365,3450851⟩,
  ⟨3133318,3450810⟩,
  ⟨3133271,3450769⟩,
  ⟨3133224,3450728⟩,
  ⟨3133177,3450686⟩,
  ⟨3133130,3450645⟩,
  ⟨3133083,3450604⟩,
  ⟨3133036,3450563⟩,
  ⟨3132989,3450522⟩,
  ⟨3132943,3450481⟩,
  ⟨3132896,3450439⟩,
  ⟨3132849,3450398⟩
]

theorem screenA111900Block13088_13120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13088 screenA111900Boundary13120 screenA111900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13088 screenA111900Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13120_13152 : List CellEndpoint := [
  ⟨3132802,3450357⟩,
  ⟨3132755,3450316⟩,
  ⟨3132708,3450275⟩,
  ⟨3132661,3450234⟩,
  ⟨3132614,3450193⟩,
  ⟨3132567,3450151⟩,
  ⟨3132520,3450110⟩,
  ⟨3132474,3450069⟩,
  ⟨3132427,3450028⟩,
  ⟨3132380,3449987⟩,
  ⟨3132333,3449946⟩,
  ⟨3132286,3449905⟩,
  ⟨3132239,3449863⟩,
  ⟨3132192,3449822⟩,
  ⟨3132145,3449781⟩,
  ⟨3132098,3449740⟩,
  ⟨3132052,3449699⟩,
  ⟨3132005,3449658⟩,
  ⟨3131958,3449617⟩,
  ⟨3131911,3449576⟩,
  ⟨3131864,3449535⟩,
  ⟨3131817,3449494⟩,
  ⟨3131770,3449452⟩,
  ⟨3131724,3449411⟩,
  ⟨3131677,3449370⟩,
  ⟨3131630,3449329⟩,
  ⟨3131583,3449288⟩,
  ⟨3131536,3449247⟩,
  ⟨3131489,3449206⟩,
  ⟨3131443,3449165⟩,
  ⟨3131396,3449124⟩,
  ⟨3131349,3449083⟩
]

theorem screenA111900Block13120_13152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13120 screenA111900Boundary13152 screenA111900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13120 screenA111900Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13152_13184 : List CellEndpoint := [
  ⟨3131302,3449042⟩,
  ⟨3131255,3449001⟩,
  ⟨3131208,3448960⟩,
  ⟨3131162,3448919⟩,
  ⟨3131115,3448877⟩,
  ⟨3131068,3448836⟩,
  ⟨3131021,3448795⟩,
  ⟨3130974,3448754⟩,
  ⟨3130928,3448713⟩,
  ⟨3130881,3448672⟩,
  ⟨3130834,3448631⟩,
  ⟨3130787,3448590⟩,
  ⟨3130740,3448549⟩,
  ⟨3130694,3448508⟩,
  ⟨3130647,3448467⟩,
  ⟨3130600,3448426⟩,
  ⟨3130553,3448385⟩,
  ⟨3130507,3448344⟩,
  ⟨3130460,3448303⟩,
  ⟨3130413,3448262⟩,
  ⟨3130366,3448221⟩,
  ⟨3130319,3448180⟩,
  ⟨3130273,3448139⟩,
  ⟨3130226,3448098⟩,
  ⟨3130179,3448057⟩,
  ⟨3130132,3448016⟩,
  ⟨3130086,3447975⟩,
  ⟨3130039,3447934⟩,
  ⟨3129992,3447893⟩,
  ⟨3129945,3447852⟩,
  ⟨3129899,3447811⟩,
  ⟨3129852,3447770⟩
]

theorem screenA111900Block13152_13184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13152 screenA111900Boundary13184 screenA111900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13152 screenA111900Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13184_13216 : List CellEndpoint := [
  ⟨3129805,3447729⟩,
  ⟨3129758,3447688⟩,
  ⟨3129712,3447647⟩,
  ⟨3129665,3447606⟩,
  ⟨3129618,3447565⟩,
  ⟨3129572,3447524⟩,
  ⟨3129525,3447483⟩,
  ⟨3129478,3447442⟩,
  ⟨3129431,3447401⟩,
  ⟨3129385,3447360⟩,
  ⟨3129338,3447319⟩,
  ⟨3129291,3447279⟩,
  ⟨3129245,3447238⟩,
  ⟨3129198,3447197⟩,
  ⟨3129151,3447156⟩,
  ⟨3129104,3447115⟩,
  ⟨3129058,3447074⟩,
  ⟨3129011,3447033⟩,
  ⟨3128964,3446992⟩,
  ⟨3128918,3446951⟩,
  ⟨3128871,3446910⟩,
  ⟨3128824,3446869⟩,
  ⟨3128778,3446828⟩,
  ⟨3128731,3446787⟩,
  ⟨3128684,3446746⟩,
  ⟨3128637,3446706⟩,
  ⟨3128591,3446665⟩,
  ⟨3128544,3446624⟩,
  ⟨3128497,3446583⟩,
  ⟨3128451,3446542⟩,
  ⟨3128404,3446501⟩,
  ⟨3128357,3446460⟩
]

theorem screenA111900Block13184_13216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13184 screenA111900Boundary13216 screenA111900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13184 screenA111900Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13216_13248 : List CellEndpoint := [
  ⟨3128311,3446419⟩,
  ⟨3128264,3446378⟩,
  ⟨3128217,3446337⟩,
  ⟨3128171,3446297⟩,
  ⟨3128124,3446256⟩,
  ⟨3128078,3446215⟩,
  ⟨3128031,3446174⟩,
  ⟨3127984,3446133⟩,
  ⟨3127938,3446092⟩,
  ⟨3127891,3446051⟩,
  ⟨3127844,3446010⟩,
  ⟨3127798,3445970⟩,
  ⟨3127751,3445929⟩,
  ⟨3127704,3445888⟩,
  ⟨3127658,3445847⟩,
  ⟨3127611,3445806⟩,
  ⟨3127565,3445765⟩,
  ⟨3127518,3445724⟩,
  ⟨3127471,3445684⟩,
  ⟨3127425,3445643⟩,
  ⟨3127378,3445602⟩,
  ⟨3127332,3445561⟩,
  ⟨3127285,3445520⟩,
  ⟨3127238,3445479⟩,
  ⟨3127192,3445439⟩,
  ⟨3127145,3445398⟩,
  ⟨3127099,3445357⟩,
  ⟨3127052,3445316⟩,
  ⟨3127005,3445275⟩,
  ⟨3126959,3445235⟩,
  ⟨3126912,3445194⟩,
  ⟨3126866,3445153⟩
]

theorem screenA111900Block13216_13248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13216 screenA111900Boundary13248 screenA111900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13216 screenA111900Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13248_13280 : List CellEndpoint := [
  ⟨3126819,3445112⟩,
  ⟨3126772,3445071⟩,
  ⟨3126726,3445030⟩,
  ⟨3126679,3444990⟩,
  ⟨3126633,3444949⟩,
  ⟨3126586,3444908⟩,
  ⟨3126540,3444867⟩,
  ⟨3126493,3444827⟩,
  ⟨3126447,3444786⟩,
  ⟨3126400,3444745⟩,
  ⟨3126353,3444704⟩,
  ⟨3126307,3444663⟩,
  ⟨3126260,3444623⟩,
  ⟨3126214,3444582⟩,
  ⟨3126167,3444541⟩,
  ⟨3126121,3444500⟩,
  ⟨3126074,3444460⟩,
  ⟨3126028,3444419⟩,
  ⟨3125981,3444378⟩,
  ⟨3125935,3444337⟩,
  ⟨3125888,3444297⟩,
  ⟨3125842,3444256⟩,
  ⟨3125795,3444215⟩,
  ⟨3125749,3444174⟩,
  ⟨3125702,3444134⟩,
  ⟨3125655,3444093⟩,
  ⟨3125609,3444052⟩,
  ⟨3125562,3444011⟩,
  ⟨3125516,3443971⟩,
  ⟨3125469,3443930⟩,
  ⟨3125423,3443889⟩,
  ⟨3125376,3443848⟩
]

theorem screenA111900Block13248_13280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13248 screenA111900Boundary13280 screenA111900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13248 screenA111900Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13280_13312 : List CellEndpoint := [
  ⟨3125330,3443808⟩,
  ⟨3125283,3443767⟩,
  ⟨3125237,3443726⟩,
  ⟨3125190,3443686⟩,
  ⟨3125144,3443645⟩,
  ⟨3125097,3443604⟩,
  ⟨3125051,3443563⟩,
  ⟨3125005,3443523⟩,
  ⟨3124958,3443482⟩,
  ⟨3124912,3443441⟩,
  ⟨3124865,3443401⟩,
  ⟨3124819,3443360⟩,
  ⟨3124772,3443319⟩,
  ⟨3124726,3443279⟩,
  ⟨3124679,3443238⟩,
  ⟨3124633,3443197⟩,
  ⟨3124586,3443156⟩,
  ⟨3124540,3443116⟩,
  ⟨3124493,3443075⟩,
  ⟨3124447,3443034⟩,
  ⟨3124401,3442994⟩,
  ⟨3124354,3442953⟩,
  ⟨3124308,3442912⟩,
  ⟨3124261,3442872⟩,
  ⟨3124215,3442831⟩,
  ⟨3124168,3442790⟩,
  ⟨3124122,3442750⟩,
  ⟨3124076,3442709⟩,
  ⟨3124029,3442669⟩,
  ⟨3123983,3442628⟩,
  ⟨3123936,3442587⟩,
  ⟨3123890,3442547⟩
]

theorem screenA111900Block13280_13312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13280 screenA111900Boundary13312 screenA111900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13280 screenA111900Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12800_12864 : List CellEndpoint := screenA111900Rows12800_12832++screenA111900Rows12832_12864
theorem screenA111900Block12800_12864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12800 screenA111900Boundary12864 screenA111900Rows12800_12864 :=
  screenA111900Block12800_12832.append screenA111900Block12832_12864

def screenA111900Rows12864_12928 : List CellEndpoint := screenA111900Rows12864_12896++screenA111900Rows12896_12928
theorem screenA111900Block12864_12928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12864 screenA111900Boundary12928 screenA111900Rows12864_12928 :=
  screenA111900Block12864_12896.append screenA111900Block12896_12928

def screenA111900Rows12800_12928 : List CellEndpoint := screenA111900Rows12800_12864++screenA111900Rows12864_12928
theorem screenA111900Block12800_12928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12800 screenA111900Boundary12928 screenA111900Rows12800_12928 :=
  screenA111900Block12800_12864.append screenA111900Block12864_12928

def screenA111900Rows12928_12992 : List CellEndpoint := screenA111900Rows12928_12960++screenA111900Rows12960_12992
theorem screenA111900Block12928_12992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12928 screenA111900Boundary12992 screenA111900Rows12928_12992 :=
  screenA111900Block12928_12960.append screenA111900Block12960_12992

def screenA111900Rows12992_13056 : List CellEndpoint := screenA111900Rows12992_13024++screenA111900Rows13024_13056
theorem screenA111900Block12992_13056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12992 screenA111900Boundary13056 screenA111900Rows12992_13056 :=
  screenA111900Block12992_13024.append screenA111900Block13024_13056

def screenA111900Rows12928_13056 : List CellEndpoint := screenA111900Rows12928_12992++screenA111900Rows12992_13056
theorem screenA111900Block12928_13056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12928 screenA111900Boundary13056 screenA111900Rows12928_13056 :=
  screenA111900Block12928_12992.append screenA111900Block12992_13056

def screenA111900Rows12800_13056 : List CellEndpoint := screenA111900Rows12800_12928++screenA111900Rows12928_13056
theorem screenA111900Block12800_13056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12800 screenA111900Boundary13056 screenA111900Rows12800_13056 :=
  screenA111900Block12800_12928.append screenA111900Block12928_13056

def screenA111900Rows13056_13120 : List CellEndpoint := screenA111900Rows13056_13088++screenA111900Rows13088_13120
theorem screenA111900Block13056_13120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13056 screenA111900Boundary13120 screenA111900Rows13056_13120 :=
  screenA111900Block13056_13088.append screenA111900Block13088_13120

def screenA111900Rows13120_13184 : List CellEndpoint := screenA111900Rows13120_13152++screenA111900Rows13152_13184
theorem screenA111900Block13120_13184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13120 screenA111900Boundary13184 screenA111900Rows13120_13184 :=
  screenA111900Block13120_13152.append screenA111900Block13152_13184

def screenA111900Rows13056_13184 : List CellEndpoint := screenA111900Rows13056_13120++screenA111900Rows13120_13184
theorem screenA111900Block13056_13184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13056 screenA111900Boundary13184 screenA111900Rows13056_13184 :=
  screenA111900Block13056_13120.append screenA111900Block13120_13184

def screenA111900Rows13184_13248 : List CellEndpoint := screenA111900Rows13184_13216++screenA111900Rows13216_13248
theorem screenA111900Block13184_13248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13184 screenA111900Boundary13248 screenA111900Rows13184_13248 :=
  screenA111900Block13184_13216.append screenA111900Block13216_13248

def screenA111900Rows13248_13312 : List CellEndpoint := screenA111900Rows13248_13280++screenA111900Rows13280_13312
theorem screenA111900Block13248_13312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13248 screenA111900Boundary13312 screenA111900Rows13248_13312 :=
  screenA111900Block13248_13280.append screenA111900Block13280_13312

def screenA111900Rows13184_13312 : List CellEndpoint := screenA111900Rows13184_13248++screenA111900Rows13248_13312
theorem screenA111900Block13184_13312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13184 screenA111900Boundary13312 screenA111900Rows13184_13312 :=
  screenA111900Block13184_13248.append screenA111900Block13248_13312

def screenA111900Rows13056_13312 : List CellEndpoint := screenA111900Rows13056_13184++screenA111900Rows13184_13312
theorem screenA111900Block13056_13312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13056 screenA111900Boundary13312 screenA111900Rows13056_13312 :=
  screenA111900Block13056_13184.append screenA111900Block13184_13312

def screenA111900Rows12800_13312 : List CellEndpoint := screenA111900Rows12800_13056++screenA111900Rows13056_13312
theorem screenA111900Block12800_13312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12800 screenA111900Boundary13312 screenA111900Rows12800_13312 :=
  screenA111900Block12800_13056.append screenA111900Block13056_13312

end V8.RealModel.ScreenGrid
