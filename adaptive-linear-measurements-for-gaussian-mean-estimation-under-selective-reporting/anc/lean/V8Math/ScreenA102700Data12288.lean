import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows12288_12320 : List CellEndpoint := [
  ⟨3145969,3461926⟩,
  ⟨3145919,3461882⟩,
  ⟨3145869,3461839⟩,
  ⟨3145819,3461795⟩,
  ⟨3145769,3461751⟩,
  ⟨3145720,3461707⟩,
  ⟨3145670,3461663⟩,
  ⟨3145620,3461620⟩,
  ⟨3145570,3461576⟩,
  ⟨3145521,3461532⟩,
  ⟨3145471,3461488⟩,
  ⟨3145421,3461445⟩,
  ⟨3145371,3461401⟩,
  ⟨3145321,3461357⟩,
  ⟨3145272,3461313⟩,
  ⟨3145222,3461269⟩,
  ⟨3145172,3461226⟩,
  ⟨3145122,3461182⟩,
  ⟨3145073,3461138⟩,
  ⟨3145023,3461094⟩,
  ⟨3144973,3461051⟩,
  ⟨3144924,3461007⟩,
  ⟨3144874,3460963⟩,
  ⟨3144824,3460919⟩,
  ⟨3144774,3460876⟩,
  ⟨3144725,3460832⟩,
  ⟨3144675,3460788⟩,
  ⟨3144625,3460745⟩,
  ⟨3144576,3460701⟩,
  ⟨3144526,3460657⟩,
  ⟨3144476,3460613⟩,
  ⟨3144426,3460570⟩
]

theorem screenA102700Block12288_12320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12288 screenA102700Boundary12320 screenA102700Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12288 screenA102700Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12320_12352 : List CellEndpoint := [
  ⟨3144377,3460526⟩,
  ⟨3144327,3460482⟩,
  ⟨3144277,3460439⟩,
  ⟨3144228,3460395⟩,
  ⟨3144178,3460351⟩,
  ⟨3144128,3460307⟩,
  ⟨3144079,3460264⟩,
  ⟨3144029,3460220⟩,
  ⟨3143979,3460176⟩,
  ⟨3143930,3460133⟩,
  ⟨3143880,3460089⟩,
  ⟨3143830,3460045⟩,
  ⟨3143781,3460002⟩,
  ⟨3143731,3459958⟩,
  ⟨3143681,3459914⟩,
  ⟨3143632,3459871⟩,
  ⟨3143582,3459827⟩,
  ⟨3143532,3459783⟩,
  ⟨3143483,3459740⟩,
  ⟨3143433,3459696⟩,
  ⟨3143383,3459652⟩,
  ⟨3143334,3459609⟩,
  ⟨3143284,3459565⟩,
  ⟨3143235,3459522⟩,
  ⟨3143185,3459478⟩,
  ⟨3143135,3459434⟩,
  ⟨3143086,3459391⟩,
  ⟨3143036,3459347⟩,
  ⟨3142986,3459303⟩,
  ⟨3142937,3459260⟩,
  ⟨3142887,3459216⟩,
  ⟨3142838,3459173⟩
]

theorem screenA102700Block12320_12352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12320 screenA102700Boundary12352 screenA102700Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12320 screenA102700Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12352_12384 : List CellEndpoint := [
  ⟨3142788,3459129⟩,
  ⟨3142738,3459085⟩,
  ⟨3142689,3459042⟩,
  ⟨3142639,3458998⟩,
  ⟨3142590,3458954⟩,
  ⟨3142540,3458911⟩,
  ⟨3142490,3458867⟩,
  ⟨3142441,3458824⟩,
  ⟨3142391,3458780⟩,
  ⟨3142342,3458737⟩,
  ⟨3142292,3458693⟩,
  ⟨3142243,3458649⟩,
  ⟨3142193,3458606⟩,
  ⟨3142143,3458562⟩,
  ⟨3142094,3458519⟩,
  ⟨3142044,3458475⟩,
  ⟨3141995,3458432⟩,
  ⟨3141945,3458388⟩,
  ⟨3141896,3458344⟩,
  ⟨3141846,3458301⟩,
  ⟨3141797,3458257⟩,
  ⟨3141747,3458214⟩,
  ⟨3141697,3458170⟩,
  ⟨3141648,3458127⟩,
  ⟨3141598,3458083⟩,
  ⟨3141549,3458040⟩,
  ⟨3141499,3457996⟩,
  ⟨3141450,3457953⟩,
  ⟨3141400,3457909⟩,
  ⟨3141351,3457865⟩,
  ⟨3141301,3457822⟩,
  ⟨3141252,3457778⟩
]

theorem screenA102700Block12352_12384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12352 screenA102700Boundary12384 screenA102700Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12352 screenA102700Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12384_12416 : List CellEndpoint := [
  ⟨3141202,3457735⟩,
  ⟨3141153,3457691⟩,
  ⟨3141103,3457648⟩,
  ⟨3141054,3457604⟩,
  ⟨3141004,3457561⟩,
  ⟨3140955,3457517⟩,
  ⟨3140905,3457474⟩,
  ⟨3140856,3457430⟩,
  ⟨3140806,3457387⟩,
  ⟨3140757,3457343⟩,
  ⟨3140707,3457300⟩,
  ⟨3140658,3457256⟩,
  ⟨3140608,3457213⟩,
  ⟨3140559,3457170⟩,
  ⟨3140509,3457126⟩,
  ⟨3140460,3457083⟩,
  ⟨3140410,3457039⟩,
  ⟨3140361,3456996⟩,
  ⟨3140311,3456952⟩,
  ⟨3140262,3456909⟩,
  ⟨3140213,3456865⟩,
  ⟨3140163,3456822⟩,
  ⟨3140114,3456778⟩,
  ⟨3140064,3456735⟩,
  ⟨3140015,3456692⟩,
  ⟨3139965,3456648⟩,
  ⟨3139916,3456605⟩,
  ⟨3139866,3456561⟩,
  ⟨3139817,3456518⟩,
  ⟨3139768,3456474⟩,
  ⟨3139718,3456431⟩,
  ⟨3139669,3456388⟩
]

theorem screenA102700Block12384_12416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12384 screenA102700Boundary12416 screenA102700Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12384 screenA102700Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12416_12448 : List CellEndpoint := [
  ⟨3139619,3456344⟩,
  ⟨3139570,3456301⟩,
  ⟨3139520,3456257⟩,
  ⟨3139471,3456214⟩,
  ⟨3139422,3456170⟩,
  ⟨3139372,3456127⟩,
  ⟨3139323,3456084⟩,
  ⟨3139273,3456040⟩,
  ⟨3139224,3455997⟩,
  ⟨3139175,3455953⟩,
  ⟨3139125,3455910⟩,
  ⟨3139076,3455867⟩,
  ⟨3139026,3455823⟩,
  ⟨3138977,3455780⟩,
  ⟨3138928,3455737⟩,
  ⟨3138878,3455693⟩,
  ⟨3138829,3455650⟩,
  ⟨3138780,3455606⟩,
  ⟨3138730,3455563⟩,
  ⟨3138681,3455520⟩,
  ⟨3138631,3455476⟩,
  ⟨3138582,3455433⟩,
  ⟨3138533,3455390⟩,
  ⟨3138483,3455346⟩,
  ⟨3138434,3455303⟩,
  ⟨3138385,3455260⟩,
  ⟨3138335,3455216⟩,
  ⟨3138286,3455173⟩,
  ⟨3138237,3455130⟩,
  ⟨3138187,3455086⟩,
  ⟨3138138,3455043⟩,
  ⟨3138089,3455000⟩
]

theorem screenA102700Block12416_12448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12416 screenA102700Boundary12448 screenA102700Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12416 screenA102700Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12448_12480 : List CellEndpoint := [
  ⟨3138039,3454956⟩,
  ⟨3137990,3454913⟩,
  ⟨3137941,3454870⟩,
  ⟨3137891,3454826⟩,
  ⟨3137842,3454783⟩,
  ⟨3137793,3454740⟩,
  ⟨3137744,3454696⟩,
  ⟨3137694,3454653⟩,
  ⟨3137645,3454610⟩,
  ⟨3137596,3454567⟩,
  ⟨3137546,3454523⟩,
  ⟨3137497,3454480⟩,
  ⟨3137448,3454437⟩,
  ⟨3137398,3454393⟩,
  ⟨3137349,3454350⟩,
  ⟨3137300,3454307⟩,
  ⟨3137251,3454264⟩,
  ⟨3137201,3454220⟩,
  ⟨3137152,3454177⟩,
  ⟨3137103,3454134⟩,
  ⟨3137054,3454091⟩,
  ⟨3137004,3454047⟩,
  ⟨3136955,3454004⟩,
  ⟨3136906,3453961⟩,
  ⟨3136857,3453918⟩,
  ⟨3136807,3453874⟩,
  ⟨3136758,3453831⟩,
  ⟨3136709,3453788⟩,
  ⟨3136660,3453745⟩,
  ⟨3136610,3453701⟩,
  ⟨3136561,3453658⟩,
  ⟨3136512,3453615⟩
]

theorem screenA102700Block12448_12480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12448 screenA102700Boundary12480 screenA102700Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12448 screenA102700Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12480_12512 : List CellEndpoint := [
  ⟨3136463,3453572⟩,
  ⟨3136413,3453528⟩,
  ⟨3136364,3453485⟩,
  ⟨3136315,3453442⟩,
  ⟨3136266,3453399⟩,
  ⟨3136217,3453356⟩,
  ⟨3136167,3453312⟩,
  ⟨3136118,3453269⟩,
  ⟨3136069,3453226⟩,
  ⟨3136020,3453183⟩,
  ⟨3135970,3453140⟩,
  ⟨3135921,3453096⟩,
  ⟨3135872,3453053⟩,
  ⟨3135823,3453010⟩,
  ⟨3135774,3452967⟩,
  ⟨3135725,3452924⟩,
  ⟨3135675,3452880⟩,
  ⟨3135626,3452837⟩,
  ⟨3135577,3452794⟩,
  ⟨3135528,3452751⟩,
  ⟨3135479,3452708⟩,
  ⟨3135429,3452665⟩,
  ⟨3135380,3452621⟩,
  ⟨3135331,3452578⟩,
  ⟨3135282,3452535⟩,
  ⟨3135233,3452492⟩,
  ⟨3135184,3452449⟩,
  ⟨3135134,3452406⟩,
  ⟨3135085,3452363⟩,
  ⟨3135036,3452319⟩,
  ⟨3134987,3452276⟩,
  ⟨3134938,3452233⟩
]

theorem screenA102700Block12480_12512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12480 screenA102700Boundary12512 screenA102700Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12480 screenA102700Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12512_12544 : List CellEndpoint := [
  ⟨3134889,3452190⟩,
  ⟨3134840,3452147⟩,
  ⟨3134790,3452104⟩,
  ⟨3134741,3452061⟩,
  ⟨3134692,3452018⟩,
  ⟨3134643,3451974⟩,
  ⟨3134594,3451931⟩,
  ⟨3134545,3451888⟩,
  ⟨3134496,3451845⟩,
  ⟨3134447,3451802⟩,
  ⟨3134397,3451759⟩,
  ⟨3134348,3451716⟩,
  ⟨3134299,3451673⟩,
  ⟨3134250,3451630⟩,
  ⟨3134201,3451587⟩,
  ⟨3134152,3451543⟩,
  ⟨3134103,3451500⟩,
  ⟨3134054,3451457⟩,
  ⟨3134005,3451414⟩,
  ⟨3133956,3451371⟩,
  ⟨3133906,3451328⟩,
  ⟨3133857,3451285⟩,
  ⟨3133808,3451242⟩,
  ⟨3133759,3451199⟩,
  ⟨3133710,3451156⟩,
  ⟨3133661,3451113⟩,
  ⟨3133612,3451070⟩,
  ⟨3133563,3451027⟩,
  ⟨3133514,3450984⟩,
  ⟨3133465,3450941⟩,
  ⟨3133416,3450898⟩,
  ⟨3133367,3450854⟩
]

theorem screenA102700Block12512_12544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12512 screenA102700Boundary12544 screenA102700Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12512 screenA102700Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12544_12576 : List CellEndpoint := [
  ⟨3133318,3450811⟩,
  ⟨3133269,3450768⟩,
  ⟨3133220,3450725⟩,
  ⟨3133171,3450682⟩,
  ⟨3133121,3450639⟩,
  ⟨3133072,3450596⟩,
  ⟨3133023,3450553⟩,
  ⟨3132974,3450510⟩,
  ⟨3132925,3450467⟩,
  ⟨3132876,3450424⟩,
  ⟨3132827,3450381⟩,
  ⟨3132778,3450338⟩,
  ⟨3132729,3450295⟩,
  ⟨3132680,3450252⟩,
  ⟨3132631,3450209⟩,
  ⟨3132582,3450166⟩,
  ⟨3132533,3450123⟩,
  ⟨3132484,3450080⟩,
  ⟨3132435,3450037⟩,
  ⟨3132386,3449994⟩,
  ⟨3132337,3449951⟩,
  ⟨3132288,3449908⟩,
  ⟨3132239,3449865⟩,
  ⟨3132190,3449822⟩,
  ⟨3132141,3449780⟩,
  ⟨3132092,3449737⟩,
  ⟨3132043,3449694⟩,
  ⟨3131994,3449651⟩,
  ⟨3131945,3449608⟩,
  ⟨3131896,3449565⟩,
  ⟨3131847,3449522⟩,
  ⟨3131798,3449479⟩
]

theorem screenA102700Block12544_12576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12544 screenA102700Boundary12576 screenA102700Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12544 screenA102700Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12576_12608 : List CellEndpoint := [
  ⟨3131749,3449436⟩,
  ⟨3131701,3449393⟩,
  ⟨3131652,3449350⟩,
  ⟨3131603,3449307⟩,
  ⟨3131554,3449264⟩,
  ⟨3131505,3449221⟩,
  ⟨3131456,3449178⟩,
  ⟨3131407,3449135⟩,
  ⟨3131358,3449092⟩,
  ⟨3131309,3449050⟩,
  ⟨3131260,3449007⟩,
  ⟨3131211,3448964⟩,
  ⟨3131162,3448921⟩,
  ⟨3131113,3448878⟩,
  ⟨3131064,3448835⟩,
  ⟨3131015,3448792⟩,
  ⟨3130967,3448749⟩,
  ⟨3130918,3448706⟩,
  ⟨3130869,3448663⟩,
  ⟨3130820,3448621⟩,
  ⟨3130771,3448578⟩,
  ⟨3130722,3448535⟩,
  ⟨3130673,3448492⟩,
  ⟨3130624,3448449⟩,
  ⟨3130575,3448406⟩,
  ⟨3130526,3448363⟩,
  ⟨3130478,3448321⟩,
  ⟨3130429,3448278⟩,
  ⟨3130380,3448235⟩,
  ⟨3130331,3448192⟩,
  ⟨3130282,3448149⟩,
  ⟨3130233,3448106⟩
]

theorem screenA102700Block12576_12608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12576 screenA102700Boundary12608 screenA102700Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12576 screenA102700Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12608_12640 : List CellEndpoint := [
  ⟨3130184,3448063⟩,
  ⟨3130135,3448021⟩,
  ⟨3130087,3447978⟩,
  ⟨3130038,3447935⟩,
  ⟨3129989,3447892⟩,
  ⟨3129940,3447849⟩,
  ⟨3129891,3447806⟩,
  ⟨3129842,3447764⟩,
  ⟨3129794,3447721⟩,
  ⟨3129745,3447678⟩,
  ⟨3129696,3447635⟩,
  ⟨3129647,3447592⟩,
  ⟨3129598,3447549⟩,
  ⟨3129549,3447507⟩,
  ⟨3129501,3447464⟩,
  ⟨3129452,3447421⟩,
  ⟨3129403,3447378⟩,
  ⟨3129354,3447335⟩,
  ⟨3129305,3447293⟩,
  ⟨3129256,3447250⟩,
  ⟨3129208,3447207⟩,
  ⟨3129159,3447164⟩,
  ⟨3129110,3447122⟩,
  ⟨3129061,3447079⟩,
  ⟨3129012,3447036⟩,
  ⟨3128964,3446993⟩,
  ⟨3128915,3446950⟩,
  ⟨3128866,3446908⟩,
  ⟨3128817,3446865⟩,
  ⟨3128768,3446822⟩,
  ⟨3128720,3446779⟩,
  ⟨3128671,3446737⟩
]

theorem screenA102700Block12608_12640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12608 screenA102700Boundary12640 screenA102700Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12608 screenA102700Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12640_12672 : List CellEndpoint := [
  ⟨3128622,3446694⟩,
  ⟨3128573,3446651⟩,
  ⟨3128525,3446608⟩,
  ⟨3128476,3446566⟩,
  ⟨3128427,3446523⟩,
  ⟨3128378,3446480⟩,
  ⟨3128329,3446437⟩,
  ⟨3128281,3446395⟩,
  ⟨3128232,3446352⟩,
  ⟨3128183,3446309⟩,
  ⟨3128134,3446266⟩,
  ⟨3128086,3446224⟩,
  ⟨3128037,3446181⟩,
  ⟨3127988,3446138⟩,
  ⟨3127939,3446096⟩,
  ⟨3127891,3446053⟩,
  ⟨3127842,3446010⟩,
  ⟨3127793,3445968⟩,
  ⟨3127744,3445925⟩,
  ⟨3127696,3445882⟩,
  ⟨3127647,3445839⟩,
  ⟨3127598,3445797⟩,
  ⟨3127550,3445754⟩,
  ⟨3127501,3445711⟩,
  ⟨3127452,3445669⟩,
  ⟨3127403,3445626⟩,
  ⟨3127355,3445583⟩,
  ⟨3127306,3445541⟩,
  ⟨3127257,3445498⟩,
  ⟨3127209,3445455⟩,
  ⟨3127160,3445413⟩,
  ⟨3127111,3445370⟩
]

theorem screenA102700Block12640_12672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12640 screenA102700Boundary12672 screenA102700Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12640 screenA102700Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12672_12704 : List CellEndpoint := [
  ⟨3127063,3445327⟩,
  ⟨3127014,3445285⟩,
  ⟨3126965,3445242⟩,
  ⟨3126917,3445199⟩,
  ⟨3126868,3445157⟩,
  ⟨3126819,3445114⟩,
  ⟨3126771,3445071⟩,
  ⟨3126722,3445029⟩,
  ⟨3126673,3444986⟩,
  ⟨3126625,3444944⟩,
  ⟨3126576,3444901⟩,
  ⟨3126527,3444858⟩,
  ⟨3126479,3444816⟩,
  ⟨3126430,3444773⟩,
  ⟨3126381,3444730⟩,
  ⟨3126333,3444688⟩,
  ⟨3126284,3444645⟩,
  ⟨3126235,3444603⟩,
  ⟨3126187,3444560⟩,
  ⟨3126138,3444517⟩,
  ⟨3126089,3444475⟩,
  ⟨3126041,3444432⟩,
  ⟨3125992,3444390⟩,
  ⟨3125944,3444347⟩,
  ⟨3125895,3444304⟩,
  ⟨3125846,3444262⟩,
  ⟨3125798,3444219⟩,
  ⟨3125749,3444177⟩,
  ⟨3125700,3444134⟩,
  ⟨3125652,3444091⟩,
  ⟨3125603,3444049⟩,
  ⟨3125555,3444006⟩
]

theorem screenA102700Block12672_12704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12672 screenA102700Boundary12704 screenA102700Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12672 screenA102700Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12704_12736 : List CellEndpoint := [
  ⟨3125506,3443964⟩,
  ⟨3125457,3443921⟩,
  ⟨3125409,3443879⟩,
  ⟨3125360,3443836⟩,
  ⟨3125312,3443794⟩,
  ⟨3125263,3443751⟩,
  ⟨3125214,3443708⟩,
  ⟨3125166,3443666⟩,
  ⟨3125117,3443623⟩,
  ⟨3125069,3443581⟩,
  ⟨3125020,3443538⟩,
  ⟨3124972,3443496⟩,
  ⟨3124923,3443453⟩,
  ⟨3124874,3443411⟩,
  ⟨3124826,3443368⟩,
  ⟨3124777,3443326⟩,
  ⟨3124729,3443283⟩,
  ⟨3124680,3443241⟩,
  ⟨3124632,3443198⟩,
  ⟨3124583,3443156⟩,
  ⟨3124535,3443113⟩,
  ⟨3124486,3443071⟩,
  ⟨3124438,3443028⟩,
  ⟨3124389,3442986⟩,
  ⟨3124340,3442943⟩,
  ⟨3124292,3442901⟩,
  ⟨3124243,3442858⟩,
  ⟨3124195,3442816⟩,
  ⟨3124146,3442773⟩,
  ⟨3124098,3442731⟩,
  ⟨3124049,3442688⟩,
  ⟨3124001,3442646⟩
]

theorem screenA102700Block12704_12736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12704 screenA102700Boundary12736 screenA102700Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12704 screenA102700Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12736_12768 : List CellEndpoint := [
  ⟨3123952,3442603⟩,
  ⟨3123904,3442561⟩,
  ⟨3123855,3442518⟩,
  ⟨3123807,3442476⟩,
  ⟨3123758,3442433⟩,
  ⟨3123710,3442391⟩,
  ⟨3123661,3442348⟩,
  ⟨3123613,3442306⟩,
  ⟨3123564,3442263⟩,
  ⟨3123516,3442221⟩,
  ⟨3123467,3442179⟩,
  ⟨3123419,3442136⟩,
  ⟨3123370,3442094⟩,
  ⟨3123322,3442051⟩,
  ⟨3123273,3442009⟩,
  ⟨3123225,3441966⟩,
  ⟨3123176,3441924⟩,
  ⟨3123128,3441882⟩,
  ⟨3123080,3441839⟩,
  ⟨3123031,3441797⟩,
  ⟨3122983,3441754⟩,
  ⟨3122934,3441712⟩,
  ⟨3122886,3441669⟩,
  ⟨3122837,3441627⟩,
  ⟨3122789,3441585⟩,
  ⟨3122740,3441542⟩,
  ⟨3122692,3441500⟩,
  ⟨3122643,3441457⟩,
  ⟨3122595,3441415⟩,
  ⟨3122547,3441373⟩,
  ⟨3122498,3441330⟩,
  ⟨3122450,3441288⟩
]

theorem screenA102700Block12736_12768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12736 screenA102700Boundary12768 screenA102700Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12736 screenA102700Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12768_12800 : List CellEndpoint := [
  ⟨3122401,3441245⟩,
  ⟨3122353,3441203⟩,
  ⟨3122304,3441161⟩,
  ⟨3122256,3441118⟩,
  ⟨3122208,3441076⟩,
  ⟨3122159,3441034⟩,
  ⟨3122111,3440991⟩,
  ⟨3122062,3440949⟩,
  ⟨3122014,3440907⟩,
  ⟨3121966,3440864⟩,
  ⟨3121917,3440822⟩,
  ⟨3121869,3440779⟩,
  ⟨3121820,3440737⟩,
  ⟨3121772,3440695⟩,
  ⟨3121724,3440652⟩,
  ⟨3121675,3440610⟩,
  ⟨3121627,3440568⟩,
  ⟨3121579,3440525⟩,
  ⟨3121530,3440483⟩,
  ⟨3121482,3440441⟩,
  ⟨3121433,3440398⟩,
  ⟨3121385,3440356⟩,
  ⟨3121337,3440314⟩,
  ⟨3121288,3440271⟩,
  ⟨3121240,3440229⟩,
  ⟨3121192,3440187⟩,
  ⟨3121143,3440145⟩,
  ⟨3121095,3440102⟩,
  ⟨3121047,3440060⟩,
  ⟨3120998,3440018⟩,
  ⟨3120950,3439975⟩,
  ⟨3120902,3439933⟩
]

theorem screenA102700Block12768_12800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12768 screenA102700Boundary12800 screenA102700Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 12768 screenA102700Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows12288_12352 : List CellEndpoint := screenA102700Rows12288_12320++screenA102700Rows12320_12352
theorem screenA102700Block12288_12352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12288 screenA102700Boundary12352 screenA102700Rows12288_12352 :=
  screenA102700Block12288_12320.append screenA102700Block12320_12352

def screenA102700Rows12352_12416 : List CellEndpoint := screenA102700Rows12352_12384++screenA102700Rows12384_12416
theorem screenA102700Block12352_12416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12352 screenA102700Boundary12416 screenA102700Rows12352_12416 :=
  screenA102700Block12352_12384.append screenA102700Block12384_12416

def screenA102700Rows12288_12416 : List CellEndpoint := screenA102700Rows12288_12352++screenA102700Rows12352_12416
theorem screenA102700Block12288_12416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12288 screenA102700Boundary12416 screenA102700Rows12288_12416 :=
  screenA102700Block12288_12352.append screenA102700Block12352_12416

def screenA102700Rows12416_12480 : List CellEndpoint := screenA102700Rows12416_12448++screenA102700Rows12448_12480
theorem screenA102700Block12416_12480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12416 screenA102700Boundary12480 screenA102700Rows12416_12480 :=
  screenA102700Block12416_12448.append screenA102700Block12448_12480

def screenA102700Rows12480_12544 : List CellEndpoint := screenA102700Rows12480_12512++screenA102700Rows12512_12544
theorem screenA102700Block12480_12544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12480 screenA102700Boundary12544 screenA102700Rows12480_12544 :=
  screenA102700Block12480_12512.append screenA102700Block12512_12544

def screenA102700Rows12416_12544 : List CellEndpoint := screenA102700Rows12416_12480++screenA102700Rows12480_12544
theorem screenA102700Block12416_12544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12416 screenA102700Boundary12544 screenA102700Rows12416_12544 :=
  screenA102700Block12416_12480.append screenA102700Block12480_12544

def screenA102700Rows12288_12544 : List CellEndpoint := screenA102700Rows12288_12416++screenA102700Rows12416_12544
theorem screenA102700Block12288_12544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12288 screenA102700Boundary12544 screenA102700Rows12288_12544 :=
  screenA102700Block12288_12416.append screenA102700Block12416_12544

def screenA102700Rows12544_12608 : List CellEndpoint := screenA102700Rows12544_12576++screenA102700Rows12576_12608
theorem screenA102700Block12544_12608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12544 screenA102700Boundary12608 screenA102700Rows12544_12608 :=
  screenA102700Block12544_12576.append screenA102700Block12576_12608

def screenA102700Rows12608_12672 : List CellEndpoint := screenA102700Rows12608_12640++screenA102700Rows12640_12672
theorem screenA102700Block12608_12672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12608 screenA102700Boundary12672 screenA102700Rows12608_12672 :=
  screenA102700Block12608_12640.append screenA102700Block12640_12672

def screenA102700Rows12544_12672 : List CellEndpoint := screenA102700Rows12544_12608++screenA102700Rows12608_12672
theorem screenA102700Block12544_12672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12544 screenA102700Boundary12672 screenA102700Rows12544_12672 :=
  screenA102700Block12544_12608.append screenA102700Block12608_12672

def screenA102700Rows12672_12736 : List CellEndpoint := screenA102700Rows12672_12704++screenA102700Rows12704_12736
theorem screenA102700Block12672_12736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12672 screenA102700Boundary12736 screenA102700Rows12672_12736 :=
  screenA102700Block12672_12704.append screenA102700Block12704_12736

def screenA102700Rows12736_12800 : List CellEndpoint := screenA102700Rows12736_12768++screenA102700Rows12768_12800
theorem screenA102700Block12736_12800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12736 screenA102700Boundary12800 screenA102700Rows12736_12800 :=
  screenA102700Block12736_12768.append screenA102700Block12768_12800

def screenA102700Rows12672_12800 : List CellEndpoint := screenA102700Rows12672_12736++screenA102700Rows12736_12800
theorem screenA102700Block12672_12800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12672 screenA102700Boundary12800 screenA102700Rows12672_12800 :=
  screenA102700Block12672_12736.append screenA102700Block12736_12800

def screenA102700Rows12544_12800 : List CellEndpoint := screenA102700Rows12544_12672++screenA102700Rows12672_12800
theorem screenA102700Block12544_12800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12544 screenA102700Boundary12800 screenA102700Rows12544_12800 :=
  screenA102700Block12544_12672.append screenA102700Block12672_12800

def screenA102700Rows12288_12800 : List CellEndpoint := screenA102700Rows12288_12544++screenA102700Rows12544_12800
theorem screenA102700Block12288_12800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary12288 screenA102700Boundary12800 screenA102700Rows12288_12800 :=
  screenA102700Block12288_12544.append screenA102700Block12544_12800

end V8.RealModel.ScreenGrid
