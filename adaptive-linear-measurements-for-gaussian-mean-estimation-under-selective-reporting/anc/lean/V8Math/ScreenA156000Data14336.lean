import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows14336_14368 : List CellEndpoint := [
  ⟨3183554,3499451⟩,
  ⟨3183511,3499414⟩,
  ⟨3183469,3499377⟩,
  ⟨3183426,3499340⟩,
  ⟨3183383,3499303⟩,
  ⟨3183341,3499266⟩,
  ⟨3183298,3499228⟩,
  ⟨3183255,3499191⟩,
  ⟨3183213,3499154⟩,
  ⟨3183170,3499117⟩,
  ⟨3183127,3499080⟩,
  ⟨3183085,3499042⟩,
  ⟨3183042,3499005⟩,
  ⟨3182999,3498968⟩,
  ⟨3182957,3498931⟩,
  ⟨3182914,3498894⟩,
  ⟨3182872,3498857⟩,
  ⟨3182829,3498819⟩,
  ⟨3182786,3498782⟩,
  ⟨3182744,3498745⟩,
  ⟨3182701,3498708⟩,
  ⟨3182658,3498671⟩,
  ⟨3182616,3498634⟩,
  ⟨3182573,3498597⟩,
  ⟨3182531,3498559⟩,
  ⟨3182488,3498522⟩,
  ⟨3182445,3498485⟩,
  ⟨3182403,3498448⟩,
  ⟨3182360,3498411⟩,
  ⟨3182318,3498374⟩,
  ⟨3182275,3498337⟩,
  ⟨3182232,3498300⟩
]

theorem screenA156000Block14336_14368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary14368 screenA156000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14336 screenA156000Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14368_14400 : List CellEndpoint := [
  ⟨3182190,3498262⟩,
  ⟨3182147,3498225⟩,
  ⟨3182105,3498188⟩,
  ⟨3182062,3498151⟩,
  ⟨3182019,3498114⟩,
  ⟨3181977,3498077⟩,
  ⟨3181934,3498040⟩,
  ⟨3181892,3498003⟩,
  ⟨3181849,3497966⟩,
  ⟨3181807,3497928⟩,
  ⟨3181764,3497891⟩,
  ⟨3181721,3497854⟩,
  ⟨3181679,3497817⟩,
  ⟨3181636,3497780⟩,
  ⟨3181594,3497743⟩,
  ⟨3181551,3497706⟩,
  ⟨3181509,3497669⟩,
  ⟨3181466,3497632⟩,
  ⟨3181424,3497595⟩,
  ⟨3181381,3497557⟩,
  ⟨3181338,3497520⟩,
  ⟨3181296,3497483⟩,
  ⟨3181253,3497446⟩,
  ⟨3181211,3497409⟩,
  ⟨3181168,3497372⟩,
  ⟨3181126,3497335⟩,
  ⟨3181083,3497298⟩,
  ⟨3181041,3497261⟩,
  ⟨3180998,3497224⟩,
  ⟨3180956,3497187⟩,
  ⟨3180913,3497150⟩,
  ⟨3180871,3497113⟩
]

theorem screenA156000Block14368_14400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14368 screenA156000Boundary14400 screenA156000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14368 screenA156000Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14400_14432 : List CellEndpoint := [
  ⟨3180828,3497076⟩,
  ⟨3180785,3497039⟩,
  ⟨3180743,3497002⟩,
  ⟨3180700,3496965⟩,
  ⟨3180658,3496927⟩,
  ⟨3180615,3496890⟩,
  ⟨3180573,3496853⟩,
  ⟨3180530,3496816⟩,
  ⟨3180488,3496779⟩,
  ⟨3180445,3496742⟩,
  ⟨3180403,3496705⟩,
  ⟨3180360,3496668⟩,
  ⟨3180318,3496631⟩,
  ⟨3180275,3496594⟩,
  ⟨3180233,3496557⟩,
  ⟨3180190,3496520⟩,
  ⟨3180148,3496483⟩,
  ⟨3180105,3496446⟩,
  ⟨3180063,3496409⟩,
  ⟨3180020,3496372⟩,
  ⟨3179978,3496335⟩,
  ⟨3179935,3496298⟩,
  ⟨3179893,3496261⟩,
  ⟨3179850,3496224⟩,
  ⟨3179808,3496187⟩,
  ⟨3179766,3496150⟩,
  ⟨3179723,3496113⟩,
  ⟨3179681,3496076⟩,
  ⟨3179638,3496039⟩,
  ⟨3179596,3496002⟩,
  ⟨3179553,3495965⟩,
  ⟨3179511,3495928⟩
]

theorem screenA156000Block14400_14432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14400 screenA156000Boundary14432 screenA156000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14400 screenA156000Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14432_14464 : List CellEndpoint := [
  ⟨3179468,3495891⟩,
  ⟨3179426,3495854⟩,
  ⟨3179383,3495817⟩,
  ⟨3179341,3495780⟩,
  ⟨3179298,3495743⟩,
  ⟨3179256,3495706⟩,
  ⟨3179214,3495669⟩,
  ⟨3179171,3495632⟩,
  ⟨3179129,3495595⟩,
  ⟨3179086,3495558⟩,
  ⟨3179044,3495521⟩,
  ⟨3179001,3495485⟩,
  ⟨3178959,3495448⟩,
  ⟨3178916,3495411⟩,
  ⟨3178874,3495374⟩,
  ⟨3178832,3495337⟩,
  ⟨3178789,3495300⟩,
  ⟨3178747,3495263⟩,
  ⟨3178704,3495226⟩,
  ⟨3178662,3495189⟩,
  ⟨3178620,3495152⟩,
  ⟨3178577,3495115⟩,
  ⟨3178535,3495078⟩,
  ⟨3178492,3495041⟩,
  ⟨3178450,3495004⟩,
  ⟨3178408,3494967⟩,
  ⟨3178365,3494930⟩,
  ⟨3178323,3494894⟩,
  ⟨3178280,3494857⟩,
  ⟨3178238,3494820⟩,
  ⟨3178196,3494783⟩,
  ⟨3178153,3494746⟩
]

theorem screenA156000Block14432_14464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14432 screenA156000Boundary14464 screenA156000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14432 screenA156000Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14464_14496 : List CellEndpoint := [
  ⟨3178111,3494709⟩,
  ⟨3178068,3494672⟩,
  ⟨3178026,3494635⟩,
  ⟨3177984,3494598⟩,
  ⟨3177941,3494561⟩,
  ⟨3177899,3494524⟩,
  ⟨3177856,3494488⟩,
  ⟨3177814,3494451⟩,
  ⟨3177772,3494414⟩,
  ⟨3177729,3494377⟩,
  ⟨3177687,3494340⟩,
  ⟨3177645,3494303⟩,
  ⟨3177602,3494266⟩,
  ⟨3177560,3494229⟩,
  ⟨3177518,3494192⟩,
  ⟨3177475,3494156⟩,
  ⟨3177433,3494119⟩,
  ⟨3177390,3494082⟩,
  ⟨3177348,3494045⟩,
  ⟨3177306,3494008⟩,
  ⟨3177263,3493971⟩,
  ⟨3177221,3493934⟩,
  ⟨3177179,3493898⟩,
  ⟨3177136,3493861⟩,
  ⟨3177094,3493824⟩,
  ⟨3177052,3493787⟩,
  ⟨3177009,3493750⟩,
  ⟨3176967,3493713⟩,
  ⟨3176925,3493676⟩,
  ⟨3176882,3493640⟩,
  ⟨3176840,3493603⟩,
  ⟨3176798,3493566⟩
]

theorem screenA156000Block14464_14496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14464 screenA156000Boundary14496 screenA156000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14464 screenA156000Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14496_14528 : List CellEndpoint := [
  ⟨3176755,3493529⟩,
  ⟨3176713,3493492⟩,
  ⟨3176671,3493455⟩,
  ⟨3176628,3493419⟩,
  ⟨3176586,3493382⟩,
  ⟨3176544,3493345⟩,
  ⟨3176501,3493308⟩,
  ⟨3176459,3493271⟩,
  ⟨3176417,3493234⟩,
  ⟨3176375,3493198⟩,
  ⟨3176332,3493161⟩,
  ⟨3176290,3493124⟩,
  ⟨3176248,3493087⟩,
  ⟨3176205,3493050⟩,
  ⟨3176163,3493014⟩,
  ⟨3176121,3492977⟩,
  ⟨3176079,3492940⟩,
  ⟨3176036,3492903⟩,
  ⟨3175994,3492866⟩,
  ⟨3175952,3492829⟩,
  ⟨3175909,3492793⟩,
  ⟨3175867,3492756⟩,
  ⟨3175825,3492719⟩,
  ⟨3175783,3492682⟩,
  ⟨3175740,3492646⟩,
  ⟨3175698,3492609⟩,
  ⟨3175656,3492572⟩,
  ⟨3175613,3492535⟩,
  ⟨3175571,3492498⟩,
  ⟨3175529,3492462⟩,
  ⟨3175487,3492425⟩,
  ⟨3175444,3492388⟩
]

theorem screenA156000Block14496_14528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14496 screenA156000Boundary14528 screenA156000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14496 screenA156000Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14528_14560 : List CellEndpoint := [
  ⟨3175402,3492351⟩,
  ⟨3175360,3492315⟩,
  ⟨3175318,3492278⟩,
  ⟨3175275,3492241⟩,
  ⟨3175233,3492204⟩,
  ⟨3175191,3492168⟩,
  ⟨3175149,3492131⟩,
  ⟨3175107,3492094⟩,
  ⟨3175064,3492057⟩,
  ⟨3175022,3492021⟩,
  ⟨3174980,3491984⟩,
  ⟨3174938,3491947⟩,
  ⟨3174895,3491910⟩,
  ⟨3174853,3491874⟩,
  ⟨3174811,3491837⟩,
  ⟨3174769,3491800⟩,
  ⟨3174726,3491763⟩,
  ⟨3174684,3491727⟩,
  ⟨3174642,3491690⟩,
  ⟨3174600,3491653⟩,
  ⟨3174558,3491616⟩,
  ⟨3174515,3491580⟩,
  ⟨3174473,3491543⟩,
  ⟨3174431,3491506⟩,
  ⟨3174389,3491470⟩,
  ⟨3174347,3491433⟩,
  ⟨3174304,3491396⟩,
  ⟨3174262,3491359⟩,
  ⟨3174220,3491323⟩,
  ⟨3174178,3491286⟩,
  ⟨3174136,3491249⟩,
  ⟨3174093,3491213⟩
]

theorem screenA156000Block14528_14560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14528 screenA156000Boundary14560 screenA156000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14528 screenA156000Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14560_14592 : List CellEndpoint := [
  ⟨3174051,3491176⟩,
  ⟨3174009,3491139⟩,
  ⟨3173967,3491102⟩,
  ⟨3173925,3491066⟩,
  ⟨3173883,3491029⟩,
  ⟨3173840,3490992⟩,
  ⟨3173798,3490956⟩,
  ⟨3173756,3490919⟩,
  ⟨3173714,3490882⟩,
  ⟨3173672,3490846⟩,
  ⟨3173630,3490809⟩,
  ⟨3173587,3490772⟩,
  ⟨3173545,3490736⟩,
  ⟨3173503,3490699⟩,
  ⟨3173461,3490662⟩,
  ⟨3173419,3490626⟩,
  ⟨3173377,3490589⟩,
  ⟨3173335,3490552⟩,
  ⟨3173292,3490516⟩,
  ⟨3173250,3490479⟩,
  ⟨3173208,3490442⟩,
  ⟨3173166,3490406⟩,
  ⟨3173124,3490369⟩,
  ⟨3173082,3490332⟩,
  ⟨3173040,3490296⟩,
  ⟨3172997,3490259⟩,
  ⟨3172955,3490222⟩,
  ⟨3172913,3490186⟩,
  ⟨3172871,3490149⟩,
  ⟨3172829,3490113⟩,
  ⟨3172787,3490076⟩,
  ⟨3172745,3490039⟩
]

theorem screenA156000Block14560_14592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14560 screenA156000Boundary14592 screenA156000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14560 screenA156000Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14592_14624 : List CellEndpoint := [
  ⟨3172703,3490003⟩,
  ⟨3172660,3489966⟩,
  ⟨3172618,3489929⟩,
  ⟨3172576,3489893⟩,
  ⟨3172534,3489856⟩,
  ⟨3172492,3489820⟩,
  ⟨3172450,3489783⟩,
  ⟨3172408,3489746⟩,
  ⟨3172366,3489710⟩,
  ⟨3172324,3489673⟩,
  ⟨3172281,3489636⟩,
  ⟨3172239,3489600⟩,
  ⟨3172197,3489563⟩,
  ⟨3172155,3489527⟩,
  ⟨3172113,3489490⟩,
  ⟨3172071,3489453⟩,
  ⟨3172029,3489417⟩,
  ⟨3171987,3489380⟩,
  ⟨3171945,3489344⟩,
  ⟨3171903,3489307⟩,
  ⟨3171861,3489271⟩,
  ⟨3171818,3489234⟩,
  ⟨3171776,3489197⟩,
  ⟨3171734,3489161⟩,
  ⟨3171692,3489124⟩,
  ⟨3171650,3489088⟩,
  ⟨3171608,3489051⟩,
  ⟨3171566,3489014⟩,
  ⟨3171524,3488978⟩,
  ⟨3171482,3488941⟩,
  ⟨3171440,3488905⟩,
  ⟨3171398,3488868⟩
]

theorem screenA156000Block14592_14624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14592 screenA156000Boundary14624 screenA156000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14592 screenA156000Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14624_14656 : List CellEndpoint := [
  ⟨3171356,3488832⟩,
  ⟨3171314,3488795⟩,
  ⟨3171272,3488759⟩,
  ⟨3171230,3488722⟩,
  ⟨3171188,3488685⟩,
  ⟨3171145,3488649⟩,
  ⟨3171103,3488612⟩,
  ⟨3171061,3488576⟩,
  ⟨3171019,3488539⟩,
  ⟨3170977,3488503⟩,
  ⟨3170935,3488466⟩,
  ⟨3170893,3488430⟩,
  ⟨3170851,3488393⟩,
  ⟨3170809,3488357⟩,
  ⟨3170767,3488320⟩,
  ⟨3170725,3488284⟩,
  ⟨3170683,3488247⟩,
  ⟨3170641,3488210⟩,
  ⟨3170599,3488174⟩,
  ⟨3170557,3488137⟩,
  ⟨3170515,3488101⟩,
  ⟨3170473,3488064⟩,
  ⟨3170431,3488028⟩,
  ⟨3170389,3487991⟩,
  ⟨3170347,3487955⟩,
  ⟨3170305,3487918⟩,
  ⟨3170263,3487882⟩,
  ⟨3170221,3487845⟩,
  ⟨3170179,3487809⟩,
  ⟨3170137,3487772⟩,
  ⟨3170095,3487736⟩,
  ⟨3170053,3487699⟩
]

theorem screenA156000Block14624_14656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14624 screenA156000Boundary14656 screenA156000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14624 screenA156000Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14656_14688 : List CellEndpoint := [
  ⟨3170011,3487663⟩,
  ⟨3169969,3487626⟩,
  ⟨3169927,3487590⟩,
  ⟨3169885,3487553⟩,
  ⟨3169843,3487517⟩,
  ⟨3169801,3487480⟩,
  ⟨3169759,3487444⟩,
  ⟨3169717,3487408⟩,
  ⟨3169675,3487371⟩,
  ⟨3169633,3487335⟩,
  ⟨3169591,3487298⟩,
  ⟨3169549,3487262⟩,
  ⟨3169507,3487225⟩,
  ⟨3169466,3487189⟩,
  ⟨3169424,3487152⟩,
  ⟨3169382,3487116⟩,
  ⟨3169340,3487079⟩,
  ⟨3169298,3487043⟩,
  ⟨3169256,3487006⟩,
  ⟨3169214,3486970⟩,
  ⟨3169172,3486934⟩,
  ⟨3169130,3486897⟩,
  ⟨3169088,3486861⟩,
  ⟨3169046,3486824⟩,
  ⟨3169004,3486788⟩,
  ⟨3168962,3486751⟩,
  ⟨3168920,3486715⟩,
  ⟨3168878,3486678⟩,
  ⟨3168836,3486642⟩,
  ⟨3168795,3486606⟩,
  ⟨3168753,3486569⟩,
  ⟨3168711,3486533⟩
]

theorem screenA156000Block14656_14688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14656 screenA156000Boundary14688 screenA156000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14656 screenA156000Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14688_14720 : List CellEndpoint := [
  ⟨3168669,3486496⟩,
  ⟨3168627,3486460⟩,
  ⟨3168585,3486423⟩,
  ⟨3168543,3486387⟩,
  ⟨3168501,3486351⟩,
  ⟨3168459,3486314⟩,
  ⟨3168417,3486278⟩,
  ⟨3168375,3486241⟩,
  ⟨3168334,3486205⟩,
  ⟨3168292,3486169⟩,
  ⟨3168250,3486132⟩,
  ⟨3168208,3486096⟩,
  ⟨3168166,3486059⟩,
  ⟨3168124,3486023⟩,
  ⟨3168082,3485987⟩,
  ⟨3168040,3485950⟩,
  ⟨3167998,3485914⟩,
  ⟨3167957,3485877⟩,
  ⟨3167915,3485841⟩,
  ⟨3167873,3485805⟩,
  ⟨3167831,3485768⟩,
  ⟨3167789,3485732⟩,
  ⟨3167747,3485696⟩,
  ⟨3167705,3485659⟩,
  ⟨3167663,3485623⟩,
  ⟨3167622,3485586⟩,
  ⟨3167580,3485550⟩,
  ⟨3167538,3485514⟩,
  ⟨3167496,3485477⟩,
  ⟨3167454,3485441⟩,
  ⟨3167412,3485405⟩,
  ⟨3167370,3485368⟩
]

theorem screenA156000Block14688_14720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14688 screenA156000Boundary14720 screenA156000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14688 screenA156000Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14720_14752 : List CellEndpoint := [
  ⟨3167329,3485332⟩,
  ⟨3167287,3485296⟩,
  ⟨3167245,3485259⟩,
  ⟨3167203,3485223⟩,
  ⟨3167161,3485187⟩,
  ⟨3167119,3485150⟩,
  ⟨3167077,3485114⟩,
  ⟨3167036,3485078⟩,
  ⟨3166994,3485041⟩,
  ⟨3166952,3485005⟩,
  ⟨3166910,3484969⟩,
  ⟨3166868,3484932⟩,
  ⟨3166826,3484896⟩,
  ⟨3166785,3484860⟩,
  ⟨3166743,3484823⟩,
  ⟨3166701,3484787⟩,
  ⟨3166659,3484751⟩,
  ⟨3166617,3484714⟩,
  ⟨3166576,3484678⟩,
  ⟨3166534,3484642⟩,
  ⟨3166492,3484605⟩,
  ⟨3166450,3484569⟩,
  ⟨3166408,3484533⟩,
  ⟨3166367,3484496⟩,
  ⟨3166325,3484460⟩,
  ⟨3166283,3484424⟩,
  ⟨3166241,3484388⟩,
  ⟨3166199,3484351⟩,
  ⟨3166158,3484315⟩,
  ⟨3166116,3484279⟩,
  ⟨3166074,3484242⟩,
  ⟨3166032,3484206⟩
]

theorem screenA156000Block14720_14752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14720 screenA156000Boundary14752 screenA156000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14720 screenA156000Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14752_14784 : List CellEndpoint := [
  ⟨3165990,3484170⟩,
  ⟨3165949,3484133⟩,
  ⟨3165907,3484097⟩,
  ⟨3165865,3484061⟩,
  ⟨3165823,3484025⟩,
  ⟨3165781,3483988⟩,
  ⟨3165740,3483952⟩,
  ⟨3165698,3483916⟩,
  ⟨3165656,3483880⟩,
  ⟨3165614,3483843⟩,
  ⟨3165573,3483807⟩,
  ⟨3165531,3483771⟩,
  ⟨3165489,3483735⟩,
  ⟨3165447,3483698⟩,
  ⟨3165405,3483662⟩,
  ⟨3165364,3483626⟩,
  ⟨3165322,3483589⟩,
  ⟨3165280,3483553⟩,
  ⟨3165238,3483517⟩,
  ⟨3165197,3483481⟩,
  ⟨3165155,3483445⟩,
  ⟨3165113,3483408⟩,
  ⟨3165071,3483372⟩,
  ⟨3165030,3483336⟩,
  ⟨3164988,3483300⟩,
  ⟨3164946,3483263⟩,
  ⟨3164905,3483227⟩,
  ⟨3164863,3483191⟩,
  ⟨3164821,3483155⟩,
  ⟨3164779,3483118⟩,
  ⟨3164738,3483082⟩,
  ⟨3164696,3483046⟩
]

theorem screenA156000Block14752_14784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14752 screenA156000Boundary14784 screenA156000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14752 screenA156000Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14784_14816 : List CellEndpoint := [
  ⟨3164654,3483010⟩,
  ⟨3164612,3482974⟩,
  ⟨3164571,3482937⟩,
  ⟨3164529,3482901⟩,
  ⟨3164487,3482865⟩,
  ⟨3164446,3482829⟩,
  ⟨3164404,3482792⟩,
  ⟨3164362,3482756⟩,
  ⟨3164320,3482720⟩,
  ⟨3164279,3482684⟩,
  ⟨3164237,3482648⟩,
  ⟨3164195,3482612⟩,
  ⟨3164154,3482575⟩,
  ⟨3164112,3482539⟩,
  ⟨3164070,3482503⟩,
  ⟨3164029,3482467⟩,
  ⟨3163987,3482431⟩,
  ⟨3163945,3482394⟩,
  ⟨3163904,3482358⟩,
  ⟨3163862,3482322⟩,
  ⟨3163820,3482286⟩,
  ⟨3163778,3482250⟩,
  ⟨3163737,3482214⟩,
  ⟨3163695,3482177⟩,
  ⟨3163653,3482141⟩,
  ⟨3163612,3482105⟩,
  ⟨3163570,3482069⟩,
  ⟨3163528,3482033⟩,
  ⟨3163487,3481997⟩,
  ⟨3163445,3481960⟩,
  ⟨3163403,3481924⟩,
  ⟨3163362,3481888⟩
]

theorem screenA156000Block14784_14816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14784 screenA156000Boundary14816 screenA156000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14784 screenA156000Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14816_14848 : List CellEndpoint := [
  ⟨3163320,3481852⟩,
  ⟨3163279,3481816⟩,
  ⟨3163237,3481780⟩,
  ⟨3163195,3481743⟩,
  ⟨3163154,3481707⟩,
  ⟨3163112,3481671⟩,
  ⟨3163070,3481635⟩,
  ⟨3163029,3481599⟩,
  ⟨3162987,3481563⟩,
  ⟨3162945,3481527⟩,
  ⟨3162904,3481491⟩,
  ⟨3162862,3481454⟩,
  ⟨3162820,3481418⟩,
  ⟨3162779,3481382⟩,
  ⟨3162737,3481346⟩,
  ⟨3162696,3481310⟩,
  ⟨3162654,3481274⟩,
  ⟨3162612,3481238⟩,
  ⟨3162571,3481202⟩,
  ⟨3162529,3481165⟩,
  ⟨3162487,3481129⟩,
  ⟨3162446,3481093⟩,
  ⟨3162404,3481057⟩,
  ⟨3162363,3481021⟩,
  ⟨3162321,3480985⟩,
  ⟨3162279,3480949⟩,
  ⟨3162238,3480913⟩,
  ⟨3162196,3480877⟩,
  ⟨3162155,3480841⟩,
  ⟨3162113,3480804⟩,
  ⟨3162071,3480768⟩,
  ⟨3162030,3480732⟩
]

theorem screenA156000Block14816_14848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14816 screenA156000Boundary14848 screenA156000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14816 screenA156000Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14336_14400 : List CellEndpoint := screenA156000Rows14336_14368++screenA156000Rows14368_14400
theorem screenA156000Block14336_14400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary14400 screenA156000Rows14336_14400 :=
  screenA156000Block14336_14368.append screenA156000Block14368_14400

def screenA156000Rows14400_14464 : List CellEndpoint := screenA156000Rows14400_14432++screenA156000Rows14432_14464
theorem screenA156000Block14400_14464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14400 screenA156000Boundary14464 screenA156000Rows14400_14464 :=
  screenA156000Block14400_14432.append screenA156000Block14432_14464

def screenA156000Rows14336_14464 : List CellEndpoint := screenA156000Rows14336_14400++screenA156000Rows14400_14464
theorem screenA156000Block14336_14464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary14464 screenA156000Rows14336_14464 :=
  screenA156000Block14336_14400.append screenA156000Block14400_14464

def screenA156000Rows14464_14528 : List CellEndpoint := screenA156000Rows14464_14496++screenA156000Rows14496_14528
theorem screenA156000Block14464_14528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14464 screenA156000Boundary14528 screenA156000Rows14464_14528 :=
  screenA156000Block14464_14496.append screenA156000Block14496_14528

def screenA156000Rows14528_14592 : List CellEndpoint := screenA156000Rows14528_14560++screenA156000Rows14560_14592
theorem screenA156000Block14528_14592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14528 screenA156000Boundary14592 screenA156000Rows14528_14592 :=
  screenA156000Block14528_14560.append screenA156000Block14560_14592

def screenA156000Rows14464_14592 : List CellEndpoint := screenA156000Rows14464_14528++screenA156000Rows14528_14592
theorem screenA156000Block14464_14592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14464 screenA156000Boundary14592 screenA156000Rows14464_14592 :=
  screenA156000Block14464_14528.append screenA156000Block14528_14592

def screenA156000Rows14336_14592 : List CellEndpoint := screenA156000Rows14336_14464++screenA156000Rows14464_14592
theorem screenA156000Block14336_14592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary14592 screenA156000Rows14336_14592 :=
  screenA156000Block14336_14464.append screenA156000Block14464_14592

def screenA156000Rows14592_14656 : List CellEndpoint := screenA156000Rows14592_14624++screenA156000Rows14624_14656
theorem screenA156000Block14592_14656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14592 screenA156000Boundary14656 screenA156000Rows14592_14656 :=
  screenA156000Block14592_14624.append screenA156000Block14624_14656

def screenA156000Rows14656_14720 : List CellEndpoint := screenA156000Rows14656_14688++screenA156000Rows14688_14720
theorem screenA156000Block14656_14720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14656 screenA156000Boundary14720 screenA156000Rows14656_14720 :=
  screenA156000Block14656_14688.append screenA156000Block14688_14720

def screenA156000Rows14592_14720 : List CellEndpoint := screenA156000Rows14592_14656++screenA156000Rows14656_14720
theorem screenA156000Block14592_14720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14592 screenA156000Boundary14720 screenA156000Rows14592_14720 :=
  screenA156000Block14592_14656.append screenA156000Block14656_14720

def screenA156000Rows14720_14784 : List CellEndpoint := screenA156000Rows14720_14752++screenA156000Rows14752_14784
theorem screenA156000Block14720_14784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14720 screenA156000Boundary14784 screenA156000Rows14720_14784 :=
  screenA156000Block14720_14752.append screenA156000Block14752_14784

def screenA156000Rows14784_14848 : List CellEndpoint := screenA156000Rows14784_14816++screenA156000Rows14816_14848
theorem screenA156000Block14784_14848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14784 screenA156000Boundary14848 screenA156000Rows14784_14848 :=
  screenA156000Block14784_14816.append screenA156000Block14816_14848

def screenA156000Rows14720_14848 : List CellEndpoint := screenA156000Rows14720_14784++screenA156000Rows14784_14848
theorem screenA156000Block14720_14848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14720 screenA156000Boundary14848 screenA156000Rows14720_14848 :=
  screenA156000Block14720_14784.append screenA156000Block14784_14848

def screenA156000Rows14592_14848 : List CellEndpoint := screenA156000Rows14592_14720++screenA156000Rows14720_14848
theorem screenA156000Block14592_14848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14592 screenA156000Boundary14848 screenA156000Rows14592_14848 :=
  screenA156000Block14592_14720.append screenA156000Block14720_14848

def screenA156000Rows14336_14848 : List CellEndpoint := screenA156000Rows14336_14592++screenA156000Rows14592_14848
theorem screenA156000Block14336_14848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary14848 screenA156000Rows14336_14848 :=
  screenA156000Block14336_14592.append screenA156000Block14592_14848

end V8.RealModel.ScreenGrid
