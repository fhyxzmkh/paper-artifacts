import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows12800_12832 : List CellEndpoint := [
  ⟨3236426,3545816⟩,
  ⟨3236379,3545775⟩,
  ⟨3236333,3545734⟩,
  ⟨3236286,3545693⟩,
  ⟨3236239,3545651⟩,
  ⟨3236193,3545610⟩,
  ⟨3236146,3545569⟩,
  ⟨3236099,3545528⟩,
  ⟨3236053,3545487⟩,
  ⟨3236006,3545446⟩,
  ⟨3235959,3545404⟩,
  ⟨3235913,3545363⟩,
  ⟨3235866,3545322⟩,
  ⟨3235819,3545281⟩,
  ⟨3235773,3545240⟩,
  ⟨3235726,3545199⟩,
  ⟨3235680,3545158⟩,
  ⟨3235633,3545116⟩,
  ⟨3235586,3545075⟩,
  ⟨3235540,3545034⟩,
  ⟨3235493,3544993⟩,
  ⟨3235446,3544952⟩,
  ⟨3235400,3544911⟩,
  ⟨3235353,3544870⟩,
  ⟨3235306,3544829⟩,
  ⟨3235260,3544788⟩,
  ⟨3235213,3544746⟩,
  ⟨3235167,3544705⟩,
  ⟨3235120,3544664⟩,
  ⟨3235073,3544623⟩,
  ⟨3235027,3544582⟩,
  ⟨3234980,3544541⟩
]

theorem screenA148300Block12800_12832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12800 screenA148300Boundary12832 screenA148300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12800 screenA148300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12832_12864 : List CellEndpoint := [
  ⟨3234934,3544500⟩,
  ⟨3234887,3544459⟩,
  ⟨3234840,3544418⟩,
  ⟨3234794,3544377⟩,
  ⟨3234747,3544336⟩,
  ⟨3234701,3544294⟩,
  ⟨3234654,3544253⟩,
  ⟨3234607,3544212⟩,
  ⟨3234561,3544171⟩,
  ⟨3234514,3544130⟩,
  ⟨3234468,3544089⟩,
  ⟨3234421,3544048⟩,
  ⟨3234375,3544007⟩,
  ⟨3234328,3543966⟩,
  ⟨3234281,3543925⟩,
  ⟨3234235,3543884⟩,
  ⟨3234188,3543843⟩,
  ⟨3234142,3543802⟩,
  ⟨3234095,3543761⟩,
  ⟨3234049,3543720⟩,
  ⟨3234002,3543679⟩,
  ⟨3233955,3543638⟩,
  ⟨3233909,3543597⟩,
  ⟨3233862,3543556⟩,
  ⟨3233816,3543515⟩,
  ⟨3233769,3543474⟩,
  ⟨3233723,3543432⟩,
  ⟨3233676,3543391⟩,
  ⟨3233630,3543350⟩,
  ⟨3233583,3543309⟩,
  ⟨3233537,3543268⟩,
  ⟨3233490,3543227⟩
]

theorem screenA148300Block12832_12864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12832 screenA148300Boundary12864 screenA148300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12832 screenA148300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12864_12896 : List CellEndpoint := [
  ⟨3233444,3543186⟩,
  ⟨3233397,3543145⟩,
  ⟨3233351,3543104⟩,
  ⟨3233304,3543063⟩,
  ⟨3233257,3543022⟩,
  ⟨3233211,3542981⟩,
  ⟨3233164,3542941⟩,
  ⟨3233118,3542900⟩,
  ⟨3233071,3542859⟩,
  ⟨3233025,3542818⟩,
  ⟨3232978,3542777⟩,
  ⟨3232932,3542736⟩,
  ⟨3232885,3542695⟩,
  ⟨3232839,3542654⟩,
  ⟨3232793,3542613⟩,
  ⟨3232746,3542572⟩,
  ⟨3232700,3542531⟩,
  ⟨3232653,3542490⟩,
  ⟨3232607,3542449⟩,
  ⟨3232560,3542408⟩,
  ⟨3232514,3542367⟩,
  ⟨3232467,3542326⟩,
  ⟨3232421,3542285⟩,
  ⟨3232374,3542244⟩,
  ⟨3232328,3542203⟩,
  ⟨3232281,3542162⟩,
  ⟨3232235,3542121⟩,
  ⟨3232188,3542080⟩,
  ⟨3232142,3542040⟩,
  ⟨3232096,3541999⟩,
  ⟨3232049,3541958⟩,
  ⟨3232003,3541917⟩
]

theorem screenA148300Block12864_12896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12864 screenA148300Boundary12896 screenA148300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12864 screenA148300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12896_12928 : List CellEndpoint := [
  ⟨3231956,3541876⟩,
  ⟨3231910,3541835⟩,
  ⟨3231863,3541794⟩,
  ⟨3231817,3541753⟩,
  ⟨3231771,3541712⟩,
  ⟨3231724,3541671⟩,
  ⟨3231678,3541631⟩,
  ⟨3231631,3541590⟩,
  ⟨3231585,3541549⟩,
  ⟨3231539,3541508⟩,
  ⟨3231492,3541467⟩,
  ⟨3231446,3541426⟩,
  ⟨3231399,3541385⟩,
  ⟨3231353,3541344⟩,
  ⟨3231307,3541303⟩,
  ⟨3231260,3541263⟩,
  ⟨3231214,3541222⟩,
  ⟨3231167,3541181⟩,
  ⟨3231121,3541140⟩,
  ⟨3231075,3541099⟩,
  ⟨3231028,3541058⟩,
  ⟨3230982,3541017⟩,
  ⟨3230935,3540977⟩,
  ⟨3230889,3540936⟩,
  ⟨3230843,3540895⟩,
  ⟨3230796,3540854⟩,
  ⟨3230750,3540813⟩,
  ⟨3230704,3540772⟩,
  ⟨3230657,3540732⟩,
  ⟨3230611,3540691⟩,
  ⟨3230565,3540650⟩,
  ⟨3230518,3540609⟩
]

theorem screenA148300Block12896_12928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12896 screenA148300Boundary12928 screenA148300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12896 screenA148300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12928_12960 : List CellEndpoint := [
  ⟨3230472,3540568⟩,
  ⟨3230426,3540527⟩,
  ⟨3230379,3540487⟩,
  ⟨3230333,3540446⟩,
  ⟨3230287,3540405⟩,
  ⟨3230240,3540364⟩,
  ⟨3230194,3540323⟩,
  ⟨3230148,3540283⟩,
  ⟨3230101,3540242⟩,
  ⟨3230055,3540201⟩,
  ⟨3230009,3540160⟩,
  ⟨3229962,3540119⟩,
  ⟨3229916,3540079⟩,
  ⟨3229870,3540038⟩,
  ⟨3229823,3539997⟩,
  ⟨3229777,3539956⟩,
  ⟨3229731,3539915⟩,
  ⟨3229684,3539875⟩,
  ⟨3229638,3539834⟩,
  ⟨3229592,3539793⟩,
  ⟨3229546,3539752⟩,
  ⟨3229499,3539712⟩,
  ⟨3229453,3539671⟩,
  ⟨3229407,3539630⟩,
  ⟨3229360,3539589⟩,
  ⟨3229314,3539548⟩,
  ⟨3229268,3539508⟩,
  ⟨3229222,3539467⟩,
  ⟨3229175,3539426⟩,
  ⟨3229129,3539385⟩,
  ⟨3229083,3539345⟩,
  ⟨3229036,3539304⟩
]

theorem screenA148300Block12928_12960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12928 screenA148300Boundary12960 screenA148300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12928 screenA148300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12960_12992 : List CellEndpoint := [
  ⟨3228990,3539263⟩,
  ⟨3228944,3539223⟩,
  ⟨3228898,3539182⟩,
  ⟨3228851,3539141⟩,
  ⟨3228805,3539100⟩,
  ⟨3228759,3539060⟩,
  ⟨3228713,3539019⟩,
  ⟨3228666,3538978⟩,
  ⟨3228620,3538937⟩,
  ⟨3228574,3538897⟩,
  ⟨3228528,3538856⟩,
  ⟨3228481,3538815⟩,
  ⟨3228435,3538775⟩,
  ⟨3228389,3538734⟩,
  ⟨3228343,3538693⟩,
  ⟨3228297,3538653⟩,
  ⟨3228250,3538612⟩,
  ⟨3228204,3538571⟩,
  ⟨3228158,3538530⟩,
  ⟨3228112,3538490⟩,
  ⟨3228065,3538449⟩,
  ⟨3228019,3538408⟩,
  ⟨3227973,3538368⟩,
  ⟨3227927,3538327⟩,
  ⟨3227881,3538286⟩,
  ⟨3227834,3538246⟩,
  ⟨3227788,3538205⟩,
  ⟨3227742,3538164⟩,
  ⟨3227696,3538124⟩,
  ⟨3227650,3538083⟩,
  ⟨3227603,3538042⟩,
  ⟨3227557,3538002⟩
]

theorem screenA148300Block12960_12992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12960 screenA148300Boundary12992 screenA148300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12960 screenA148300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12992_13024 : List CellEndpoint := [
  ⟨3227511,3537961⟩,
  ⟨3227465,3537921⟩,
  ⟨3227419,3537880⟩,
  ⟨3227373,3537839⟩,
  ⟨3227326,3537799⟩,
  ⟨3227280,3537758⟩,
  ⟨3227234,3537717⟩,
  ⟨3227188,3537677⟩,
  ⟨3227142,3537636⟩,
  ⟨3227096,3537595⟩,
  ⟨3227049,3537555⟩,
  ⟨3227003,3537514⟩,
  ⟨3226957,3537474⟩,
  ⟨3226911,3537433⟩,
  ⟨3226865,3537392⟩,
  ⟨3226819,3537352⟩,
  ⟨3226773,3537311⟩,
  ⟨3226726,3537271⟩,
  ⟨3226680,3537230⟩,
  ⟨3226634,3537189⟩,
  ⟨3226588,3537149⟩,
  ⟨3226542,3537108⟩,
  ⟨3226496,3537068⟩,
  ⟨3226450,3537027⟩,
  ⟨3226404,3536986⟩,
  ⟨3226358,3536946⟩,
  ⟨3226311,3536905⟩,
  ⟨3226265,3536865⟩,
  ⟨3226219,3536824⟩,
  ⟨3226173,3536784⟩,
  ⟨3226127,3536743⟩,
  ⟨3226081,3536702⟩
]

theorem screenA148300Block12992_13024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12992 screenA148300Boundary13024 screenA148300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12992 screenA148300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13024_13056 : List CellEndpoint := [
  ⟨3226035,3536662⟩,
  ⟨3225989,3536621⟩,
  ⟨3225943,3536581⟩,
  ⟨3225897,3536540⟩,
  ⟨3225850,3536500⟩,
  ⟨3225804,3536459⟩,
  ⟨3225758,3536419⟩,
  ⟨3225712,3536378⟩,
  ⟨3225666,3536337⟩,
  ⟨3225620,3536297⟩,
  ⟨3225574,3536256⟩,
  ⟨3225528,3536216⟩,
  ⟨3225482,3536175⟩,
  ⟨3225436,3536135⟩,
  ⟨3225390,3536094⟩,
  ⟨3225344,3536054⟩,
  ⟨3225298,3536013⟩,
  ⟨3225252,3535973⟩,
  ⟨3225206,3535932⟩,
  ⟨3225159,3535892⟩,
  ⟨3225113,3535851⟩,
  ⟨3225067,3535811⟩,
  ⟨3225021,3535770⟩,
  ⟨3224975,3535730⟩,
  ⟨3224929,3535689⟩,
  ⟨3224883,3535649⟩,
  ⟨3224837,3535608⟩,
  ⟨3224791,3535568⟩,
  ⟨3224745,3535527⟩,
  ⟨3224699,3535487⟩,
  ⟨3224653,3535446⟩,
  ⟨3224607,3535406⟩
]

theorem screenA148300Block13024_13056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13024 screenA148300Boundary13056 screenA148300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13024 screenA148300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13056_13088 : List CellEndpoint := [
  ⟨3224561,3535365⟩,
  ⟨3224515,3535325⟩,
  ⟨3224469,3535284⟩,
  ⟨3224423,3535244⟩,
  ⟨3224377,3535203⟩,
  ⟨3224331,3535163⟩,
  ⟨3224285,3535122⟩,
  ⟨3224239,3535082⟩,
  ⟨3224193,3535042⟩,
  ⟨3224147,3535001⟩,
  ⟨3224101,3534961⟩,
  ⟨3224055,3534920⟩,
  ⟨3224009,3534880⟩,
  ⟨3223963,3534839⟩,
  ⟨3223917,3534799⟩,
  ⟨3223871,3534758⟩,
  ⟨3223825,3534718⟩,
  ⟨3223779,3534678⟩,
  ⟨3223733,3534637⟩,
  ⟨3223687,3534597⟩,
  ⟨3223641,3534556⟩,
  ⟨3223596,3534516⟩,
  ⟨3223550,3534475⟩,
  ⟨3223504,3534435⟩,
  ⟨3223458,3534395⟩,
  ⟨3223412,3534354⟩,
  ⟨3223366,3534314⟩,
  ⟨3223320,3534273⟩,
  ⟨3223274,3534233⟩,
  ⟨3223228,3534193⟩,
  ⟨3223182,3534152⟩,
  ⟨3223136,3534112⟩
]

theorem screenA148300Block13056_13088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13056 screenA148300Boundary13088 screenA148300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13056 screenA148300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13088_13120 : List CellEndpoint := [
  ⟨3223090,3534071⟩,
  ⟨3223044,3534031⟩,
  ⟨3222998,3533991⟩,
  ⟨3222952,3533950⟩,
  ⟨3222906,3533910⟩,
  ⟨3222861,3533870⟩,
  ⟨3222815,3533829⟩,
  ⟨3222769,3533789⟩,
  ⟨3222723,3533748⟩,
  ⟨3222677,3533708⟩,
  ⟨3222631,3533668⟩,
  ⟨3222585,3533627⟩,
  ⟨3222539,3533587⟩,
  ⟨3222493,3533547⟩,
  ⟨3222447,3533506⟩,
  ⟨3222401,3533466⟩,
  ⟨3222356,3533426⟩,
  ⟨3222310,3533385⟩,
  ⟨3222264,3533345⟩,
  ⟨3222218,3533305⟩,
  ⟨3222172,3533264⟩,
  ⟨3222126,3533224⟩,
  ⟨3222080,3533184⟩,
  ⟨3222034,3533143⟩,
  ⟨3221989,3533103⟩,
  ⟨3221943,3533063⟩,
  ⟨3221897,3533022⟩,
  ⟨3221851,3532982⟩,
  ⟨3221805,3532942⟩,
  ⟨3221759,3532901⟩,
  ⟨3221713,3532861⟩,
  ⟨3221668,3532821⟩
]

theorem screenA148300Block13088_13120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13088 screenA148300Boundary13120 screenA148300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13088 screenA148300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13120_13152 : List CellEndpoint := [
  ⟨3221622,3532780⟩,
  ⟨3221576,3532740⟩,
  ⟨3221530,3532700⟩,
  ⟨3221484,3532659⟩,
  ⟨3221438,3532619⟩,
  ⟨3221393,3532579⟩,
  ⟨3221347,3532539⟩,
  ⟨3221301,3532498⟩,
  ⟨3221255,3532458⟩,
  ⟨3221209,3532418⟩,
  ⟨3221163,3532377⟩,
  ⟨3221118,3532337⟩,
  ⟨3221072,3532297⟩,
  ⟨3221026,3532257⟩,
  ⟨3220980,3532216⟩,
  ⟨3220934,3532176⟩,
  ⟨3220889,3532136⟩,
  ⟨3220843,3532096⟩,
  ⟨3220797,3532055⟩,
  ⟨3220751,3532015⟩,
  ⟨3220705,3531975⟩,
  ⟨3220660,3531935⟩,
  ⟨3220614,3531894⟩,
  ⟨3220568,3531854⟩,
  ⟨3220522,3531814⟩,
  ⟨3220476,3531774⟩,
  ⟨3220431,3531733⟩,
  ⟨3220385,3531693⟩,
  ⟨3220339,3531653⟩,
  ⟨3220293,3531613⟩,
  ⟨3220248,3531572⟩,
  ⟨3220202,3531532⟩
]

theorem screenA148300Block13120_13152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13120 screenA148300Boundary13152 screenA148300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13120 screenA148300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13152_13184 : List CellEndpoint := [
  ⟨3220156,3531492⟩,
  ⟨3220110,3531452⟩,
  ⟨3220065,3531412⟩,
  ⟨3220019,3531371⟩,
  ⟨3219973,3531331⟩,
  ⟨3219927,3531291⟩,
  ⟨3219882,3531251⟩,
  ⟨3219836,3531211⟩,
  ⟨3219790,3531170⟩,
  ⟨3219744,3531130⟩,
  ⟨3219699,3531090⟩,
  ⟨3219653,3531050⟩,
  ⟨3219607,3531010⟩,
  ⟨3219561,3530969⟩,
  ⟨3219516,3530929⟩,
  ⟨3219470,3530889⟩,
  ⟨3219424,3530849⟩,
  ⟨3219379,3530809⟩,
  ⟨3219333,3530769⟩,
  ⟨3219287,3530728⟩,
  ⟨3219241,3530688⟩,
  ⟨3219196,3530648⟩,
  ⟨3219150,3530608⟩,
  ⟨3219104,3530568⟩,
  ⟨3219059,3530528⟩,
  ⟨3219013,3530487⟩,
  ⟨3218967,3530447⟩,
  ⟨3218921,3530407⟩,
  ⟨3218876,3530367⟩,
  ⟨3218830,3530327⟩,
  ⟨3218784,3530287⟩,
  ⟨3218739,3530247⟩
]

theorem screenA148300Block13152_13184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13152 screenA148300Boundary13184 screenA148300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13152 screenA148300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13184_13216 : List CellEndpoint := [
  ⟨3218693,3530206⟩,
  ⟨3218647,3530166⟩,
  ⟨3218602,3530126⟩,
  ⟨3218556,3530086⟩,
  ⟨3218510,3530046⟩,
  ⟨3218465,3530006⟩,
  ⟨3218419,3529966⟩,
  ⟨3218373,3529926⟩,
  ⟨3218328,3529885⟩,
  ⟨3218282,3529845⟩,
  ⟨3218236,3529805⟩,
  ⟨3218191,3529765⟩,
  ⟨3218145,3529725⟩,
  ⟨3218099,3529685⟩,
  ⟨3218054,3529645⟩,
  ⟨3218008,3529605⟩,
  ⟨3217963,3529565⟩,
  ⟨3217917,3529525⟩,
  ⟨3217871,3529484⟩,
  ⟨3217826,3529444⟩,
  ⟨3217780,3529404⟩,
  ⟨3217734,3529364⟩,
  ⟨3217689,3529324⟩,
  ⟨3217643,3529284⟩,
  ⟨3217598,3529244⟩,
  ⟨3217552,3529204⟩,
  ⟨3217506,3529164⟩,
  ⟨3217461,3529124⟩,
  ⟨3217415,3529084⟩,
  ⟨3217369,3529044⟩,
  ⟨3217324,3529004⟩,
  ⟨3217278,3528964⟩
]

theorem screenA148300Block13184_13216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13184 screenA148300Boundary13216 screenA148300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13184 screenA148300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13216_13248 : List CellEndpoint := [
  ⟨3217233,3528924⟩,
  ⟨3217187,3528883⟩,
  ⟨3217141,3528843⟩,
  ⟨3217096,3528803⟩,
  ⟨3217050,3528763⟩,
  ⟨3217005,3528723⟩,
  ⟨3216959,3528683⟩,
  ⟨3216913,3528643⟩,
  ⟨3216868,3528603⟩,
  ⟨3216822,3528563⟩,
  ⟨3216777,3528523⟩,
  ⟨3216731,3528483⟩,
  ⟨3216686,3528443⟩,
  ⟨3216640,3528403⟩,
  ⟨3216594,3528363⟩,
  ⟨3216549,3528323⟩,
  ⟨3216503,3528283⟩,
  ⟨3216458,3528243⟩,
  ⟨3216412,3528203⟩,
  ⟨3216367,3528163⟩,
  ⟨3216321,3528123⟩,
  ⟨3216276,3528083⟩,
  ⟨3216230,3528043⟩,
  ⟨3216185,3528003⟩,
  ⟨3216139,3527963⟩,
  ⟨3216093,3527923⟩,
  ⟨3216048,3527883⟩,
  ⟨3216002,3527843⟩,
  ⟨3215957,3527803⟩,
  ⟨3215911,3527763⟩,
  ⟨3215866,3527723⟩,
  ⟨3215820,3527683⟩
]

theorem screenA148300Block13216_13248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13216 screenA148300Boundary13248 screenA148300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13216 screenA148300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13248_13280 : List CellEndpoint := [
  ⟨3215775,3527643⟩,
  ⟨3215729,3527603⟩,
  ⟨3215684,3527563⟩,
  ⟨3215638,3527523⟩,
  ⟨3215593,3527483⟩,
  ⟨3215547,3527444⟩,
  ⟨3215502,3527404⟩,
  ⟨3215456,3527364⟩,
  ⟨3215411,3527324⟩,
  ⟨3215365,3527284⟩,
  ⟨3215320,3527244⟩,
  ⟨3215274,3527204⟩,
  ⟨3215229,3527164⟩,
  ⟨3215183,3527124⟩,
  ⟨3215138,3527084⟩,
  ⟨3215092,3527044⟩,
  ⟨3215047,3527004⟩,
  ⟨3215001,3526964⟩,
  ⟨3214956,3526924⟩,
  ⟨3214910,3526884⟩,
  ⟨3214865,3526845⟩,
  ⟨3214819,3526805⟩,
  ⟨3214774,3526765⟩,
  ⟨3214728,3526725⟩,
  ⟨3214683,3526685⟩,
  ⟨3214638,3526645⟩,
  ⟨3214592,3526605⟩,
  ⟨3214547,3526565⟩,
  ⟨3214501,3526525⟩,
  ⟨3214456,3526485⟩,
  ⟨3214410,3526446⟩,
  ⟨3214365,3526406⟩
]

theorem screenA148300Block13248_13280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13248 screenA148300Boundary13280 screenA148300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13248 screenA148300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13280_13312 : List CellEndpoint := [
  ⟨3214319,3526366⟩,
  ⟨3214274,3526326⟩,
  ⟨3214229,3526286⟩,
  ⟨3214183,3526246⟩,
  ⟨3214138,3526206⟩,
  ⟨3214092,3526166⟩,
  ⟨3214047,3526127⟩,
  ⟨3214001,3526087⟩,
  ⟨3213956,3526047⟩,
  ⟨3213911,3526007⟩,
  ⟨3213865,3525967⟩,
  ⟨3213820,3525927⟩,
  ⟨3213774,3525887⟩,
  ⟨3213729,3525848⟩,
  ⟨3213684,3525808⟩,
  ⟨3213638,3525768⟩,
  ⟨3213593,3525728⟩,
  ⟨3213547,3525688⟩,
  ⟨3213502,3525648⟩,
  ⟨3213457,3525608⟩,
  ⟨3213411,3525569⟩,
  ⟨3213366,3525529⟩,
  ⟨3213320,3525489⟩,
  ⟨3213275,3525449⟩,
  ⟨3213230,3525409⟩,
  ⟨3213184,3525370⟩,
  ⟨3213139,3525330⟩,
  ⟨3213094,3525290⟩,
  ⟨3213048,3525250⟩,
  ⟨3213003,3525210⟩,
  ⟨3212958,3525170⟩,
  ⟨3212912,3525131⟩
]

theorem screenA148300Block13280_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13280 screenA148300Boundary13312 screenA148300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13280 screenA148300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12800_12864 : List CellEndpoint := screenA148300Rows12800_12832++screenA148300Rows12832_12864
theorem screenA148300Block12800_12864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12800 screenA148300Boundary12864 screenA148300Rows12800_12864 :=
  screenA148300Block12800_12832.append screenA148300Block12832_12864

def screenA148300Rows12864_12928 : List CellEndpoint := screenA148300Rows12864_12896++screenA148300Rows12896_12928
theorem screenA148300Block12864_12928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12864 screenA148300Boundary12928 screenA148300Rows12864_12928 :=
  screenA148300Block12864_12896.append screenA148300Block12896_12928

def screenA148300Rows12800_12928 : List CellEndpoint := screenA148300Rows12800_12864++screenA148300Rows12864_12928
theorem screenA148300Block12800_12928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12800 screenA148300Boundary12928 screenA148300Rows12800_12928 :=
  screenA148300Block12800_12864.append screenA148300Block12864_12928

def screenA148300Rows12928_12992 : List CellEndpoint := screenA148300Rows12928_12960++screenA148300Rows12960_12992
theorem screenA148300Block12928_12992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12928 screenA148300Boundary12992 screenA148300Rows12928_12992 :=
  screenA148300Block12928_12960.append screenA148300Block12960_12992

def screenA148300Rows12992_13056 : List CellEndpoint := screenA148300Rows12992_13024++screenA148300Rows13024_13056
theorem screenA148300Block12992_13056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12992 screenA148300Boundary13056 screenA148300Rows12992_13056 :=
  screenA148300Block12992_13024.append screenA148300Block13024_13056

def screenA148300Rows12928_13056 : List CellEndpoint := screenA148300Rows12928_12992++screenA148300Rows12992_13056
theorem screenA148300Block12928_13056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12928 screenA148300Boundary13056 screenA148300Rows12928_13056 :=
  screenA148300Block12928_12992.append screenA148300Block12992_13056

def screenA148300Rows12800_13056 : List CellEndpoint := screenA148300Rows12800_12928++screenA148300Rows12928_13056
theorem screenA148300Block12800_13056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12800 screenA148300Boundary13056 screenA148300Rows12800_13056 :=
  screenA148300Block12800_12928.append screenA148300Block12928_13056

def screenA148300Rows13056_13120 : List CellEndpoint := screenA148300Rows13056_13088++screenA148300Rows13088_13120
theorem screenA148300Block13056_13120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13056 screenA148300Boundary13120 screenA148300Rows13056_13120 :=
  screenA148300Block13056_13088.append screenA148300Block13088_13120

def screenA148300Rows13120_13184 : List CellEndpoint := screenA148300Rows13120_13152++screenA148300Rows13152_13184
theorem screenA148300Block13120_13184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13120 screenA148300Boundary13184 screenA148300Rows13120_13184 :=
  screenA148300Block13120_13152.append screenA148300Block13152_13184

def screenA148300Rows13056_13184 : List CellEndpoint := screenA148300Rows13056_13120++screenA148300Rows13120_13184
theorem screenA148300Block13056_13184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13056 screenA148300Boundary13184 screenA148300Rows13056_13184 :=
  screenA148300Block13056_13120.append screenA148300Block13120_13184

def screenA148300Rows13184_13248 : List CellEndpoint := screenA148300Rows13184_13216++screenA148300Rows13216_13248
theorem screenA148300Block13184_13248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13184 screenA148300Boundary13248 screenA148300Rows13184_13248 :=
  screenA148300Block13184_13216.append screenA148300Block13216_13248

def screenA148300Rows13248_13312 : List CellEndpoint := screenA148300Rows13248_13280++screenA148300Rows13280_13312
theorem screenA148300Block13248_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13248 screenA148300Boundary13312 screenA148300Rows13248_13312 :=
  screenA148300Block13248_13280.append screenA148300Block13280_13312

def screenA148300Rows13184_13312 : List CellEndpoint := screenA148300Rows13184_13248++screenA148300Rows13248_13312
theorem screenA148300Block13184_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13184 screenA148300Boundary13312 screenA148300Rows13184_13312 :=
  screenA148300Block13184_13248.append screenA148300Block13248_13312

def screenA148300Rows13056_13312 : List CellEndpoint := screenA148300Rows13056_13184++screenA148300Rows13184_13312
theorem screenA148300Block13056_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13056 screenA148300Boundary13312 screenA148300Rows13056_13312 :=
  screenA148300Block13056_13184.append screenA148300Block13184_13312

def screenA148300Rows12800_13312 : List CellEndpoint := screenA148300Rows12800_13056++screenA148300Rows13056_13312
theorem screenA148300Block12800_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12800 screenA148300Boundary13312 screenA148300Rows12800_13312 :=
  screenA148300Block12800_13056.append screenA148300Block13056_13312

end V8.RealModel.ScreenGrid
