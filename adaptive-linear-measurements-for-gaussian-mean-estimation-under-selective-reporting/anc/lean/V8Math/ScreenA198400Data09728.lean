import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows09728_09760 : List CellEndpoint := [
  ⟨3478046,3764372⟩,
  ⟨3477990,3764320⟩,
  ⟨3477934,3764269⟩,
  ⟨3477877,3764218⟩,
  ⟨3477821,3764166⟩,
  ⟨3477765,3764115⟩,
  ⟨3477709,3764064⟩,
  ⟨3477653,3764012⟩,
  ⟨3477597,3763961⟩,
  ⟨3477541,3763910⟩,
  ⟨3477485,3763858⟩,
  ⟨3477429,3763807⟩,
  ⟨3477373,3763756⟩,
  ⟨3477317,3763704⟩,
  ⟨3477261,3763653⟩,
  ⟨3477204,3763602⟩,
  ⟨3477148,3763550⟩,
  ⟨3477092,3763499⟩,
  ⟨3477036,3763448⟩,
  ⟨3476980,3763396⟩,
  ⟨3476924,3763345⟩,
  ⟨3476868,3763294⟩,
  ⟨3476812,3763243⟩,
  ⟨3476756,3763191⟩,
  ⟨3476700,3763140⟩,
  ⟨3476644,3763089⟩,
  ⟨3476588,3763037⟩,
  ⟨3476532,3762986⟩,
  ⟨3476476,3762935⟩,
  ⟨3476420,3762884⟩,
  ⟨3476364,3762832⟩,
  ⟨3476308,3762781⟩
]

theorem screenA198400Block09728_09760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09728 screenA198400Boundary09760 screenA198400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9728 screenA198400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09760_09792 : List CellEndpoint := [
  ⟨3476252,3762730⟩,
  ⟨3476196,3762679⟩,
  ⟨3476140,3762628⟩,
  ⟨3476084,3762576⟩,
  ⟨3476028,3762525⟩,
  ⟨3475972,3762474⟩,
  ⟨3475916,3762423⟩,
  ⟨3475861,3762372⟩,
  ⟨3475805,3762320⟩,
  ⟨3475749,3762269⟩,
  ⟨3475693,3762218⟩,
  ⟨3475637,3762167⟩,
  ⟨3475581,3762116⟩,
  ⟨3475525,3762064⟩,
  ⟨3475469,3762013⟩,
  ⟨3475413,3761962⟩,
  ⟨3475357,3761911⟩,
  ⟨3475301,3761860⟩,
  ⟨3475245,3761809⟩,
  ⟨3475190,3761757⟩,
  ⟨3475134,3761706⟩,
  ⟨3475078,3761655⟩,
  ⟨3475022,3761604⟩,
  ⟨3474966,3761553⟩,
  ⟨3474910,3761502⟩,
  ⟨3474854,3761451⟩,
  ⟨3474798,3761400⟩,
  ⟨3474743,3761348⟩,
  ⟨3474687,3761297⟩,
  ⟨3474631,3761246⟩,
  ⟨3474575,3761195⟩,
  ⟨3474519,3761144⟩
]

theorem screenA198400Block09760_09792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09760 screenA198400Boundary09792 screenA198400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9760 screenA198400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09792_09824 : List CellEndpoint := [
  ⟨3474463,3761093⟩,
  ⟨3474407,3761042⟩,
  ⟨3474352,3760991⟩,
  ⟨3474296,3760940⟩,
  ⟨3474240,3760889⟩,
  ⟨3474184,3760838⟩,
  ⟨3474128,3760787⟩,
  ⟨3474073,3760736⟩,
  ⟨3474017,3760684⟩,
  ⟨3473961,3760633⟩,
  ⟨3473905,3760582⟩,
  ⟨3473849,3760531⟩,
  ⟨3473794,3760480⟩,
  ⟨3473738,3760429⟩,
  ⟨3473682,3760378⟩,
  ⟨3473626,3760327⟩,
  ⟨3473571,3760276⟩,
  ⟨3473515,3760225⟩,
  ⟨3473459,3760174⟩,
  ⟨3473403,3760123⟩,
  ⟨3473348,3760072⟩,
  ⟨3473292,3760021⟩,
  ⟨3473236,3759970⟩,
  ⟨3473180,3759919⟩,
  ⟨3473125,3759868⟩,
  ⟨3473069,3759817⟩,
  ⟨3473013,3759766⟩,
  ⟨3472958,3759715⟩,
  ⟨3472902,3759664⟩,
  ⟨3472846,3759614⟩,
  ⟨3472790,3759563⟩,
  ⟨3472735,3759512⟩
]

theorem screenA198400Block09792_09824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09792 screenA198400Boundary09824 screenA198400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9792 screenA198400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09824_09856 : List CellEndpoint := [
  ⟨3472679,3759461⟩,
  ⟨3472623,3759410⟩,
  ⟨3472568,3759359⟩,
  ⟨3472512,3759308⟩,
  ⟨3472456,3759257⟩,
  ⟨3472401,3759206⟩,
  ⟨3472345,3759155⟩,
  ⟨3472289,3759104⟩,
  ⟨3472234,3759053⟩,
  ⟨3472178,3759002⟩,
  ⟨3472122,3758952⟩,
  ⟨3472067,3758901⟩,
  ⟨3472011,3758850⟩,
  ⟨3471955,3758799⟩,
  ⟨3471900,3758748⟩,
  ⟨3471844,3758697⟩,
  ⟨3471789,3758646⟩,
  ⟨3471733,3758595⟩,
  ⟨3471677,3758545⟩,
  ⟨3471622,3758494⟩,
  ⟨3471566,3758443⟩,
  ⟨3471511,3758392⟩,
  ⟨3471455,3758341⟩,
  ⟨3471399,3758290⟩,
  ⟨3471344,3758240⟩,
  ⟨3471288,3758189⟩,
  ⟨3471233,3758138⟩,
  ⟨3471177,3758087⟩,
  ⟨3471122,3758036⟩,
  ⟨3471066,3757985⟩,
  ⟨3471010,3757935⟩,
  ⟨3470955,3757884⟩
]

theorem screenA198400Block09824_09856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09824 screenA198400Boundary09856 screenA198400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9824 screenA198400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09856_09888 : List CellEndpoint := [
  ⟨3470899,3757833⟩,
  ⟨3470844,3757782⟩,
  ⟨3470788,3757732⟩,
  ⟨3470733,3757681⟩,
  ⟨3470677,3757630⟩,
  ⟨3470622,3757579⟩,
  ⟨3470566,3757528⟩,
  ⟨3470511,3757478⟩,
  ⟨3470455,3757427⟩,
  ⟨3470400,3757376⟩,
  ⟨3470344,3757325⟩,
  ⟨3470289,3757275⟩,
  ⟨3470233,3757224⟩,
  ⟨3470178,3757173⟩,
  ⟨3470122,3757122⟩,
  ⟨3470067,3757072⟩,
  ⟨3470011,3757021⟩,
  ⟨3469956,3756970⟩,
  ⟨3469900,3756920⟩,
  ⟨3469845,3756869⟩,
  ⟨3469789,3756818⟩,
  ⟨3469734,3756767⟩,
  ⟨3469678,3756717⟩,
  ⟨3469623,3756666⟩,
  ⟨3469568,3756615⟩,
  ⟨3469512,3756565⟩,
  ⟨3469457,3756514⟩,
  ⟨3469401,3756463⟩,
  ⟨3469346,3756413⟩,
  ⟨3469290,3756362⟩,
  ⟨3469235,3756311⟩,
  ⟨3469180,3756261⟩
]

theorem screenA198400Block09856_09888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09856 screenA198400Boundary09888 screenA198400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9856 screenA198400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09888_09920 : List CellEndpoint := [
  ⟨3469124,3756210⟩,
  ⟨3469069,3756159⟩,
  ⟨3469013,3756109⟩,
  ⟨3468958,3756058⟩,
  ⟨3468903,3756008⟩,
  ⟨3468847,3755957⟩,
  ⟨3468792,3755906⟩,
  ⟨3468737,3755856⟩,
  ⟨3468681,3755805⟩,
  ⟨3468626,3755754⟩,
  ⟨3468570,3755704⟩,
  ⟨3468515,3755653⟩,
  ⟨3468460,3755603⟩,
  ⟨3468404,3755552⟩,
  ⟨3468349,3755502⟩,
  ⟨3468294,3755451⟩,
  ⟨3468238,3755400⟩,
  ⟨3468183,3755350⟩,
  ⟨3468128,3755299⟩,
  ⟨3468073,3755249⟩,
  ⟨3468017,3755198⟩,
  ⟨3467962,3755148⟩,
  ⟨3467907,3755097⟩,
  ⟨3467851,3755046⟩,
  ⟨3467796,3754996⟩,
  ⟨3467741,3754945⟩,
  ⟨3467685,3754895⟩,
  ⟨3467630,3754844⟩,
  ⟨3467575,3754794⟩,
  ⟨3467520,3754743⟩,
  ⟨3467464,3754693⟩,
  ⟨3467409,3754642⟩
]

theorem screenA198400Block09888_09920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09888 screenA198400Boundary09920 screenA198400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9888 screenA198400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09920_09952 : List CellEndpoint := [
  ⟨3467354,3754592⟩,
  ⟨3467299,3754541⟩,
  ⟨3467243,3754491⟩,
  ⟨3467188,3754440⟩,
  ⟨3467133,3754390⟩,
  ⟨3467078,3754339⟩,
  ⟨3467022,3754289⟩,
  ⟨3466967,3754238⟩,
  ⟨3466912,3754188⟩,
  ⟨3466857,3754137⟩,
  ⟨3466801,3754087⟩,
  ⟨3466746,3754037⟩,
  ⟨3466691,3753986⟩,
  ⟨3466636,3753936⟩,
  ⟨3466581,3753885⟩,
  ⟨3466525,3753835⟩,
  ⟨3466470,3753784⟩,
  ⟨3466415,3753734⟩,
  ⟨3466360,3753683⟩,
  ⟨3466305,3753633⟩,
  ⟨3466249,3753583⟩,
  ⟨3466194,3753532⟩,
  ⟨3466139,3753482⟩,
  ⟨3466084,3753431⟩,
  ⟨3466029,3753381⟩,
  ⟨3465974,3753331⟩,
  ⟨3465919,3753280⟩,
  ⟨3465863,3753230⟩,
  ⟨3465808,3753179⟩,
  ⟨3465753,3753129⟩,
  ⟨3465698,3753079⟩,
  ⟨3465643,3753028⟩
]

theorem screenA198400Block09920_09952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09920 screenA198400Boundary09952 screenA198400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9920 screenA198400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09952_09984 : List CellEndpoint := [
  ⟨3465588,3752978⟩,
  ⟨3465533,3752928⟩,
  ⟨3465478,3752877⟩,
  ⟨3465422,3752827⟩,
  ⟨3465367,3752777⟩,
  ⟨3465312,3752726⟩,
  ⟨3465257,3752676⟩,
  ⟨3465202,3752626⟩,
  ⟨3465147,3752575⟩,
  ⟨3465092,3752525⟩,
  ⟨3465037,3752475⟩,
  ⟨3464982,3752424⟩,
  ⟨3464927,3752374⟩,
  ⟨3464872,3752324⟩,
  ⟨3464817,3752273⟩,
  ⟨3464762,3752223⟩,
  ⟨3464706,3752173⟩,
  ⟨3464651,3752123⟩,
  ⟨3464596,3752072⟩,
  ⟨3464541,3752022⟩,
  ⟨3464486,3751972⟩,
  ⟨3464431,3751921⟩,
  ⟨3464376,3751871⟩,
  ⟨3464321,3751821⟩,
  ⟨3464266,3751771⟩,
  ⟨3464211,3751720⟩,
  ⟨3464156,3751670⟩,
  ⟨3464101,3751620⟩,
  ⟨3464046,3751570⟩,
  ⟨3463991,3751519⟩,
  ⟨3463936,3751469⟩,
  ⟨3463881,3751419⟩
]

theorem screenA198400Block09952_09984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09952 screenA198400Boundary09984 screenA198400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9952 screenA198400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09984_10016 : List CellEndpoint := [
  ⟨3463826,3751369⟩,
  ⟨3463771,3751319⟩,
  ⟨3463716,3751268⟩,
  ⟨3463661,3751218⟩,
  ⟨3463606,3751168⟩,
  ⟨3463551,3751118⟩,
  ⟨3463496,3751068⟩,
  ⟨3463442,3751017⟩,
  ⟨3463387,3750967⟩,
  ⟨3463332,3750917⟩,
  ⟨3463277,3750867⟩,
  ⟨3463222,3750817⟩,
  ⟨3463167,3750767⟩,
  ⟨3463112,3750716⟩,
  ⟨3463057,3750666⟩,
  ⟨3463002,3750616⟩,
  ⟨3462947,3750566⟩,
  ⟨3462892,3750516⟩,
  ⟨3462837,3750466⟩,
  ⟨3462782,3750415⟩,
  ⟨3462728,3750365⟩,
  ⟨3462673,3750315⟩,
  ⟨3462618,3750265⟩,
  ⟨3462563,3750215⟩,
  ⟨3462508,3750165⟩,
  ⟨3462453,3750115⟩,
  ⟨3462398,3750065⟩,
  ⟨3462344,3750015⟩,
  ⟨3462289,3749964⟩,
  ⟨3462234,3749914⟩,
  ⟨3462179,3749864⟩,
  ⟨3462124,3749814⟩
]

theorem screenA198400Block09984_10016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09984 screenA198400Boundary10016 screenA198400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9984 screenA198400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10016_10048 : List CellEndpoint := [
  ⟨3462069,3749764⟩,
  ⟨3462014,3749714⟩,
  ⟨3461960,3749664⟩,
  ⟨3461905,3749614⟩,
  ⟨3461850,3749564⟩,
  ⟨3461795,3749514⟩,
  ⟨3461740,3749464⟩,
  ⟨3461686,3749414⟩,
  ⟨3461631,3749364⟩,
  ⟨3461576,3749314⟩,
  ⟨3461521,3749264⟩,
  ⟨3461466,3749214⟩,
  ⟨3461412,3749164⟩,
  ⟨3461357,3749114⟩,
  ⟨3461302,3749064⟩,
  ⟨3461247,3749014⟩,
  ⟨3461193,3748964⟩,
  ⟨3461138,3748914⟩,
  ⟨3461083,3748864⟩,
  ⟨3461028,3748814⟩,
  ⟨3460973,3748764⟩,
  ⟨3460919,3748714⟩,
  ⟨3460864,3748664⟩,
  ⟨3460809,3748614⟩,
  ⟨3460754,3748564⟩,
  ⟨3460700,3748514⟩,
  ⟨3460645,3748464⟩,
  ⟨3460590,3748414⟩,
  ⟨3460536,3748364⟩,
  ⟨3460481,3748314⟩,
  ⟨3460426,3748264⟩,
  ⟨3460371,3748214⟩
]

theorem screenA198400Block10016_10048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10016 screenA198400Boundary10048 screenA198400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10016 screenA198400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10048_10080 : List CellEndpoint := [
  ⟨3460317,3748164⟩,
  ⟨3460262,3748114⟩,
  ⟨3460207,3748064⟩,
  ⟨3460153,3748014⟩,
  ⟨3460098,3747964⟩,
  ⟨3460043,3747914⟩,
  ⟨3459989,3747864⟩,
  ⟨3459934,3747815⟩,
  ⟨3459879,3747765⟩,
  ⟨3459825,3747715⟩,
  ⟨3459770,3747665⟩,
  ⟨3459715,3747615⟩,
  ⟨3459661,3747565⟩,
  ⟨3459606,3747515⟩,
  ⟨3459551,3747465⟩,
  ⟨3459497,3747415⟩,
  ⟨3459442,3747366⟩,
  ⟨3459387,3747316⟩,
  ⟨3459333,3747266⟩,
  ⟨3459278,3747216⟩,
  ⟨3459224,3747166⟩,
  ⟨3459169,3747116⟩,
  ⟨3459114,3747066⟩,
  ⟨3459060,3747017⟩,
  ⟨3459005,3746967⟩,
  ⟨3458951,3746917⟩,
  ⟨3458896,3746867⟩,
  ⟨3458841,3746817⟩,
  ⟨3458787,3746768⟩,
  ⟨3458732,3746718⟩,
  ⟨3458678,3746668⟩,
  ⟨3458623,3746618⟩
]

theorem screenA198400Block10048_10080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10048 screenA198400Boundary10080 screenA198400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10048 screenA198400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10080_10112 : List CellEndpoint := [
  ⟨3458568,3746568⟩,
  ⟨3458514,3746519⟩,
  ⟨3458459,3746469⟩,
  ⟨3458405,3746419⟩,
  ⟨3458350,3746369⟩,
  ⟨3458296,3746319⟩,
  ⟨3458241,3746270⟩,
  ⟨3458187,3746220⟩,
  ⟨3458132,3746170⟩,
  ⟨3458078,3746120⟩,
  ⟨3458023,3746071⟩,
  ⟨3457969,3746021⟩,
  ⟨3457914,3745971⟩,
  ⟨3457860,3745921⟩,
  ⟨3457805,3745872⟩,
  ⟨3457751,3745822⟩,
  ⟨3457696,3745772⟩,
  ⟨3457642,3745722⟩,
  ⟨3457587,3745673⟩,
  ⟨3457533,3745623⟩,
  ⟨3457478,3745573⟩,
  ⟨3457424,3745524⟩,
  ⟨3457369,3745474⟩,
  ⟨3457315,3745424⟩,
  ⟨3457260,3745375⟩,
  ⟨3457206,3745325⟩,
  ⟨3457151,3745275⟩,
  ⟨3457097,3745225⟩,
  ⟨3457042,3745176⟩,
  ⟨3456988,3745126⟩,
  ⟨3456934,3745076⟩,
  ⟨3456879,3745027⟩
]

theorem screenA198400Block10080_10112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10080 screenA198400Boundary10112 screenA198400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10080 screenA198400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10112_10144 : List CellEndpoint := [
  ⟨3456825,3744977⟩,
  ⟨3456770,3744927⟩,
  ⟨3456716,3744878⟩,
  ⟨3456662,3744828⟩,
  ⟨3456607,3744779⟩,
  ⟨3456553,3744729⟩,
  ⟨3456498,3744679⟩,
  ⟨3456444,3744630⟩,
  ⟨3456390,3744580⟩,
  ⟨3456335,3744530⟩,
  ⟨3456281,3744481⟩,
  ⟨3456226,3744431⟩,
  ⟨3456172,3744382⟩,
  ⟨3456118,3744332⟩,
  ⟨3456063,3744282⟩,
  ⟨3456009,3744233⟩,
  ⟨3455955,3744183⟩,
  ⟨3455900,3744134⟩,
  ⟨3455846,3744084⟩,
  ⟨3455792,3744034⟩,
  ⟨3455737,3743985⟩,
  ⟨3455683,3743935⟩,
  ⟨3455629,3743886⟩,
  ⟨3455574,3743836⟩,
  ⟨3455520,3743787⟩,
  ⟨3455466,3743737⟩,
  ⟨3455411,3743688⟩,
  ⟨3455357,3743638⟩,
  ⟨3455303,3743588⟩,
  ⟨3455248,3743539⟩,
  ⟨3455194,3743489⟩,
  ⟨3455140,3743440⟩
]

theorem screenA198400Block10112_10144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10112 screenA198400Boundary10144 screenA198400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10112 screenA198400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10144_10176 : List CellEndpoint := [
  ⟨3455086,3743390⟩,
  ⟨3455031,3743341⟩,
  ⟨3454977,3743291⟩,
  ⟨3454923,3743242⟩,
  ⟨3454868,3743192⟩,
  ⟨3454814,3743143⟩,
  ⟨3454760,3743093⟩,
  ⟨3454706,3743044⟩,
  ⟨3454651,3742994⟩,
  ⟨3454597,3742945⟩,
  ⟨3454543,3742895⟩,
  ⟨3454489,3742846⟩,
  ⟨3454434,3742796⟩,
  ⟨3454380,3742747⟩,
  ⟨3454326,3742697⟩,
  ⟨3454272,3742648⟩,
  ⟨3454217,3742599⟩,
  ⟨3454163,3742549⟩,
  ⟨3454109,3742500⟩,
  ⟨3454055,3742450⟩,
  ⟨3454001,3742401⟩,
  ⟨3453946,3742351⟩,
  ⟨3453892,3742302⟩,
  ⟨3453838,3742253⟩,
  ⟨3453784,3742203⟩,
  ⟨3453730,3742154⟩,
  ⟨3453675,3742104⟩,
  ⟨3453621,3742055⟩,
  ⟨3453567,3742006⟩,
  ⟨3453513,3741956⟩,
  ⟨3453459,3741907⟩,
  ⟨3453404,3741857⟩
]

theorem screenA198400Block10144_10176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10144 screenA198400Boundary10176 screenA198400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10144 screenA198400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10176_10208 : List CellEndpoint := [
  ⟨3453350,3741808⟩,
  ⟨3453296,3741759⟩,
  ⟨3453242,3741709⟩,
  ⟨3453188,3741660⟩,
  ⟨3453134,3741610⟩,
  ⟨3453080,3741561⟩,
  ⟨3453025,3741512⟩,
  ⟨3452971,3741462⟩,
  ⟨3452917,3741413⟩,
  ⟨3452863,3741364⟩,
  ⟨3452809,3741314⟩,
  ⟨3452755,3741265⟩,
  ⟨3452701,3741216⟩,
  ⟨3452647,3741166⟩,
  ⟨3452593,3741117⟩,
  ⟨3452538,3741068⟩,
  ⟨3452484,3741018⟩,
  ⟨3452430,3740969⟩,
  ⟨3452376,3740920⟩,
  ⟨3452322,3740870⟩,
  ⟨3452268,3740821⟩,
  ⟨3452214,3740772⟩,
  ⟨3452160,3740723⟩,
  ⟨3452106,3740673⟩,
  ⟨3452052,3740624⟩,
  ⟨3451998,3740575⟩,
  ⟨3451944,3740525⟩,
  ⟨3451890,3740476⟩,
  ⟨3451836,3740427⟩,
  ⟨3451782,3740378⟩,
  ⟨3451728,3740328⟩,
  ⟨3451673,3740279⟩
]

theorem screenA198400Block10176_10208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10176 screenA198400Boundary10208 screenA198400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10176 screenA198400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10208_10240 : List CellEndpoint := [
  ⟨3451619,3740230⟩,
  ⟨3451565,3740181⟩,
  ⟨3451511,3740131⟩,
  ⟨3451457,3740082⟩,
  ⟨3451403,3740033⟩,
  ⟨3451349,3739984⟩,
  ⟨3451295,3739935⟩,
  ⟨3451241,3739885⟩,
  ⟨3451187,3739836⟩,
  ⟨3451133,3739787⟩,
  ⟨3451080,3739738⟩,
  ⟨3451026,3739689⟩,
  ⟨3450972,3739639⟩,
  ⟨3450918,3739590⟩,
  ⟨3450864,3739541⟩,
  ⟨3450810,3739492⟩,
  ⟨3450756,3739443⟩,
  ⟨3450702,3739393⟩,
  ⟨3450648,3739344⟩,
  ⟨3450594,3739295⟩,
  ⟨3450540,3739246⟩,
  ⟨3450486,3739197⟩,
  ⟨3450432,3739148⟩,
  ⟨3450378,3739098⟩,
  ⟨3450324,3739049⟩,
  ⟨3450270,3739000⟩,
  ⟨3450216,3738951⟩,
  ⟨3450163,3738902⟩,
  ⟨3450109,3738853⟩,
  ⟨3450055,3738804⟩,
  ⟨3450001,3738755⟩,
  ⟨3449947,3738705⟩
]

theorem screenA198400Block10208_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10208 screenA198400Boundary10240 screenA198400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10208 screenA198400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09728_09792 : List CellEndpoint := screenA198400Rows09728_09760++screenA198400Rows09760_09792
theorem screenA198400Block09728_09792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09728 screenA198400Boundary09792 screenA198400Rows09728_09792 :=
  screenA198400Block09728_09760.append screenA198400Block09760_09792

def screenA198400Rows09792_09856 : List CellEndpoint := screenA198400Rows09792_09824++screenA198400Rows09824_09856
theorem screenA198400Block09792_09856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09792 screenA198400Boundary09856 screenA198400Rows09792_09856 :=
  screenA198400Block09792_09824.append screenA198400Block09824_09856

def screenA198400Rows09728_09856 : List CellEndpoint := screenA198400Rows09728_09792++screenA198400Rows09792_09856
theorem screenA198400Block09728_09856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09728 screenA198400Boundary09856 screenA198400Rows09728_09856 :=
  screenA198400Block09728_09792.append screenA198400Block09792_09856

def screenA198400Rows09856_09920 : List CellEndpoint := screenA198400Rows09856_09888++screenA198400Rows09888_09920
theorem screenA198400Block09856_09920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09856 screenA198400Boundary09920 screenA198400Rows09856_09920 :=
  screenA198400Block09856_09888.append screenA198400Block09888_09920

def screenA198400Rows09920_09984 : List CellEndpoint := screenA198400Rows09920_09952++screenA198400Rows09952_09984
theorem screenA198400Block09920_09984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09920 screenA198400Boundary09984 screenA198400Rows09920_09984 :=
  screenA198400Block09920_09952.append screenA198400Block09952_09984

def screenA198400Rows09856_09984 : List CellEndpoint := screenA198400Rows09856_09920++screenA198400Rows09920_09984
theorem screenA198400Block09856_09984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09856 screenA198400Boundary09984 screenA198400Rows09856_09984 :=
  screenA198400Block09856_09920.append screenA198400Block09920_09984

def screenA198400Rows09728_09984 : List CellEndpoint := screenA198400Rows09728_09856++screenA198400Rows09856_09984
theorem screenA198400Block09728_09984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09728 screenA198400Boundary09984 screenA198400Rows09728_09984 :=
  screenA198400Block09728_09856.append screenA198400Block09856_09984

def screenA198400Rows09984_10048 : List CellEndpoint := screenA198400Rows09984_10016++screenA198400Rows10016_10048
theorem screenA198400Block09984_10048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09984 screenA198400Boundary10048 screenA198400Rows09984_10048 :=
  screenA198400Block09984_10016.append screenA198400Block10016_10048

def screenA198400Rows10048_10112 : List CellEndpoint := screenA198400Rows10048_10080++screenA198400Rows10080_10112
theorem screenA198400Block10048_10112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10048 screenA198400Boundary10112 screenA198400Rows10048_10112 :=
  screenA198400Block10048_10080.append screenA198400Block10080_10112

def screenA198400Rows09984_10112 : List CellEndpoint := screenA198400Rows09984_10048++screenA198400Rows10048_10112
theorem screenA198400Block09984_10112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09984 screenA198400Boundary10112 screenA198400Rows09984_10112 :=
  screenA198400Block09984_10048.append screenA198400Block10048_10112

def screenA198400Rows10112_10176 : List CellEndpoint := screenA198400Rows10112_10144++screenA198400Rows10144_10176
theorem screenA198400Block10112_10176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10112 screenA198400Boundary10176 screenA198400Rows10112_10176 :=
  screenA198400Block10112_10144.append screenA198400Block10144_10176

def screenA198400Rows10176_10240 : List CellEndpoint := screenA198400Rows10176_10208++screenA198400Rows10208_10240
theorem screenA198400Block10176_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10176 screenA198400Boundary10240 screenA198400Rows10176_10240 :=
  screenA198400Block10176_10208.append screenA198400Block10208_10240

def screenA198400Rows10112_10240 : List CellEndpoint := screenA198400Rows10112_10176++screenA198400Rows10176_10240
theorem screenA198400Block10112_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10112 screenA198400Boundary10240 screenA198400Rows10112_10240 :=
  screenA198400Block10112_10176.append screenA198400Block10176_10240

def screenA198400Rows09984_10240 : List CellEndpoint := screenA198400Rows09984_10112++screenA198400Rows10112_10240
theorem screenA198400Block09984_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09984 screenA198400Boundary10240 screenA198400Rows09984_10240 :=
  screenA198400Block09984_10112.append screenA198400Block10112_10240

def screenA198400Rows09728_10240 : List CellEndpoint := screenA198400Rows09728_09984++screenA198400Rows09984_10240
theorem screenA198400Block09728_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09728 screenA198400Boundary10240 screenA198400Rows09728_10240 :=
  screenA198400Block09728_09984.append screenA198400Block09984_10240

end V8.RealModel.ScreenGrid
