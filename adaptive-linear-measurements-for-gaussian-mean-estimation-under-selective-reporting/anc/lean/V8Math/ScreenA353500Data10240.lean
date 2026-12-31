import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows10240_10272 : List CellEndpoint := [
  ⟨3610979,3887954⟩,
  ⟨3610928,3887907⟩,
  ⟨3610877,3887859⟩,
  ⟨3610825,3887812⟩,
  ⟨3610774,3887764⟩,
  ⟨3610723,3887717⟩,
  ⟨3610671,3887670⟩,
  ⟨3610620,3887622⟩,
  ⟨3610569,3887575⟩,
  ⟨3610517,3887527⟩,
  ⟨3610466,3887480⟩,
  ⟨3610415,3887433⟩,
  ⟨3610363,3887385⟩,
  ⟨3610312,3887338⟩,
  ⟨3610261,3887290⟩,
  ⟨3610209,3887243⟩,
  ⟨3610158,3887196⟩,
  ⟨3610107,3887148⟩,
  ⟨3610055,3887101⟩,
  ⟨3610004,3887054⟩,
  ⟨3609953,3887006⟩,
  ⟨3609901,3886959⟩,
  ⟨3609850,3886912⟩,
  ⟨3609799,3886864⟩,
  ⟨3609748,3886817⟩,
  ⟨3609696,3886770⟩,
  ⟨3609645,3886722⟩,
  ⟨3609594,3886675⟩,
  ⟨3609543,3886628⟩,
  ⟨3609491,3886581⟩,
  ⟨3609440,3886533⟩,
  ⟨3609389,3886486⟩
]

theorem screenA353500Block10240_10272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary10272 screenA353500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10240 screenA353500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10272_10304 : List CellEndpoint := [
  ⟨3609338,3886439⟩,
  ⟨3609286,3886391⟩,
  ⟨3609235,3886344⟩,
  ⟨3609184,3886297⟩,
  ⟨3609133,3886250⟩,
  ⟨3609081,3886202⟩,
  ⟨3609030,3886155⟩,
  ⟨3608979,3886108⟩,
  ⟨3608928,3886060⟩,
  ⟨3608876,3886013⟩,
  ⟨3608825,3885966⟩,
  ⟨3608774,3885919⟩,
  ⟨3608723,3885871⟩,
  ⟨3608672,3885824⟩,
  ⟨3608621,3885777⟩,
  ⟨3608569,3885730⟩,
  ⟨3608518,3885683⟩,
  ⟨3608467,3885635⟩,
  ⟨3608416,3885588⟩,
  ⟨3608365,3885541⟩,
  ⟨3608313,3885494⟩,
  ⟨3608262,3885447⟩,
  ⟨3608211,3885399⟩,
  ⟨3608160,3885352⟩,
  ⟨3608109,3885305⟩,
  ⟨3608058,3885258⟩,
  ⟨3608007,3885211⟩,
  ⟨3607955,3885163⟩,
  ⟨3607904,3885116⟩,
  ⟨3607853,3885069⟩,
  ⟨3607802,3885022⟩,
  ⟨3607751,3884975⟩
]

theorem screenA353500Block10272_10304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10272 screenA353500Boundary10304 screenA353500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10272 screenA353500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10304_10336 : List CellEndpoint := [
  ⟨3607700,3884928⟩,
  ⟨3607649,3884880⟩,
  ⟨3607598,3884833⟩,
  ⟨3607547,3884786⟩,
  ⟨3607495,3884739⟩,
  ⟨3607444,3884692⟩,
  ⟨3607393,3884645⟩,
  ⟨3607342,3884598⟩,
  ⟨3607291,3884550⟩,
  ⟨3607240,3884503⟩,
  ⟨3607189,3884456⟩,
  ⟨3607138,3884409⟩,
  ⟨3607087,3884362⟩,
  ⟨3607036,3884315⟩,
  ⟨3606985,3884268⟩,
  ⟨3606934,3884221⟩,
  ⟨3606883,3884174⟩,
  ⟨3606832,3884126⟩,
  ⟨3606781,3884079⟩,
  ⟨3606730,3884032⟩,
  ⟨3606679,3883985⟩,
  ⟨3606628,3883938⟩,
  ⟨3606577,3883891⟩,
  ⟨3606526,3883844⟩,
  ⟨3606474,3883797⟩,
  ⟨3606423,3883750⟩,
  ⟨3606372,3883703⟩,
  ⟨3606321,3883656⟩,
  ⟨3606271,3883609⟩,
  ⟨3606220,3883562⟩,
  ⟨3606169,3883515⟩,
  ⟨3606118,3883468⟩
]

theorem screenA353500Block10304_10336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10304 screenA353500Boundary10336 screenA353500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10304 screenA353500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10336_10368 : List CellEndpoint := [
  ⟨3606067,3883421⟩,
  ⟨3606016,3883374⟩,
  ⟨3605965,3883327⟩,
  ⟨3605914,3883280⟩,
  ⟨3605863,3883233⟩,
  ⟨3605812,3883186⟩,
  ⟨3605761,3883139⟩,
  ⟨3605710,3883092⟩,
  ⟨3605659,3883045⟩,
  ⟨3605608,3882998⟩,
  ⟨3605557,3882951⟩,
  ⟨3605506,3882904⟩,
  ⟨3605455,3882857⟩,
  ⟨3605404,3882810⟩,
  ⟨3605353,3882763⟩,
  ⟨3605302,3882716⟩,
  ⟨3605251,3882669⟩,
  ⟨3605201,3882622⟩,
  ⟨3605150,3882575⟩,
  ⟨3605099,3882528⟩,
  ⟨3605048,3882481⟩,
  ⟨3604997,3882434⟩,
  ⟨3604946,3882387⟩,
  ⟨3604895,3882340⟩,
  ⟨3604844,3882293⟩,
  ⟨3604793,3882246⟩,
  ⟨3604743,3882199⟩,
  ⟨3604692,3882152⟩,
  ⟨3604641,3882105⟩,
  ⟨3604590,3882058⟩,
  ⟨3604539,3882012⟩,
  ⟨3604488,3881965⟩
]

theorem screenA353500Block10336_10368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10336 screenA353500Boundary10368 screenA353500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10336 screenA353500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10368_10400 : List CellEndpoint := [
  ⟨3604437,3881918⟩,
  ⟨3604386,3881871⟩,
  ⟨3604336,3881824⟩,
  ⟨3604285,3881777⟩,
  ⟨3604234,3881730⟩,
  ⟨3604183,3881683⟩,
  ⟨3604132,3881636⟩,
  ⟨3604081,3881590⟩,
  ⟨3604031,3881543⟩,
  ⟨3603980,3881496⟩,
  ⟨3603929,3881449⟩,
  ⟨3603878,3881402⟩,
  ⟨3603827,3881355⟩,
  ⟨3603776,3881308⟩,
  ⟨3603726,3881262⟩,
  ⟨3603675,3881215⟩,
  ⟨3603624,3881168⟩,
  ⟨3603573,3881121⟩,
  ⟨3603523,3881074⟩,
  ⟨3603472,3881027⟩,
  ⟨3603421,3880981⟩,
  ⟨3603370,3880934⟩,
  ⟨3603319,3880887⟩,
  ⟨3603269,3880840⟩,
  ⟨3603218,3880793⟩,
  ⟨3603167,3880747⟩,
  ⟨3603116,3880700⟩,
  ⟨3603066,3880653⟩,
  ⟨3603015,3880606⟩,
  ⟨3602964,3880559⟩,
  ⟨3602913,3880513⟩,
  ⟨3602863,3880466⟩
]

theorem screenA353500Block10368_10400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10368 screenA353500Boundary10400 screenA353500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10368 screenA353500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10400_10432 : List CellEndpoint := [
  ⟨3602812,3880419⟩,
  ⟨3602761,3880372⟩,
  ⟨3602710,3880326⟩,
  ⟨3602660,3880279⟩,
  ⟨3602609,3880232⟩,
  ⟨3602558,3880185⟩,
  ⟨3602508,3880139⟩,
  ⟨3602457,3880092⟩,
  ⟨3602406,3880045⟩,
  ⟨3602355,3879998⟩,
  ⟨3602305,3879952⟩,
  ⟨3602254,3879905⟩,
  ⟨3602203,3879858⟩,
  ⟨3602153,3879811⟩,
  ⟨3602102,3879765⟩,
  ⟨3602051,3879718⟩,
  ⟨3602001,3879671⟩,
  ⟨3601950,3879625⟩,
  ⟨3601899,3879578⟩,
  ⟨3601849,3879531⟩,
  ⟨3601798,3879484⟩,
  ⟨3601747,3879438⟩,
  ⟨3601697,3879391⟩,
  ⟨3601646,3879344⟩,
  ⟨3601596,3879298⟩,
  ⟨3601545,3879251⟩,
  ⟨3601494,3879204⟩,
  ⟨3601444,3879158⟩,
  ⟨3601393,3879111⟩,
  ⟨3601342,3879064⟩,
  ⟨3601292,3879018⟩,
  ⟨3601241,3878971⟩
]

theorem screenA353500Block10400_10432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10400 screenA353500Boundary10432 screenA353500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10400 screenA353500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10432_10464 : List CellEndpoint := [
  ⟨3601191,3878924⟩,
  ⟨3601140,3878878⟩,
  ⟨3601089,3878831⟩,
  ⟨3601039,3878785⟩,
  ⟨3600988,3878738⟩,
  ⟨3600938,3878691⟩,
  ⟨3600887,3878645⟩,
  ⟨3600837,3878598⟩,
  ⟨3600786,3878551⟩,
  ⟨3600735,3878505⟩,
  ⟨3600685,3878458⟩,
  ⟨3600634,3878412⟩,
  ⟨3600584,3878365⟩,
  ⟨3600533,3878318⟩,
  ⟨3600483,3878272⟩,
  ⟨3600432,3878225⟩,
  ⟨3600382,3878179⟩,
  ⟨3600331,3878132⟩,
  ⟨3600281,3878086⟩,
  ⟨3600230,3878039⟩,
  ⟨3600180,3877992⟩,
  ⟨3600129,3877946⟩,
  ⟨3600078,3877899⟩,
  ⟨3600028,3877853⟩,
  ⟨3599977,3877806⟩,
  ⟨3599927,3877760⟩,
  ⟨3599876,3877713⟩,
  ⟨3599826,3877667⟩,
  ⟨3599776,3877620⟩,
  ⟨3599725,3877573⟩,
  ⟨3599675,3877527⟩,
  ⟨3599624,3877480⟩
]

theorem screenA353500Block10432_10464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10432 screenA353500Boundary10464 screenA353500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10432 screenA353500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10464_10496 : List CellEndpoint := [
  ⟨3599574,3877434⟩,
  ⟨3599523,3877387⟩,
  ⟨3599473,3877341⟩,
  ⟨3599422,3877294⟩,
  ⟨3599372,3877248⟩,
  ⟨3599321,3877201⟩,
  ⟨3599271,3877155⟩,
  ⟨3599220,3877108⟩,
  ⟨3599170,3877062⟩,
  ⟨3599120,3877015⟩,
  ⟨3599069,3876969⟩,
  ⟨3599019,3876922⟩,
  ⟨3598968,3876876⟩,
  ⟨3598918,3876830⟩,
  ⟨3598867,3876783⟩,
  ⟨3598817,3876737⟩,
  ⟨3598767,3876690⟩,
  ⟨3598716,3876644⟩,
  ⟨3598666,3876597⟩,
  ⟨3598615,3876551⟩,
  ⟨3598565,3876504⟩,
  ⟨3598515,3876458⟩,
  ⟨3598464,3876412⟩,
  ⟨3598414,3876365⟩,
  ⟨3598363,3876319⟩,
  ⟨3598313,3876272⟩,
  ⟨3598263,3876226⟩,
  ⟨3598212,3876179⟩,
  ⟨3598162,3876133⟩,
  ⟨3598112,3876087⟩,
  ⟨3598061,3876040⟩,
  ⟨3598011,3875994⟩
]

theorem screenA353500Block10464_10496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10464 screenA353500Boundary10496 screenA353500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10464 screenA353500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10496_10528 : List CellEndpoint := [
  ⟨3597960,3875947⟩,
  ⟨3597910,3875901⟩,
  ⟨3597860,3875855⟩,
  ⟨3597809,3875808⟩,
  ⟨3597759,3875762⟩,
  ⟨3597709,3875715⟩,
  ⟨3597658,3875669⟩,
  ⟨3597608,3875623⟩,
  ⟨3597558,3875576⟩,
  ⟨3597507,3875530⟩,
  ⟨3597457,3875484⟩,
  ⟨3597407,3875437⟩,
  ⟨3597357,3875391⟩,
  ⟨3597306,3875345⟩,
  ⟨3597256,3875298⟩,
  ⟨3597206,3875252⟩,
  ⟨3597155,3875206⟩,
  ⟨3597105,3875159⟩,
  ⟨3597055,3875113⟩,
  ⟨3597004,3875067⟩,
  ⟨3596954,3875020⟩,
  ⟨3596904,3874974⟩,
  ⟨3596854,3874928⟩,
  ⟨3596803,3874881⟩,
  ⟨3596753,3874835⟩,
  ⟨3596703,3874789⟩,
  ⟨3596653,3874743⟩,
  ⟨3596602,3874696⟩,
  ⟨3596552,3874650⟩,
  ⟨3596502,3874604⟩,
  ⟨3596452,3874557⟩,
  ⟨3596401,3874511⟩
]

theorem screenA353500Block10496_10528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10496 screenA353500Boundary10528 screenA353500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10496 screenA353500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10528_10560 : List CellEndpoint := [
  ⟨3596351,3874465⟩,
  ⟨3596301,3874419⟩,
  ⟨3596251,3874372⟩,
  ⟨3596201,3874326⟩,
  ⟨3596150,3874280⟩,
  ⟨3596100,3874234⟩,
  ⟨3596050,3874187⟩,
  ⟨3596000,3874141⟩,
  ⟨3595950,3874095⟩,
  ⟨3595899,3874049⟩,
  ⟨3595849,3874002⟩,
  ⟨3595799,3873956⟩,
  ⟨3595749,3873910⟩,
  ⟨3595699,3873864⟩,
  ⟨3595648,3873818⟩,
  ⟨3595598,3873771⟩,
  ⟨3595548,3873725⟩,
  ⟨3595498,3873679⟩,
  ⟨3595448,3873633⟩,
  ⟨3595398,3873587⟩,
  ⟨3595347,3873540⟩,
  ⟨3595297,3873494⟩,
  ⟨3595247,3873448⟩,
  ⟨3595197,3873402⟩,
  ⟨3595147,3873356⟩,
  ⟨3595097,3873309⟩,
  ⟨3595047,3873263⟩,
  ⟨3594996,3873217⟩,
  ⟨3594946,3873171⟩,
  ⟨3594896,3873125⟩,
  ⟨3594846,3873079⟩,
  ⟨3594796,3873033⟩
]

theorem screenA353500Block10528_10560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10528 screenA353500Boundary10560 screenA353500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10528 screenA353500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10560_10592 : List CellEndpoint := [
  ⟨3594746,3872986⟩,
  ⟨3594696,3872940⟩,
  ⟨3594646,3872894⟩,
  ⟨3594596,3872848⟩,
  ⟨3594546,3872802⟩,
  ⟨3594495,3872756⟩,
  ⟨3594445,3872710⟩,
  ⟨3594395,3872664⟩,
  ⟨3594345,3872617⟩,
  ⟨3594295,3872571⟩,
  ⟨3594245,3872525⟩,
  ⟨3594195,3872479⟩,
  ⟨3594145,3872433⟩,
  ⟨3594095,3872387⟩,
  ⟨3594045,3872341⟩,
  ⟨3593995,3872295⟩,
  ⟨3593945,3872249⟩,
  ⟨3593895,3872203⟩,
  ⟨3593845,3872156⟩,
  ⟨3593795,3872110⟩,
  ⟨3593745,3872064⟩,
  ⟨3593695,3872018⟩,
  ⟨3593645,3871972⟩,
  ⟨3593595,3871926⟩,
  ⟨3593545,3871880⟩,
  ⟨3593495,3871834⟩,
  ⟨3593445,3871788⟩,
  ⟨3593395,3871742⟩,
  ⟨3593345,3871696⟩,
  ⟨3593295,3871650⟩,
  ⟨3593245,3871604⟩,
  ⟨3593195,3871558⟩
]

theorem screenA353500Block10560_10592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10560 screenA353500Boundary10592 screenA353500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10560 screenA353500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10592_10624 : List CellEndpoint := [
  ⟨3593145,3871512⟩,
  ⟨3593095,3871466⟩,
  ⟨3593045,3871420⟩,
  ⟨3592995,3871374⟩,
  ⟨3592945,3871328⟩,
  ⟨3592895,3871282⟩,
  ⟨3592845,3871236⟩,
  ⟨3592795,3871190⟩,
  ⟨3592745,3871144⟩,
  ⟨3592695,3871098⟩,
  ⟨3592645,3871052⟩,
  ⟨3592595,3871006⟩,
  ⟨3592545,3870960⟩,
  ⟨3592495,3870914⟩,
  ⟨3592445,3870868⟩,
  ⟨3592395,3870822⟩,
  ⟨3592345,3870776⟩,
  ⟨3592296,3870730⟩,
  ⟨3592246,3870684⟩,
  ⟨3592196,3870638⟩,
  ⟨3592146,3870592⟩,
  ⟨3592096,3870546⟩,
  ⟨3592046,3870500⟩,
  ⟨3591996,3870454⟩,
  ⟨3591946,3870409⟩,
  ⟨3591896,3870363⟩,
  ⟨3591846,3870317⟩,
  ⟨3591797,3870271⟩,
  ⟨3591747,3870225⟩,
  ⟨3591697,3870179⟩,
  ⟨3591647,3870133⟩,
  ⟨3591597,3870087⟩
]

theorem screenA353500Block10592_10624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10592 screenA353500Boundary10624 screenA353500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10592 screenA353500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10624_10656 : List CellEndpoint := [
  ⟨3591547,3870041⟩,
  ⟨3591497,3869995⟩,
  ⟨3591448,3869949⟩,
  ⟨3591398,3869904⟩,
  ⟨3591348,3869858⟩,
  ⟨3591298,3869812⟩,
  ⟨3591248,3869766⟩,
  ⟨3591198,3869720⟩,
  ⟨3591148,3869674⟩,
  ⟨3591099,3869628⟩,
  ⟨3591049,3869583⟩,
  ⟨3590999,3869537⟩,
  ⟨3590949,3869491⟩,
  ⟨3590899,3869445⟩,
  ⟨3590850,3869399⟩,
  ⟨3590800,3869353⟩,
  ⟨3590750,3869307⟩,
  ⟨3590700,3869262⟩,
  ⟨3590650,3869216⟩,
  ⟨3590601,3869170⟩,
  ⟨3590551,3869124⟩,
  ⟨3590501,3869078⟩,
  ⟨3590451,3869033⟩,
  ⟨3590402,3868987⟩,
  ⟨3590352,3868941⟩,
  ⟨3590302,3868895⟩,
  ⟨3590252,3868849⟩,
  ⟨3590202,3868804⟩,
  ⟨3590153,3868758⟩,
  ⟨3590103,3868712⟩,
  ⟨3590053,3868666⟩,
  ⟨3590003,3868620⟩
]

theorem screenA353500Block10624_10656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10624 screenA353500Boundary10656 screenA353500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10624 screenA353500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10656_10688 : List CellEndpoint := [
  ⟨3589954,3868575⟩,
  ⟨3589904,3868529⟩,
  ⟨3589854,3868483⟩,
  ⟨3589805,3868437⟩,
  ⟨3589755,3868392⟩,
  ⟨3589705,3868346⟩,
  ⟨3589655,3868300⟩,
  ⟨3589606,3868254⟩,
  ⟨3589556,3868209⟩,
  ⟨3589506,3868163⟩,
  ⟨3589457,3868117⟩,
  ⟨3589407,3868071⟩,
  ⟨3589357,3868026⟩,
  ⟨3589308,3867980⟩,
  ⟨3589258,3867934⟩,
  ⟨3589208,3867888⟩,
  ⟨3589159,3867843⟩,
  ⟨3589109,3867797⟩,
  ⟨3589059,3867751⟩,
  ⟨3589010,3867706⟩,
  ⟨3588960,3867660⟩,
  ⟨3588910,3867614⟩,
  ⟨3588861,3867569⟩,
  ⟨3588811,3867523⟩,
  ⟨3588761,3867477⟩,
  ⟨3588712,3867431⟩,
  ⟨3588662,3867386⟩,
  ⟨3588612,3867340⟩,
  ⟨3588563,3867294⟩,
  ⟨3588513,3867249⟩,
  ⟨3588463,3867203⟩,
  ⟨3588414,3867158⟩
]

theorem screenA353500Block10656_10688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10656 screenA353500Boundary10688 screenA353500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10656 screenA353500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10688_10720 : List CellEndpoint := [
  ⟨3588364,3867112⟩,
  ⟨3588315,3867066⟩,
  ⟨3588265,3867021⟩,
  ⟨3588215,3866975⟩,
  ⟨3588166,3866929⟩,
  ⟨3588116,3866884⟩,
  ⟨3588067,3866838⟩,
  ⟨3588017,3866792⟩,
  ⟨3587967,3866747⟩,
  ⟨3587918,3866701⟩,
  ⟨3587868,3866656⟩,
  ⟨3587819,3866610⟩,
  ⟨3587769,3866564⟩,
  ⟨3587720,3866519⟩,
  ⟨3587670,3866473⟩,
  ⟨3587620,3866428⟩,
  ⟨3587571,3866382⟩,
  ⟨3587521,3866336⟩,
  ⟨3587472,3866291⟩,
  ⟨3587422,3866245⟩,
  ⟨3587373,3866200⟩,
  ⟨3587323,3866154⟩,
  ⟨3587274,3866108⟩,
  ⟨3587224,3866063⟩,
  ⟨3587174,3866017⟩,
  ⟨3587125,3865972⟩,
  ⟨3587075,3865926⟩,
  ⟨3587026,3865881⟩,
  ⟨3586976,3865835⟩,
  ⟨3586927,3865790⟩,
  ⟨3586877,3865744⟩,
  ⟨3586828,3865698⟩
]

theorem screenA353500Block10688_10720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10688 screenA353500Boundary10720 screenA353500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10688 screenA353500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10720_10752 : List CellEndpoint := [
  ⟨3586778,3865653⟩,
  ⟨3586729,3865607⟩,
  ⟨3586679,3865562⟩,
  ⟨3586630,3865516⟩,
  ⟨3586580,3865471⟩,
  ⟨3586531,3865425⟩,
  ⟨3586481,3865380⟩,
  ⟨3586432,3865334⟩,
  ⟨3586382,3865289⟩,
  ⟨3586333,3865243⟩,
  ⟨3586284,3865198⟩,
  ⟨3586234,3865152⟩,
  ⟨3586185,3865107⟩,
  ⟨3586135,3865061⟩,
  ⟨3586086,3865016⟩,
  ⟨3586036,3864970⟩,
  ⟨3585987,3864925⟩,
  ⟨3585937,3864880⟩,
  ⟨3585888,3864834⟩,
  ⟨3585839,3864789⟩,
  ⟨3585789,3864743⟩,
  ⟨3585740,3864698⟩,
  ⟨3585690,3864652⟩,
  ⟨3585641,3864607⟩,
  ⟨3585591,3864561⟩,
  ⟨3585542,3864516⟩,
  ⟨3585493,3864470⟩,
  ⟨3585443,3864425⟩,
  ⟨3585394,3864380⟩,
  ⟨3585344,3864334⟩,
  ⟨3585295,3864289⟩,
  ⟨3585246,3864243⟩
]

theorem screenA353500Block10720_10752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10720 screenA353500Boundary10752 screenA353500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10720 screenA353500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10240_10304 : List CellEndpoint := screenA353500Rows10240_10272++screenA353500Rows10272_10304
theorem screenA353500Block10240_10304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary10304 screenA353500Rows10240_10304 :=
  screenA353500Block10240_10272.append screenA353500Block10272_10304

def screenA353500Rows10304_10368 : List CellEndpoint := screenA353500Rows10304_10336++screenA353500Rows10336_10368
theorem screenA353500Block10304_10368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10304 screenA353500Boundary10368 screenA353500Rows10304_10368 :=
  screenA353500Block10304_10336.append screenA353500Block10336_10368

def screenA353500Rows10240_10368 : List CellEndpoint := screenA353500Rows10240_10304++screenA353500Rows10304_10368
theorem screenA353500Block10240_10368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary10368 screenA353500Rows10240_10368 :=
  screenA353500Block10240_10304.append screenA353500Block10304_10368

def screenA353500Rows10368_10432 : List CellEndpoint := screenA353500Rows10368_10400++screenA353500Rows10400_10432
theorem screenA353500Block10368_10432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10368 screenA353500Boundary10432 screenA353500Rows10368_10432 :=
  screenA353500Block10368_10400.append screenA353500Block10400_10432

def screenA353500Rows10432_10496 : List CellEndpoint := screenA353500Rows10432_10464++screenA353500Rows10464_10496
theorem screenA353500Block10432_10496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10432 screenA353500Boundary10496 screenA353500Rows10432_10496 :=
  screenA353500Block10432_10464.append screenA353500Block10464_10496

def screenA353500Rows10368_10496 : List CellEndpoint := screenA353500Rows10368_10432++screenA353500Rows10432_10496
theorem screenA353500Block10368_10496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10368 screenA353500Boundary10496 screenA353500Rows10368_10496 :=
  screenA353500Block10368_10432.append screenA353500Block10432_10496

def screenA353500Rows10240_10496 : List CellEndpoint := screenA353500Rows10240_10368++screenA353500Rows10368_10496
theorem screenA353500Block10240_10496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary10496 screenA353500Rows10240_10496 :=
  screenA353500Block10240_10368.append screenA353500Block10368_10496

def screenA353500Rows10496_10560 : List CellEndpoint := screenA353500Rows10496_10528++screenA353500Rows10528_10560
theorem screenA353500Block10496_10560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10496 screenA353500Boundary10560 screenA353500Rows10496_10560 :=
  screenA353500Block10496_10528.append screenA353500Block10528_10560

def screenA353500Rows10560_10624 : List CellEndpoint := screenA353500Rows10560_10592++screenA353500Rows10592_10624
theorem screenA353500Block10560_10624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10560 screenA353500Boundary10624 screenA353500Rows10560_10624 :=
  screenA353500Block10560_10592.append screenA353500Block10592_10624

def screenA353500Rows10496_10624 : List CellEndpoint := screenA353500Rows10496_10560++screenA353500Rows10560_10624
theorem screenA353500Block10496_10624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10496 screenA353500Boundary10624 screenA353500Rows10496_10624 :=
  screenA353500Block10496_10560.append screenA353500Block10560_10624

def screenA353500Rows10624_10688 : List CellEndpoint := screenA353500Rows10624_10656++screenA353500Rows10656_10688
theorem screenA353500Block10624_10688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10624 screenA353500Boundary10688 screenA353500Rows10624_10688 :=
  screenA353500Block10624_10656.append screenA353500Block10656_10688

def screenA353500Rows10688_10752 : List CellEndpoint := screenA353500Rows10688_10720++screenA353500Rows10720_10752
theorem screenA353500Block10688_10752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10688 screenA353500Boundary10752 screenA353500Rows10688_10752 :=
  screenA353500Block10688_10720.append screenA353500Block10720_10752

def screenA353500Rows10624_10752 : List CellEndpoint := screenA353500Rows10624_10688++screenA353500Rows10688_10752
theorem screenA353500Block10624_10752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10624 screenA353500Boundary10752 screenA353500Rows10624_10752 :=
  screenA353500Block10624_10688.append screenA353500Block10688_10752

def screenA353500Rows10496_10752 : List CellEndpoint := screenA353500Rows10496_10624++screenA353500Rows10624_10752
theorem screenA353500Block10496_10752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10496 screenA353500Boundary10752 screenA353500Rows10496_10752 :=
  screenA353500Block10496_10624.append screenA353500Block10624_10752

def screenA353500Rows10240_10752 : List CellEndpoint := screenA353500Rows10240_10496++screenA353500Rows10496_10752
theorem screenA353500Block10240_10752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary10752 screenA353500Rows10240_10752 :=
  screenA353500Block10240_10496.append screenA353500Block10496_10752

end V8.RealModel.ScreenGrid
