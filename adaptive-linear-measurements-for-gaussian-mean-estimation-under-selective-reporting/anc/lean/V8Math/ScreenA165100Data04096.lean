import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows04096_04128 : List CellEndpoint := [
  ⟨3872121,4132115⟩,
  ⟨3872002,4132003⟩,
  ⟨3871883,4131890⟩,
  ⟨3871764,4131778⟩,
  ⟨3871645,4131666⟩,
  ⟨3871527,4131554⟩,
  ⟨3871408,4131442⟩,
  ⟨3871289,4131330⟩,
  ⟨3871170,4131218⟩,
  ⟨3871051,4131106⟩,
  ⟨3870933,4130994⟩,
  ⟨3870814,4130882⟩,
  ⟨3870695,4130770⟩,
  ⟨3870577,4130658⟩,
  ⟨3870458,4130546⟩,
  ⟨3870339,4130434⟩,
  ⟨3870221,4130323⟩,
  ⟨3870102,4130211⟩,
  ⟨3869984,4130099⟩,
  ⟨3869865,4129987⟩,
  ⟨3869747,4129876⟩,
  ⟨3869628,4129764⟩,
  ⟨3869510,4129652⟩,
  ⟨3869391,4129540⟩,
  ⟨3869273,4129429⟩,
  ⟨3869155,4129317⟩,
  ⟨3869036,4129206⟩,
  ⟨3868918,4129094⟩,
  ⟨3868800,4128983⟩,
  ⟨3868682,4128871⟩,
  ⟨3868563,4128760⟩,
  ⟨3868445,4128648⟩
]

theorem screenA165100Block04096_04128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary04128 screenA165100Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4096 screenA165100Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04128_04160 : List CellEndpoint := [
  ⟨3868327,4128537⟩,
  ⟨3868209,4128425⟩,
  ⟨3868091,4128314⟩,
  ⟨3867973,4128203⟩,
  ⟨3867855,4128091⟩,
  ⟨3867737,4127980⟩,
  ⟨3867619,4127869⟩,
  ⟨3867501,4127757⟩,
  ⟨3867383,4127646⟩,
  ⟨3867265,4127535⟩,
  ⟨3867147,4127424⟩,
  ⟨3867029,4127313⟩,
  ⟨3866911,4127201⟩,
  ⟨3866793,4127090⟩,
  ⟨3866675,4126979⟩,
  ⟨3866558,4126868⟩,
  ⟨3866440,4126757⟩,
  ⟨3866322,4126646⟩,
  ⟨3866204,4126535⟩,
  ⟨3866087,4126424⟩,
  ⟨3865969,4126313⟩,
  ⟨3865851,4126202⟩,
  ⟨3865734,4126091⟩,
  ⟨3865616,4125980⟩,
  ⟨3865499,4125870⟩,
  ⟨3865381,4125759⟩,
  ⟨3865263,4125648⟩,
  ⟨3865146,4125537⟩,
  ⟨3865028,4125426⟩,
  ⟨3864911,4125316⟩,
  ⟨3864794,4125205⟩,
  ⟨3864676,4125094⟩
]

theorem screenA165100Block04128_04160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04128 screenA165100Boundary04160 screenA165100Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4128 screenA165100Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04160_04192 : List CellEndpoint := [
  ⟨3864559,4124984⟩,
  ⟨3864442,4124873⟩,
  ⟨3864324,4124762⟩,
  ⟨3864207,4124652⟩,
  ⟨3864090,4124541⟩,
  ⟨3863972,4124431⟩,
  ⟨3863855,4124320⟩,
  ⟨3863738,4124210⟩,
  ⟨3863621,4124099⟩,
  ⟨3863504,4123989⟩,
  ⟨3863387,4123878⟩,
  ⟨3863269,4123768⟩,
  ⟨3863152,4123657⟩,
  ⟨3863035,4123547⟩,
  ⟨3862918,4123437⟩,
  ⟨3862801,4123326⟩,
  ⟨3862684,4123216⟩,
  ⟨3862567,4123106⟩,
  ⟨3862451,4122996⟩,
  ⟨3862334,4122885⟩,
  ⟨3862217,4122775⟩,
  ⟨3862100,4122665⟩,
  ⟨3861983,4122555⟩,
  ⟨3861866,4122445⟩,
  ⟨3861750,4122335⟩,
  ⟨3861633,4122225⟩,
  ⟨3861516,4122115⟩,
  ⟨3861399,4122005⟩,
  ⟨3861283,4121895⟩,
  ⟨3861166,4121785⟩,
  ⟨3861049,4121675⟩,
  ⟨3860933,4121565⟩
]

theorem screenA165100Block04160_04192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04160 screenA165100Boundary04192 screenA165100Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4160 screenA165100Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04192_04224 : List CellEndpoint := [
  ⟨3860816,4121455⟩,
  ⟨3860700,4121345⟩,
  ⟨3860583,4121235⟩,
  ⟨3860467,4121125⟩,
  ⟨3860350,4121016⟩,
  ⟨3860234,4120906⟩,
  ⟨3860117,4120796⟩,
  ⟨3860001,4120686⟩,
  ⟨3859885,4120577⟩,
  ⟨3859768,4120467⟩,
  ⟨3859652,4120357⟩,
  ⟨3859536,4120248⟩,
  ⟨3859419,4120138⟩,
  ⟨3859303,4120028⟩,
  ⟨3859187,4119919⟩,
  ⟨3859071,4119809⟩,
  ⟨3858954,4119700⟩,
  ⟨3858838,4119590⟩,
  ⟨3858722,4119481⟩,
  ⟨3858606,4119371⟩,
  ⟨3858490,4119262⟩,
  ⟨3858374,4119152⟩,
  ⟨3858258,4119043⟩,
  ⟨3858142,4118934⟩,
  ⟨3858026,4118824⟩,
  ⟨3857910,4118715⟩,
  ⟨3857794,4118606⟩,
  ⟨3857678,4118496⟩,
  ⟨3857562,4118387⟩,
  ⟨3857446,4118278⟩,
  ⟨3857330,4118169⟩,
  ⟨3857215,4118059⟩
]

theorem screenA165100Block04192_04224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04192 screenA165100Boundary04224 screenA165100Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4192 screenA165100Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04224_04256 : List CellEndpoint := [
  ⟨3857099,4117950⟩,
  ⟨3856983,4117841⟩,
  ⟨3856867,4117732⟩,
  ⟨3856752,4117623⟩,
  ⟨3856636,4117514⟩,
  ⟨3856520,4117405⟩,
  ⟨3856405,4117296⟩,
  ⟨3856289,4117187⟩,
  ⟨3856173,4117078⟩,
  ⟨3856058,4116969⟩,
  ⟨3855942,4116860⟩,
  ⟨3855827,4116751⟩,
  ⟨3855711,4116642⟩,
  ⟨3855596,4116533⟩,
  ⟨3855480,4116425⟩,
  ⟨3855365,4116316⟩,
  ⟨3855249,4116207⟩,
  ⟨3855134,4116098⟩,
  ⟨3855019,4115990⟩,
  ⟨3854903,4115881⟩,
  ⟨3854788,4115772⟩,
  ⟨3854673,4115663⟩,
  ⟨3854558,4115555⟩,
  ⟨3854442,4115446⟩,
  ⟨3854327,4115338⟩,
  ⟨3854212,4115229⟩,
  ⟨3854097,4115120⟩,
  ⟨3853982,4115012⟩,
  ⟨3853866,4114903⟩,
  ⟨3853751,4114795⟩,
  ⟨3853636,4114686⟩,
  ⟨3853521,4114578⟩
]

theorem screenA165100Block04224_04256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04224 screenA165100Boundary04256 screenA165100Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4224 screenA165100Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04256_04288 : List CellEndpoint := [
  ⟨3853406,4114470⟩,
  ⟨3853291,4114361⟩,
  ⟨3853176,4114253⟩,
  ⟨3853061,4114144⟩,
  ⟨3852946,4114036⟩,
  ⟨3852832,4113928⟩,
  ⟨3852717,4113820⟩,
  ⟨3852602,4113711⟩,
  ⟨3852487,4113603⟩,
  ⟨3852372,4113495⟩,
  ⟨3852257,4113387⟩,
  ⟨3852143,4113278⟩,
  ⟨3852028,4113170⟩,
  ⟨3851913,4113062⟩,
  ⟨3851798,4112954⟩,
  ⟨3851684,4112846⟩,
  ⟨3851569,4112738⟩,
  ⟨3851455,4112630⟩,
  ⟨3851340,4112522⟩,
  ⟨3851225,4112414⟩,
  ⟨3851111,4112306⟩,
  ⟨3850996,4112198⟩,
  ⟨3850882,4112090⟩,
  ⟨3850767,4111982⟩,
  ⟨3850653,4111874⟩,
  ⟨3850538,4111767⟩,
  ⟨3850424,4111659⟩,
  ⟨3850310,4111551⟩,
  ⟨3850195,4111443⟩,
  ⟨3850081,4111335⟩,
  ⟨3849967,4111228⟩,
  ⟨3849852,4111120⟩
]

theorem screenA165100Block04256_04288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04256 screenA165100Boundary04288 screenA165100Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4256 screenA165100Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04288_04320 : List CellEndpoint := [
  ⟨3849738,4111012⟩,
  ⟨3849624,4110905⟩,
  ⟨3849510,4110797⟩,
  ⟨3849395,4110689⟩,
  ⟨3849281,4110582⟩,
  ⟨3849167,4110474⟩,
  ⟨3849053,4110367⟩,
  ⟨3848939,4110259⟩,
  ⟨3848825,4110152⟩,
  ⟨3848711,4110044⟩,
  ⟨3848597,4109937⟩,
  ⟨3848483,4109829⟩,
  ⟨3848369,4109722⟩,
  ⟨3848255,4109614⟩,
  ⟨3848141,4109507⟩,
  ⟨3848027,4109400⟩,
  ⟨3847913,4109292⟩,
  ⟨3847799,4109185⟩,
  ⟨3847685,4109078⟩,
  ⟨3847572,4108970⟩,
  ⟨3847458,4108863⟩,
  ⟨3847344,4108756⟩,
  ⟨3847230,4108649⟩,
  ⟨3847117,4108542⟩,
  ⟨3847003,4108434⟩,
  ⟨3846889,4108327⟩,
  ⟨3846776,4108220⟩,
  ⟨3846662,4108113⟩,
  ⟨3846548,4108006⟩,
  ⟨3846435,4107899⟩,
  ⟨3846321,4107792⟩,
  ⟨3846208,4107685⟩
]

theorem screenA165100Block04288_04320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04288 screenA165100Boundary04320 screenA165100Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4288 screenA165100Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04320_04352 : List CellEndpoint := [
  ⟨3846094,4107578⟩,
  ⟨3845981,4107471⟩,
  ⟨3845867,4107364⟩,
  ⟨3845754,4107257⟩,
  ⟨3845640,4107150⟩,
  ⟨3845527,4107043⟩,
  ⟨3845414,4106937⟩,
  ⟨3845300,4106830⟩,
  ⟨3845187,4106723⟩,
  ⟨3845074,4106616⟩,
  ⟨3844960,4106509⟩,
  ⟨3844847,4106403⟩,
  ⟨3844734,4106296⟩,
  ⟨3844621,4106189⟩,
  ⟨3844507,4106083⟩,
  ⟨3844394,4105976⟩,
  ⟨3844281,4105869⟩,
  ⟨3844168,4105763⟩,
  ⟨3844055,4105656⟩,
  ⟨3843942,4105550⟩,
  ⟨3843829,4105443⟩,
  ⟨3843716,4105337⟩,
  ⟨3843603,4105230⟩,
  ⟨3843490,4105124⟩,
  ⟨3843377,4105017⟩,
  ⟨3843264,4104911⟩,
  ⟨3843151,4104804⟩,
  ⟨3843038,4104698⟩,
  ⟨3842925,4104592⟩,
  ⟨3842812,4104485⟩,
  ⟨3842699,4104379⟩,
  ⟨3842587,4104273⟩
]

theorem screenA165100Block04320_04352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04320 screenA165100Boundary04352 screenA165100Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4320 screenA165100Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04352_04384 : List CellEndpoint := [
  ⟨3842474,4104167⟩,
  ⟨3842361,4104060⟩,
  ⟨3842248,4103954⟩,
  ⟨3842136,4103848⟩,
  ⟨3842023,4103742⟩,
  ⟨3841910,4103635⟩,
  ⟨3841798,4103529⟩,
  ⟨3841685,4103423⟩,
  ⟨3841572,4103317⟩,
  ⟨3841460,4103211⟩,
  ⟨3841347,4103105⟩,
  ⟨3841235,4102999⟩,
  ⟨3841122,4102893⟩,
  ⟨3841010,4102787⟩,
  ⟨3840897,4102681⟩,
  ⟨3840785,4102575⟩,
  ⟨3840673,4102469⟩,
  ⟨3840560,4102363⟩,
  ⟨3840448,4102257⟩,
  ⟨3840335,4102152⟩,
  ⟨3840223,4102046⟩,
  ⟨3840111,4101940⟩,
  ⟨3839999,4101834⟩,
  ⟨3839886,4101728⟩,
  ⟨3839774,4101623⟩,
  ⟨3839662,4101517⟩,
  ⟨3839550,4101411⟩,
  ⟨3839438,4101306⟩,
  ⟨3839325,4101200⟩,
  ⟨3839213,4101094⟩,
  ⟨3839101,4100989⟩,
  ⟨3838989,4100883⟩
]

theorem screenA165100Block04352_04384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04352 screenA165100Boundary04384 screenA165100Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4352 screenA165100Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04384_04416 : List CellEndpoint := [
  ⟨3838877,4100777⟩,
  ⟨3838765,4100672⟩,
  ⟨3838653,4100566⟩,
  ⟨3838541,4100461⟩,
  ⟨3838429,4100355⟩,
  ⟨3838317,4100250⟩,
  ⟨3838205,4100145⟩,
  ⟨3838093,4100039⟩,
  ⟨3837981,4099934⟩,
  ⟨3837870,4099828⟩,
  ⟨3837758,4099723⟩,
  ⟨3837646,4099618⟩,
  ⟨3837534,4099512⟩,
  ⟨3837422,4099407⟩,
  ⟨3837311,4099302⟩,
  ⟨3837199,4099197⟩,
  ⟨3837087,4099091⟩,
  ⟨3836976,4098986⟩,
  ⟨3836864,4098881⟩,
  ⟨3836752,4098776⟩,
  ⟨3836641,4098671⟩,
  ⟨3836529,4098565⟩,
  ⟨3836418,4098460⟩,
  ⟨3836306,4098355⟩,
  ⟨3836195,4098250⟩,
  ⟨3836083,4098145⟩,
  ⟨3835972,4098040⟩,
  ⟨3835860,4097935⟩,
  ⟨3835749,4097830⟩,
  ⟨3835637,4097725⟩,
  ⟨3835526,4097620⟩,
  ⟨3835415,4097515⟩
]

theorem screenA165100Block04384_04416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04384 screenA165100Boundary04416 screenA165100Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4384 screenA165100Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04416_04448 : List CellEndpoint := [
  ⟨3835303,4097411⟩,
  ⟨3835192,4097306⟩,
  ⟨3835081,4097201⟩,
  ⟨3834970,4097096⟩,
  ⟨3834858,4096991⟩,
  ⟨3834747,4096886⟩,
  ⟨3834636,4096782⟩,
  ⟨3834525,4096677⟩,
  ⟨3834414,4096572⟩,
  ⟨3834302,4096468⟩,
  ⟨3834191,4096363⟩,
  ⟨3834080,4096258⟩,
  ⟨3833969,4096154⟩,
  ⟨3833858,4096049⟩,
  ⟨3833747,4095944⟩,
  ⟨3833636,4095840⟩,
  ⟨3833525,4095735⟩,
  ⟨3833414,4095631⟩,
  ⟨3833303,4095526⟩,
  ⟨3833192,4095422⟩,
  ⟨3833081,4095317⟩,
  ⟨3832971,4095213⟩,
  ⟨3832860,4095109⟩,
  ⟨3832749,4095004⟩,
  ⟨3832638,4094900⟩,
  ⟨3832527,4094795⟩,
  ⟨3832417,4094691⟩,
  ⟨3832306,4094587⟩,
  ⟨3832195,4094482⟩,
  ⟨3832084,4094378⟩,
  ⟨3831974,4094274⟩,
  ⟨3831863,4094170⟩
]

theorem screenA165100Block04416_04448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04416 screenA165100Boundary04448 screenA165100Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4416 screenA165100Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04448_04480 : List CellEndpoint := [
  ⟨3831752,4094066⟩,
  ⟨3831642,4093961⟩,
  ⟨3831531,4093857⟩,
  ⟨3831421,4093753⟩,
  ⟨3831310,4093649⟩,
  ⟨3831200,4093545⟩,
  ⟨3831089,4093441⟩,
  ⟨3830979,4093337⟩,
  ⟨3830868,4093233⟩,
  ⟨3830758,4093129⟩,
  ⟨3830647,4093025⟩,
  ⟨3830537,4092921⟩,
  ⟨3830427,4092817⟩,
  ⟨3830316,4092713⟩,
  ⟨3830206,4092609⟩,
  ⟨3830096,4092505⟩,
  ⟨3829985,4092401⟩,
  ⟨3829875,4092297⟩,
  ⟨3829765,4092193⟩,
  ⟨3829655,4092090⟩,
  ⟨3829545,4091986⟩,
  ⟨3829434,4091882⟩,
  ⟨3829324,4091778⟩,
  ⟨3829214,4091675⟩,
  ⟨3829104,4091571⟩,
  ⟨3828994,4091467⟩,
  ⟨3828884,4091364⟩,
  ⟨3828774,4091260⟩,
  ⟨3828664,4091156⟩,
  ⟨3828554,4091053⟩,
  ⟨3828444,4090949⟩,
  ⟨3828334,4090846⟩
]

theorem screenA165100Block04448_04480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04448 screenA165100Boundary04480 screenA165100Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4448 screenA165100Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04480_04512 : List CellEndpoint := [
  ⟨3828224,4090742⟩,
  ⟨3828114,4090638⟩,
  ⟨3828004,4090535⟩,
  ⟨3827894,4090431⟩,
  ⟨3827785,4090328⟩,
  ⟨3827675,4090225⟩,
  ⟨3827565,4090121⟩,
  ⟨3827455,4090018⟩,
  ⟨3827345,4089914⟩,
  ⟨3827236,4089811⟩,
  ⟨3827126,4089708⟩,
  ⟨3827016,4089604⟩,
  ⟨3826907,4089501⟩,
  ⟨3826797,4089398⟩,
  ⟨3826687,4089295⟩,
  ⟨3826578,4089191⟩,
  ⟨3826468,4089088⟩,
  ⟨3826359,4088985⟩,
  ⟨3826249,4088882⟩,
  ⟨3826140,4088779⟩,
  ⟨3826030,4088676⟩,
  ⟨3825921,4088572⟩,
  ⟨3825811,4088469⟩,
  ⟨3825702,4088366⟩,
  ⟨3825592,4088263⟩,
  ⟨3825483,4088160⟩,
  ⟨3825373,4088057⟩,
  ⟨3825264,4087954⟩,
  ⟨3825155,4087851⟩,
  ⟨3825046,4087748⟩,
  ⟨3824936,4087645⟩,
  ⟨3824827,4087543⟩
]

theorem screenA165100Block04480_04512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04480 screenA165100Boundary04512 screenA165100Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4480 screenA165100Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04512_04544 : List CellEndpoint := [
  ⟨3824718,4087440⟩,
  ⟨3824609,4087337⟩,
  ⟨3824499,4087234⟩,
  ⟨3824390,4087131⟩,
  ⟨3824281,4087028⟩,
  ⟨3824172,4086926⟩,
  ⟨3824063,4086823⟩,
  ⟨3823954,4086720⟩,
  ⟨3823845,4086617⟩,
  ⟨3823736,4086515⟩,
  ⟨3823627,4086412⟩,
  ⟨3823518,4086309⟩,
  ⟨3823409,4086207⟩,
  ⟨3823300,4086104⟩,
  ⟨3823191,4086002⟩,
  ⟨3823082,4085899⟩,
  ⟨3822973,4085796⟩,
  ⟨3822864,4085694⟩,
  ⟨3822755,4085591⟩,
  ⟨3822646,4085489⟩,
  ⟨3822537,4085386⟩,
  ⟨3822429,4085284⟩,
  ⟨3822320,4085182⟩,
  ⟨3822211,4085079⟩,
  ⟨3822102,4084977⟩,
  ⟨3821994,4084874⟩,
  ⟨3821885,4084772⟩,
  ⟨3821776,4084670⟩,
  ⟨3821668,4084567⟩,
  ⟨3821559,4084465⟩,
  ⟨3821450,4084363⟩,
  ⟨3821342,4084261⟩
]

theorem screenA165100Block04512_04544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04512 screenA165100Boundary04544 screenA165100Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4512 screenA165100Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04544_04576 : List CellEndpoint := [
  ⟨3821233,4084158⟩,
  ⟨3821125,4084056⟩,
  ⟨3821016,4083954⟩,
  ⟨3820908,4083852⟩,
  ⟨3820799,4083750⟩,
  ⟨3820691,4083647⟩,
  ⟨3820582,4083545⟩,
  ⟨3820474,4083443⟩,
  ⟨3820366,4083341⟩,
  ⟨3820257,4083239⟩,
  ⟨3820149,4083137⟩,
  ⟨3820041,4083035⟩,
  ⟨3819932,4082933⟩,
  ⟨3819824,4082831⟩,
  ⟨3819716,4082729⟩,
  ⟨3819607,4082627⟩,
  ⟨3819499,4082525⟩,
  ⟨3819391,4082424⟩,
  ⟨3819283,4082322⟩,
  ⟨3819175,4082220⟩,
  ⟨3819066,4082118⟩,
  ⟨3818958,4082016⟩,
  ⟨3818850,4081914⟩,
  ⟨3818742,4081813⟩,
  ⟨3818634,4081711⟩,
  ⟨3818526,4081609⟩,
  ⟨3818418,4081507⟩,
  ⟨3818310,4081406⟩,
  ⟨3818202,4081304⟩,
  ⟨3818094,4081202⟩,
  ⟨3817986,4081101⟩,
  ⟨3817878,4080999⟩
]

theorem screenA165100Block04544_04576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04544 screenA165100Boundary04576 screenA165100Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4544 screenA165100Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04576_04608 : List CellEndpoint := [
  ⟨3817770,4080898⟩,
  ⟨3817663,4080796⟩,
  ⟨3817555,4080695⟩,
  ⟨3817447,4080593⟩,
  ⟨3817339,4080491⟩,
  ⟨3817231,4080390⟩,
  ⟨3817124,4080289⟩,
  ⟨3817016,4080187⟩,
  ⟨3816908,4080086⟩,
  ⟨3816800,4079984⟩,
  ⟨3816693,4079883⟩,
  ⟨3816585,4079781⟩,
  ⟨3816477,4079680⟩,
  ⟨3816370,4079579⟩,
  ⟨3816262,4079477⟩,
  ⟨3816155,4079376⟩,
  ⟨3816047,4079275⟩,
  ⟨3815939,4079174⟩,
  ⟨3815832,4079072⟩,
  ⟨3815724,4078971⟩,
  ⟨3815617,4078870⟩,
  ⟨3815510,4078769⟩,
  ⟨3815402,4078668⟩,
  ⟨3815295,4078567⟩,
  ⟨3815187,4078465⟩,
  ⟨3815080,4078364⟩,
  ⟨3814973,4078263⟩,
  ⟨3814865,4078162⟩,
  ⟨3814758,4078061⟩,
  ⟨3814651,4077960⟩,
  ⟨3814543,4077859⟩,
  ⟨3814436,4077758⟩
]

theorem screenA165100Block04576_04608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04576 screenA165100Boundary04608 screenA165100Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 4576 screenA165100Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows04096_04160 : List CellEndpoint := screenA165100Rows04096_04128++screenA165100Rows04128_04160
theorem screenA165100Block04096_04160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary04160 screenA165100Rows04096_04160 :=
  screenA165100Block04096_04128.append screenA165100Block04128_04160

def screenA165100Rows04160_04224 : List CellEndpoint := screenA165100Rows04160_04192++screenA165100Rows04192_04224
theorem screenA165100Block04160_04224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04160 screenA165100Boundary04224 screenA165100Rows04160_04224 :=
  screenA165100Block04160_04192.append screenA165100Block04192_04224

def screenA165100Rows04096_04224 : List CellEndpoint := screenA165100Rows04096_04160++screenA165100Rows04160_04224
theorem screenA165100Block04096_04224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary04224 screenA165100Rows04096_04224 :=
  screenA165100Block04096_04160.append screenA165100Block04160_04224

def screenA165100Rows04224_04288 : List CellEndpoint := screenA165100Rows04224_04256++screenA165100Rows04256_04288
theorem screenA165100Block04224_04288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04224 screenA165100Boundary04288 screenA165100Rows04224_04288 :=
  screenA165100Block04224_04256.append screenA165100Block04256_04288

def screenA165100Rows04288_04352 : List CellEndpoint := screenA165100Rows04288_04320++screenA165100Rows04320_04352
theorem screenA165100Block04288_04352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04288 screenA165100Boundary04352 screenA165100Rows04288_04352 :=
  screenA165100Block04288_04320.append screenA165100Block04320_04352

def screenA165100Rows04224_04352 : List CellEndpoint := screenA165100Rows04224_04288++screenA165100Rows04288_04352
theorem screenA165100Block04224_04352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04224 screenA165100Boundary04352 screenA165100Rows04224_04352 :=
  screenA165100Block04224_04288.append screenA165100Block04288_04352

def screenA165100Rows04096_04352 : List CellEndpoint := screenA165100Rows04096_04224++screenA165100Rows04224_04352
theorem screenA165100Block04096_04352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary04352 screenA165100Rows04096_04352 :=
  screenA165100Block04096_04224.append screenA165100Block04224_04352

def screenA165100Rows04352_04416 : List CellEndpoint := screenA165100Rows04352_04384++screenA165100Rows04384_04416
theorem screenA165100Block04352_04416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04352 screenA165100Boundary04416 screenA165100Rows04352_04416 :=
  screenA165100Block04352_04384.append screenA165100Block04384_04416

def screenA165100Rows04416_04480 : List CellEndpoint := screenA165100Rows04416_04448++screenA165100Rows04448_04480
theorem screenA165100Block04416_04480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04416 screenA165100Boundary04480 screenA165100Rows04416_04480 :=
  screenA165100Block04416_04448.append screenA165100Block04448_04480

def screenA165100Rows04352_04480 : List CellEndpoint := screenA165100Rows04352_04416++screenA165100Rows04416_04480
theorem screenA165100Block04352_04480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04352 screenA165100Boundary04480 screenA165100Rows04352_04480 :=
  screenA165100Block04352_04416.append screenA165100Block04416_04480

def screenA165100Rows04480_04544 : List CellEndpoint := screenA165100Rows04480_04512++screenA165100Rows04512_04544
theorem screenA165100Block04480_04544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04480 screenA165100Boundary04544 screenA165100Rows04480_04544 :=
  screenA165100Block04480_04512.append screenA165100Block04512_04544

def screenA165100Rows04544_04608 : List CellEndpoint := screenA165100Rows04544_04576++screenA165100Rows04576_04608
theorem screenA165100Block04544_04608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04544 screenA165100Boundary04608 screenA165100Rows04544_04608 :=
  screenA165100Block04544_04576.append screenA165100Block04576_04608

def screenA165100Rows04480_04608 : List CellEndpoint := screenA165100Rows04480_04544++screenA165100Rows04544_04608
theorem screenA165100Block04480_04608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04480 screenA165100Boundary04608 screenA165100Rows04480_04608 :=
  screenA165100Block04480_04544.append screenA165100Block04544_04608

def screenA165100Rows04352_04608 : List CellEndpoint := screenA165100Rows04352_04480++screenA165100Rows04480_04608
theorem screenA165100Block04352_04608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04352 screenA165100Boundary04608 screenA165100Rows04352_04608 :=
  screenA165100Block04352_04480.append screenA165100Block04480_04608

def screenA165100Rows04096_04608 : List CellEndpoint := screenA165100Rows04096_04352++screenA165100Rows04352_04608
theorem screenA165100Block04096_04608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary04608 screenA165100Rows04096_04608 :=
  screenA165100Block04096_04352.append screenA165100Block04352_04608

end V8.RealModel.ScreenGrid
