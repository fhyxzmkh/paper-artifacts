import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows04608_04640 : List CellEndpoint := [
  ⟨3880436,4139943⟩,
  ⟨3880331,4139844⟩,
  ⟨3880225,4139744⟩,
  ⟨3880120,4139645⟩,
  ⟨3880014,4139545⟩,
  ⟨3879909,4139446⟩,
  ⟨3879803,4139346⟩,
  ⟨3879698,4139247⟩,
  ⟨3879592,4139148⟩,
  ⟨3879487,4139048⟩,
  ⟨3879382,4138949⟩,
  ⟨3879276,4138849⟩,
  ⟨3879171,4138750⟩,
  ⟨3879066,4138651⟩,
  ⟨3878960,4138551⟩,
  ⟨3878855,4138452⟩,
  ⟨3878750,4138353⟩,
  ⟨3878645,4138254⟩,
  ⟨3878540,4138154⟩,
  ⟨3878434,4138055⟩,
  ⟨3878329,4137956⟩,
  ⟨3878224,4137857⟩,
  ⟨3878119,4137758⟩,
  ⟨3878014,4137659⟩,
  ⟨3877909,4137559⟩,
  ⟨3877804,4137460⟩,
  ⟨3877699,4137361⟩,
  ⟨3877594,4137262⟩,
  ⟨3877489,4137163⟩,
  ⟨3877384,4137064⟩,
  ⟨3877279,4136965⟩,
  ⟨3877174,4136866⟩
]

theorem screenA213700Block04608_04640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04608 screenA213700Boundary04640 screenA213700Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4608 screenA213700Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04640_04672 : List CellEndpoint := [
  ⟨3877069,4136767⟩,
  ⟨3876964,4136668⟩,
  ⟨3876859,4136569⟩,
  ⟨3876754,4136470⟩,
  ⟨3876649,4136372⟩,
  ⟨3876544,4136273⟩,
  ⟨3876440,4136174⟩,
  ⟨3876335,4136075⟩,
  ⟨3876230,4135976⟩,
  ⟨3876125,4135877⟩,
  ⟨3876021,4135779⟩,
  ⟨3875916,4135680⟩,
  ⟨3875811,4135581⟩,
  ⟨3875707,4135482⟩,
  ⟨3875602,4135384⟩,
  ⟨3875497,4135285⟩,
  ⟨3875393,4135186⟩,
  ⟨3875288,4135088⟩,
  ⟨3875184,4134989⟩,
  ⟨3875079,4134891⟩,
  ⟨3874975,4134792⟩,
  ⟨3874870,4134694⟩,
  ⟨3874766,4134595⟩,
  ⟨3874661,4134496⟩,
  ⟨3874557,4134398⟩,
  ⟨3874452,4134299⟩,
  ⟨3874348,4134201⟩,
  ⟨3874243,4134103⟩,
  ⟨3874139,4134004⟩,
  ⟨3874035,4133906⟩,
  ⟨3873930,4133807⟩,
  ⟨3873826,4133709⟩
]

theorem screenA213700Block04640_04672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04640 screenA213700Boundary04672 screenA213700Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4640 screenA213700Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04672_04704 : List CellEndpoint := [
  ⟨3873722,4133611⟩,
  ⟨3873618,4133512⟩,
  ⟨3873513,4133414⟩,
  ⟨3873409,4133316⟩,
  ⟨3873305,4133217⟩,
  ⟨3873201,4133119⟩,
  ⟨3873097,4133021⟩,
  ⟨3872992,4132923⟩,
  ⟨3872888,4132825⟩,
  ⟨3872784,4132726⟩,
  ⟨3872680,4132628⟩,
  ⟨3872576,4132530⟩,
  ⟨3872472,4132432⟩,
  ⟨3872368,4132334⟩,
  ⟨3872264,4132236⟩,
  ⟨3872160,4132138⟩,
  ⟨3872056,4132040⟩,
  ⟨3871952,4131942⟩,
  ⟨3871848,4131844⟩,
  ⟨3871744,4131746⟩,
  ⟨3871640,4131648⟩,
  ⟨3871536,4131550⟩,
  ⟨3871433,4131452⟩,
  ⟨3871329,4131354⟩,
  ⟨3871225,4131256⟩,
  ⟨3871121,4131158⟩,
  ⟨3871017,4131060⟩,
  ⟨3870914,4130962⟩,
  ⟨3870810,4130865⟩,
  ⟨3870706,4130767⟩,
  ⟨3870602,4130669⟩,
  ⟨3870499,4130571⟩
]

theorem screenA213700Block04672_04704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04672 screenA213700Boundary04704 screenA213700Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4672 screenA213700Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04704_04736 : List CellEndpoint := [
  ⟨3870395,4130473⟩,
  ⟨3870292,4130376⟩,
  ⟨3870188,4130278⟩,
  ⟨3870084,4130180⟩,
  ⟨3869981,4130083⟩,
  ⟨3869877,4129985⟩,
  ⟨3869774,4129887⟩,
  ⟨3869670,4129790⟩,
  ⟨3869567,4129692⟩,
  ⟨3869463,4129595⟩,
  ⟨3869360,4129497⟩,
  ⟨3869256,4129399⟩,
  ⟨3869153,4129302⟩,
  ⟨3869049,4129204⟩,
  ⟨3868946,4129107⟩,
  ⟨3868843,4129009⟩,
  ⟨3868739,4128912⟩,
  ⟨3868636,4128815⟩,
  ⟨3868533,4128717⟩,
  ⟨3868429,4128620⟩,
  ⟨3868326,4128522⟩,
  ⟨3868223,4128425⟩,
  ⟨3868120,4128328⟩,
  ⟨3868016,4128230⟩,
  ⟨3867913,4128133⟩,
  ⟨3867810,4128036⟩,
  ⟨3867707,4127939⟩,
  ⟨3867604,4127841⟩,
  ⟨3867501,4127744⟩,
  ⟨3867398,4127647⟩,
  ⟨3867294,4127550⟩,
  ⟨3867191,4127453⟩
]

theorem screenA213700Block04704_04736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04704 screenA213700Boundary04736 screenA213700Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4704 screenA213700Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04736_04768 : List CellEndpoint := [
  ⟨3867088,4127355⟩,
  ⟨3866985,4127258⟩,
  ⟨3866882,4127161⟩,
  ⟨3866779,4127064⟩,
  ⟨3866676,4126967⟩,
  ⟨3866574,4126870⟩,
  ⟨3866471,4126773⟩,
  ⟨3866368,4126676⟩,
  ⟨3866265,4126579⟩,
  ⟨3866162,4126482⟩,
  ⟨3866059,4126385⟩,
  ⟨3865956,4126288⟩,
  ⟨3865853,4126191⟩,
  ⟨3865751,4126094⟩,
  ⟨3865648,4125997⟩,
  ⟨3865545,4125900⟩,
  ⟨3865442,4125803⟩,
  ⟨3865340,4125707⟩,
  ⟨3865237,4125610⟩,
  ⟨3865134,4125513⟩,
  ⟨3865032,4125416⟩,
  ⟨3864929,4125319⟩,
  ⟨3864826,4125223⟩,
  ⟨3864724,4125126⟩,
  ⟨3864621,4125029⟩,
  ⟨3864519,4124933⟩,
  ⟨3864416,4124836⟩,
  ⟨3864314,4124739⟩,
  ⟨3864211,4124643⟩,
  ⟨3864109,4124546⟩,
  ⟨3864006,4124449⟩,
  ⟨3863904,4124353⟩
]

theorem screenA213700Block04736_04768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04736 screenA213700Boundary04768 screenA213700Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4736 screenA213700Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04768_04800 : List CellEndpoint := [
  ⟨3863801,4124256⟩,
  ⟨3863699,4124160⟩,
  ⟨3863597,4124063⟩,
  ⟨3863494,4123967⟩,
  ⟨3863392,4123870⟩,
  ⟨3863290,4123774⟩,
  ⟨3863187,4123677⟩,
  ⟨3863085,4123581⟩,
  ⟨3862983,4123484⟩,
  ⟨3862880,4123388⟩,
  ⟨3862778,4123292⟩,
  ⟨3862676,4123195⟩,
  ⟨3862574,4123099⟩,
  ⟨3862472,4123002⟩,
  ⟨3862369,4122906⟩,
  ⟨3862267,4122810⟩,
  ⟨3862165,4122714⟩,
  ⟨3862063,4122617⟩,
  ⟨3861961,4122521⟩,
  ⟨3861859,4122425⟩,
  ⟨3861757,4122329⟩,
  ⟨3861655,4122232⟩,
  ⟨3861553,4122136⟩,
  ⟨3861451,4122040⟩,
  ⟨3861349,4121944⟩,
  ⟨3861247,4121848⟩,
  ⟨3861145,4121752⟩,
  ⟨3861043,4121656⟩,
  ⟨3860941,4121560⟩,
  ⟨3860839,4121464⟩,
  ⟨3860737,4121368⟩,
  ⟨3860636,4121272⟩
]

theorem screenA213700Block04768_04800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04768 screenA213700Boundary04800 screenA213700Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4768 screenA213700Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04800_04832 : List CellEndpoint := [
  ⟨3860534,4121176⟩,
  ⟨3860432,4121080⟩,
  ⟨3860330,4120984⟩,
  ⟨3860228,4120888⟩,
  ⟨3860127,4120792⟩,
  ⟨3860025,4120696⟩,
  ⟨3859923,4120600⟩,
  ⟨3859822,4120504⟩,
  ⟨3859720,4120408⟩,
  ⟨3859618,4120313⟩,
  ⟨3859517,4120217⟩,
  ⟨3859415,4120121⟩,
  ⟨3859313,4120025⟩,
  ⟨3859212,4119929⟩,
  ⟨3859110,4119834⟩,
  ⟨3859009,4119738⟩,
  ⟨3858907,4119642⟩,
  ⟨3858806,4119547⟩,
  ⟨3858704,4119451⟩,
  ⟨3858603,4119355⟩,
  ⟨3858501,4119260⟩,
  ⟨3858400,4119164⟩,
  ⟨3858298,4119068⟩,
  ⟨3858197,4118973⟩,
  ⟨3858096,4118877⟩,
  ⟨3857994,4118782⟩,
  ⟨3857893,4118686⟩,
  ⟨3857792,4118591⟩,
  ⟨3857690,4118495⟩,
  ⟨3857589,4118400⟩,
  ⟨3857488,4118304⟩,
  ⟨3857387,4118209⟩
]

theorem screenA213700Block04800_04832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04800 screenA213700Boundary04832 screenA213700Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4800 screenA213700Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04832_04864 : List CellEndpoint := [
  ⟨3857285,4118113⟩,
  ⟨3857184,4118018⟩,
  ⟨3857083,4117923⟩,
  ⟨3856982,4117827⟩,
  ⟨3856881,4117732⟩,
  ⟨3856780,4117637⟩,
  ⟨3856678,4117541⟩,
  ⟨3856577,4117446⟩,
  ⟨3856476,4117351⟩,
  ⟨3856375,4117256⟩,
  ⟨3856274,4117160⟩,
  ⟨3856173,4117065⟩,
  ⟨3856072,4116970⟩,
  ⟨3855971,4116875⟩,
  ⟨3855870,4116780⟩,
  ⟨3855769,4116684⟩,
  ⟨3855668,4116589⟩,
  ⟨3855567,4116494⟩,
  ⟨3855467,4116399⟩,
  ⟨3855366,4116304⟩,
  ⟨3855265,4116209⟩,
  ⟨3855164,4116114⟩,
  ⟨3855063,4116019⟩,
  ⟨3854962,4115924⟩,
  ⟨3854862,4115829⟩,
  ⟨3854761,4115734⟩,
  ⟨3854660,4115639⟩,
  ⟨3854559,4115544⟩,
  ⟨3854459,4115449⟩,
  ⟨3854358,4115354⟩,
  ⟨3854257,4115259⟩,
  ⟨3854157,4115164⟩
]

theorem screenA213700Block04832_04864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04832 screenA213700Boundary04864 screenA213700Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4832 screenA213700Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04864_04896 : List CellEndpoint := [
  ⟨3854056,4115070⟩,
  ⟨3853955,4114975⟩,
  ⟨3853855,4114880⟩,
  ⟨3853754,4114785⟩,
  ⟨3853654,4114690⟩,
  ⟨3853553,4114596⟩,
  ⟨3853453,4114501⟩,
  ⟨3853352,4114406⟩,
  ⟨3853252,4114311⟩,
  ⟨3853151,4114217⟩,
  ⟨3853051,4114122⟩,
  ⟨3852950,4114027⟩,
  ⟨3852850,4113933⟩,
  ⟨3852749,4113838⟩,
  ⟨3852649,4113743⟩,
  ⟨3852549,4113649⟩,
  ⟨3852448,4113554⟩,
  ⟨3852348,4113460⟩,
  ⟨3852248,4113365⟩,
  ⟨3852147,4113271⟩,
  ⟨3852047,4113176⟩,
  ⟨3851947,4113082⟩,
  ⟨3851847,4112987⟩,
  ⟨3851746,4112893⟩,
  ⟨3851646,4112798⟩,
  ⟨3851546,4112704⟩,
  ⟨3851446,4112609⟩,
  ⟨3851346,4112515⟩,
  ⟨3851246,4112421⟩,
  ⟨3851146,4112326⟩,
  ⟨3851045,4112232⟩,
  ⟨3850945,4112138⟩
]

theorem screenA213700Block04864_04896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04864 screenA213700Boundary04896 screenA213700Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4864 screenA213700Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04896_04928 : List CellEndpoint := [
  ⟨3850845,4112043⟩,
  ⟨3850745,4111949⟩,
  ⟨3850645,4111855⟩,
  ⟨3850545,4111761⟩,
  ⟨3850445,4111666⟩,
  ⟨3850345,4111572⟩,
  ⟨3850245,4111478⟩,
  ⟨3850145,4111384⟩,
  ⟨3850046,4111290⟩,
  ⟨3849946,4111196⟩,
  ⟨3849846,4111101⟩,
  ⟨3849746,4111007⟩,
  ⟨3849646,4110913⟩,
  ⟨3849546,4110819⟩,
  ⟨3849446,4110725⟩,
  ⟨3849347,4110631⟩,
  ⟨3849247,4110537⟩,
  ⟨3849147,4110443⟩,
  ⟨3849047,4110349⟩,
  ⟨3848948,4110255⟩,
  ⟨3848848,4110161⟩,
  ⟨3848748,4110067⟩,
  ⟨3848649,4109973⟩,
  ⟨3848549,4109879⟩,
  ⟨3848449,4109786⟩,
  ⟨3848350,4109692⟩,
  ⟨3848250,4109598⟩,
  ⟨3848151,4109504⟩,
  ⟨3848051,4109410⟩,
  ⟨3847952,4109316⟩,
  ⟨3847852,4109223⟩,
  ⟨3847753,4109129⟩
]

theorem screenA213700Block04896_04928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04896 screenA213700Boundary04928 screenA213700Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4896 screenA213700Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04928_04960 : List CellEndpoint := [
  ⟨3847653,4109035⟩,
  ⟨3847554,4108941⟩,
  ⟨3847454,4108848⟩,
  ⟨3847355,4108754⟩,
  ⟨3847255,4108660⟩,
  ⟨3847156,4108567⟩,
  ⟨3847057,4108473⟩,
  ⟨3846957,4108379⟩,
  ⟨3846858,4108286⟩,
  ⟨3846759,4108192⟩,
  ⟨3846659,4108099⟩,
  ⟨3846560,4108005⟩,
  ⟨3846461,4107912⟩,
  ⟨3846361,4107818⟩,
  ⟨3846262,4107724⟩,
  ⟨3846163,4107631⟩,
  ⟨3846064,4107538⟩,
  ⟨3845965,4107444⟩,
  ⟨3845865,4107351⟩,
  ⟨3845766,4107257⟩,
  ⟨3845667,4107164⟩,
  ⟨3845568,4107070⟩,
  ⟨3845469,4106977⟩,
  ⟨3845370,4106884⟩,
  ⟨3845271,4106790⟩,
  ⟨3845172,4106697⟩,
  ⟨3845073,4106604⟩,
  ⟨3844974,4106510⟩,
  ⟨3844875,4106417⟩,
  ⟨3844776,4106324⟩,
  ⟨3844677,4106231⟩,
  ⟨3844578,4106137⟩
]

theorem screenA213700Block04928_04960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04928 screenA213700Boundary04960 screenA213700Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4928 screenA213700Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04960_04992 : List CellEndpoint := [
  ⟨3844479,4106044⟩,
  ⟨3844380,4105951⟩,
  ⟨3844281,4105858⟩,
  ⟨3844182,4105765⟩,
  ⟨3844084,4105672⟩,
  ⟨3843985,4105579⟩,
  ⟨3843886,4105485⟩,
  ⟨3843787,4105392⟩,
  ⟨3843688,4105299⟩,
  ⟨3843590,4105206⟩,
  ⟨3843491,4105113⟩,
  ⟨3843392,4105020⟩,
  ⟨3843294,4104927⟩,
  ⟨3843195,4104834⟩,
  ⟨3843096,4104741⟩,
  ⟨3842998,4104648⟩,
  ⟨3842899,4104555⟩,
  ⟨3842800,4104462⟩,
  ⟨3842702,4104370⟩,
  ⟨3842603,4104277⟩,
  ⟨3842505,4104184⟩,
  ⟨3842406,4104091⟩,
  ⟨3842308,4103998⟩,
  ⟨3842209,4103905⟩,
  ⟨3842111,4103813⟩,
  ⟨3842012,4103720⟩,
  ⟨3841914,4103627⟩,
  ⟨3841815,4103534⟩,
  ⟨3841717,4103441⟩,
  ⟨3841618,4103349⟩,
  ⟨3841520,4103256⟩,
  ⟨3841422,4103163⟩
]

theorem screenA213700Block04960_04992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04960 screenA213700Boundary04992 screenA213700Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4960 screenA213700Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04992_05024 : List CellEndpoint := [
  ⟨3841323,4103071⟩,
  ⟨3841225,4102978⟩,
  ⟨3841127,4102885⟩,
  ⟨3841028,4102793⟩,
  ⟨3840930,4102700⟩,
  ⟨3840832,4102608⟩,
  ⟨3840733,4102515⟩,
  ⟨3840635,4102423⟩,
  ⟨3840537,4102330⟩,
  ⟨3840439,4102237⟩,
  ⟨3840341,4102145⟩,
  ⟨3840242,4102053⟩,
  ⟨3840144,4101960⟩,
  ⟨3840046,4101868⟩,
  ⟨3839948,4101775⟩,
  ⟨3839850,4101683⟩,
  ⟨3839752,4101590⟩,
  ⟨3839654,4101498⟩,
  ⟨3839556,4101406⟩,
  ⟨3839458,4101313⟩,
  ⟨3839360,4101221⟩,
  ⟨3839262,4101129⟩,
  ⟨3839164,4101036⟩,
  ⟨3839066,4100944⟩,
  ⟨3838968,4100852⟩,
  ⟨3838870,4100760⟩,
  ⟨3838772,4100667⟩,
  ⟨3838674,4100575⟩,
  ⟨3838576,4100483⟩,
  ⟨3838479,4100391⟩,
  ⟨3838381,4100299⟩,
  ⟨3838283,4100206⟩
]

theorem screenA213700Block04992_05024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04992 screenA213700Boundary05024 screenA213700Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4992 screenA213700Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05024_05056 : List CellEndpoint := [
  ⟨3838185,4100114⟩,
  ⟨3838087,4100022⟩,
  ⟨3837990,4099930⟩,
  ⟨3837892,4099838⟩,
  ⟨3837794,4099746⟩,
  ⟨3837696,4099654⟩,
  ⟨3837599,4099562⟩,
  ⟨3837501,4099470⟩,
  ⟨3837403,4099378⟩,
  ⟨3837306,4099286⟩,
  ⟨3837208,4099194⟩,
  ⟨3837110,4099102⟩,
  ⟨3837013,4099010⟩,
  ⟨3836915,4098918⟩,
  ⟨3836818,4098826⟩,
  ⟨3836720,4098734⟩,
  ⟨3836623,4098642⟩,
  ⟨3836525,4098550⟩,
  ⟨3836428,4098459⟩,
  ⟨3836330,4098367⟩,
  ⟨3836233,4098275⟩,
  ⟨3836135,4098183⟩,
  ⟨3836038,4098091⟩,
  ⟨3835940,4098000⟩,
  ⟨3835843,4097908⟩,
  ⟨3835746,4097816⟩,
  ⟨3835648,4097724⟩,
  ⟨3835551,4097633⟩,
  ⟨3835454,4097541⟩,
  ⟨3835356,4097449⟩,
  ⟨3835259,4097358⟩,
  ⟨3835162,4097266⟩
]

theorem screenA213700Block05024_05056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05024 screenA213700Boundary05056 screenA213700Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5024 screenA213700Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05056_05088 : List CellEndpoint := [
  ⟨3835065,4097175⟩,
  ⟨3834967,4097083⟩,
  ⟨3834870,4096991⟩,
  ⟨3834773,4096900⟩,
  ⟨3834676,4096808⟩,
  ⟨3834578,4096717⟩,
  ⟨3834481,4096625⟩,
  ⟨3834384,4096534⟩,
  ⟨3834287,4096442⟩,
  ⟨3834190,4096351⟩,
  ⟨3834093,4096259⟩,
  ⟨3833996,4096168⟩,
  ⟨3833899,4096077⟩,
  ⟨3833802,4095985⟩,
  ⟨3833705,4095894⟩,
  ⟨3833608,4095802⟩,
  ⟨3833511,4095711⟩,
  ⟨3833414,4095620⟩,
  ⟨3833317,4095528⟩,
  ⟨3833220,4095437⟩,
  ⟨3833123,4095346⟩,
  ⟨3833026,4095255⟩,
  ⟨3832929,4095163⟩,
  ⟨3832832,4095072⟩,
  ⟨3832736,4094981⟩,
  ⟨3832639,4094890⟩,
  ⟨3832542,4094798⟩,
  ⟨3832445,4094707⟩,
  ⟨3832348,4094616⟩,
  ⟨3832252,4094525⟩,
  ⟨3832155,4094434⟩,
  ⟨3832058,4094343⟩
]

theorem screenA213700Block05056_05088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05056 screenA213700Boundary05088 screenA213700Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5056 screenA213700Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05088_05120 : List CellEndpoint := [
  ⟨3831961,4094252⟩,
  ⟨3831865,4094161⟩,
  ⟨3831768,4094069⟩,
  ⟨3831671,4093978⟩,
  ⟨3831575,4093887⟩,
  ⟨3831478,4093796⟩,
  ⟨3831381,4093705⟩,
  ⟨3831285,4093614⟩,
  ⟨3831188,4093523⟩,
  ⟨3831092,4093432⟩,
  ⟨3830995,4093342⟩,
  ⟨3830899,4093251⟩,
  ⟨3830802,4093160⟩,
  ⟨3830706,4093069⟩,
  ⟨3830609,4092978⟩,
  ⟨3830513,4092887⟩,
  ⟨3830416,4092796⟩,
  ⟨3830320,4092705⟩,
  ⟨3830223,4092615⟩,
  ⟨3830127,4092524⟩,
  ⟨3830031,4092433⟩,
  ⟨3829934,4092342⟩,
  ⟨3829838,4092252⟩,
  ⟨3829742,4092161⟩,
  ⟨3829645,4092070⟩,
  ⟨3829549,4091979⟩,
  ⟨3829453,4091889⟩,
  ⟨3829356,4091798⟩,
  ⟨3829260,4091707⟩,
  ⟨3829164,4091617⟩,
  ⟨3829068,4091526⟩,
  ⟨3828972,4091436⟩
]

theorem screenA213700Block05088_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05088 screenA213700Boundary05120 screenA213700Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5088 screenA213700Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04608_04672 : List CellEndpoint := screenA213700Rows04608_04640++screenA213700Rows04640_04672
theorem screenA213700Block04608_04672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04608 screenA213700Boundary04672 screenA213700Rows04608_04672 :=
  screenA213700Block04608_04640.append screenA213700Block04640_04672

def screenA213700Rows04672_04736 : List CellEndpoint := screenA213700Rows04672_04704++screenA213700Rows04704_04736
theorem screenA213700Block04672_04736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04672 screenA213700Boundary04736 screenA213700Rows04672_04736 :=
  screenA213700Block04672_04704.append screenA213700Block04704_04736

def screenA213700Rows04608_04736 : List CellEndpoint := screenA213700Rows04608_04672++screenA213700Rows04672_04736
theorem screenA213700Block04608_04736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04608 screenA213700Boundary04736 screenA213700Rows04608_04736 :=
  screenA213700Block04608_04672.append screenA213700Block04672_04736

def screenA213700Rows04736_04800 : List CellEndpoint := screenA213700Rows04736_04768++screenA213700Rows04768_04800
theorem screenA213700Block04736_04800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04736 screenA213700Boundary04800 screenA213700Rows04736_04800 :=
  screenA213700Block04736_04768.append screenA213700Block04768_04800

def screenA213700Rows04800_04864 : List CellEndpoint := screenA213700Rows04800_04832++screenA213700Rows04832_04864
theorem screenA213700Block04800_04864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04800 screenA213700Boundary04864 screenA213700Rows04800_04864 :=
  screenA213700Block04800_04832.append screenA213700Block04832_04864

def screenA213700Rows04736_04864 : List CellEndpoint := screenA213700Rows04736_04800++screenA213700Rows04800_04864
theorem screenA213700Block04736_04864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04736 screenA213700Boundary04864 screenA213700Rows04736_04864 :=
  screenA213700Block04736_04800.append screenA213700Block04800_04864

def screenA213700Rows04608_04864 : List CellEndpoint := screenA213700Rows04608_04736++screenA213700Rows04736_04864
theorem screenA213700Block04608_04864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04608 screenA213700Boundary04864 screenA213700Rows04608_04864 :=
  screenA213700Block04608_04736.append screenA213700Block04736_04864

def screenA213700Rows04864_04928 : List CellEndpoint := screenA213700Rows04864_04896++screenA213700Rows04896_04928
theorem screenA213700Block04864_04928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04864 screenA213700Boundary04928 screenA213700Rows04864_04928 :=
  screenA213700Block04864_04896.append screenA213700Block04896_04928

def screenA213700Rows04928_04992 : List CellEndpoint := screenA213700Rows04928_04960++screenA213700Rows04960_04992
theorem screenA213700Block04928_04992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04928 screenA213700Boundary04992 screenA213700Rows04928_04992 :=
  screenA213700Block04928_04960.append screenA213700Block04960_04992

def screenA213700Rows04864_04992 : List CellEndpoint := screenA213700Rows04864_04928++screenA213700Rows04928_04992
theorem screenA213700Block04864_04992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04864 screenA213700Boundary04992 screenA213700Rows04864_04992 :=
  screenA213700Block04864_04928.append screenA213700Block04928_04992

def screenA213700Rows04992_05056 : List CellEndpoint := screenA213700Rows04992_05024++screenA213700Rows05024_05056
theorem screenA213700Block04992_05056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04992 screenA213700Boundary05056 screenA213700Rows04992_05056 :=
  screenA213700Block04992_05024.append screenA213700Block05024_05056

def screenA213700Rows05056_05120 : List CellEndpoint := screenA213700Rows05056_05088++screenA213700Rows05088_05120
theorem screenA213700Block05056_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05056 screenA213700Boundary05120 screenA213700Rows05056_05120 :=
  screenA213700Block05056_05088.append screenA213700Block05088_05120

def screenA213700Rows04992_05120 : List CellEndpoint := screenA213700Rows04992_05056++screenA213700Rows05056_05120
theorem screenA213700Block04992_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04992 screenA213700Boundary05120 screenA213700Rows04992_05120 :=
  screenA213700Block04992_05056.append screenA213700Block05056_05120

def screenA213700Rows04864_05120 : List CellEndpoint := screenA213700Rows04864_04992++screenA213700Rows04992_05120
theorem screenA213700Block04864_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04864 screenA213700Boundary05120 screenA213700Rows04864_05120 :=
  screenA213700Block04864_04992.append screenA213700Block04992_05120

def screenA213700Rows04608_05120 : List CellEndpoint := screenA213700Rows04608_04864++screenA213700Rows04864_05120
theorem screenA213700Block04608_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04608 screenA213700Boundary05120 screenA213700Rows04608_05120 :=
  screenA213700Block04608_04864.append screenA213700Block04864_05120

end V8.RealModel.ScreenGrid
