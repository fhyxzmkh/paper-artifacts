import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows10240_10272 : List CellEndpoint := [
  ⟨3747889,4016400⟩,
  ⟨3747839,4016354⟩,
  ⟨3747790,4016308⟩,
  ⟨3747740,4016262⟩,
  ⟨3747690,4016216⟩,
  ⟨3747640,4016170⟩,
  ⟨3747591,4016124⟩,
  ⟨3747541,4016078⟩,
  ⟨3747491,4016032⟩,
  ⟨3747442,4015986⟩,
  ⟨3747392,4015940⟩,
  ⟨3747342,4015894⟩,
  ⟨3747292,4015848⟩,
  ⟨3747243,4015802⟩,
  ⟨3747193,4015756⟩,
  ⟨3747143,4015710⟩,
  ⟨3747094,4015664⟩,
  ⟨3747044,4015618⟩,
  ⟨3746994,4015572⟩,
  ⟨3746945,4015526⟩,
  ⟨3746895,4015480⟩,
  ⟨3746845,4015434⟩,
  ⟨3746796,4015388⟩,
  ⟨3746746,4015342⟩,
  ⟨3746696,4015296⟩,
  ⟨3746647,4015250⟩,
  ⟨3746597,4015204⟩,
  ⟨3746547,4015158⟩,
  ⟨3746498,4015112⟩,
  ⟨3746448,4015066⟩,
  ⟨3746399,4015020⟩,
  ⟨3746349,4014974⟩
]

theorem screenB585100Block10240_10272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary10272 screenB585100Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10240 screenB585100Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10272_10304 : List CellEndpoint := [
  ⟨3746299,4014929⟩,
  ⟨3746250,4014883⟩,
  ⟨3746200,4014837⟩,
  ⟨3746150,4014791⟩,
  ⟨3746101,4014745⟩,
  ⟨3746051,4014699⟩,
  ⟨3746002,4014653⟩,
  ⟨3745952,4014607⟩,
  ⟨3745903,4014561⟩,
  ⟨3745853,4014515⟩,
  ⟨3745803,4014469⟩,
  ⟨3745754,4014424⟩,
  ⟨3745704,4014378⟩,
  ⟨3745655,4014332⟩,
  ⟨3745605,4014286⟩,
  ⟨3745556,4014240⟩,
  ⟨3745506,4014194⟩,
  ⟨3745456,4014148⟩,
  ⟨3745407,4014103⟩,
  ⟨3745357,4014057⟩,
  ⟨3745308,4014011⟩,
  ⟨3745258,4013965⟩,
  ⟨3745209,4013919⟩,
  ⟨3745159,4013873⟩,
  ⟨3745110,4013828⟩,
  ⟨3745060,4013782⟩,
  ⟨3745011,4013736⟩,
  ⟨3744961,4013690⟩,
  ⟨3744912,4013644⟩,
  ⟨3744862,4013598⟩,
  ⟨3744813,4013553⟩,
  ⟨3744763,4013507⟩
]

theorem screenB585100Block10272_10304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10272 screenB585100Boundary10304 screenB585100Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10272 screenB585100Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10304_10336 : List CellEndpoint := [
  ⟨3744714,4013461⟩,
  ⟨3744664,4013415⟩,
  ⟨3744615,4013369⟩,
  ⟨3744565,4013324⟩,
  ⟨3744516,4013278⟩,
  ⟨3744466,4013232⟩,
  ⟨3744417,4013186⟩,
  ⟨3744367,4013141⟩,
  ⟨3744318,4013095⟩,
  ⟨3744268,4013049⟩,
  ⟨3744219,4013003⟩,
  ⟨3744170,4012958⟩,
  ⟨3744120,4012912⟩,
  ⟨3744071,4012866⟩,
  ⟨3744021,4012820⟩,
  ⟨3743972,4012775⟩,
  ⟨3743922,4012729⟩,
  ⟨3743873,4012683⟩,
  ⟨3743824,4012637⟩,
  ⟨3743774,4012592⟩,
  ⟨3743725,4012546⟩,
  ⟨3743675,4012500⟩,
  ⟨3743626,4012454⟩,
  ⟨3743577,4012409⟩,
  ⟨3743527,4012363⟩,
  ⟨3743478,4012317⟩,
  ⟨3743428,4012272⟩,
  ⟨3743379,4012226⟩,
  ⟨3743330,4012180⟩,
  ⟨3743280,4012135⟩,
  ⟨3743231,4012089⟩,
  ⟨3743181,4012043⟩
]

theorem screenB585100Block10304_10336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10304 screenB585100Boundary10336 screenB585100Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10304 screenB585100Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10336_10368 : List CellEndpoint := [
  ⟨3743132,4011998⟩,
  ⟨3743083,4011952⟩,
  ⟨3743033,4011906⟩,
  ⟨3742984,4011861⟩,
  ⟨3742935,4011815⟩,
  ⟨3742885,4011769⟩,
  ⟨3742836,4011724⟩,
  ⟨3742787,4011678⟩,
  ⟨3742737,4011632⟩,
  ⟨3742688,4011587⟩,
  ⟨3742639,4011541⟩,
  ⟨3742589,4011496⟩,
  ⟨3742540,4011450⟩,
  ⟨3742491,4011404⟩,
  ⟨3742441,4011359⟩,
  ⟨3742392,4011313⟩,
  ⟨3742343,4011267⟩,
  ⟨3742293,4011222⟩,
  ⟨3742244,4011176⟩,
  ⟨3742195,4011131⟩,
  ⟨3742146,4011085⟩,
  ⟨3742096,4011039⟩,
  ⟨3742047,4010994⟩,
  ⟨3741998,4010948⟩,
  ⟨3741948,4010903⟩,
  ⟨3741899,4010857⟩,
  ⟨3741850,4010812⟩,
  ⟨3741801,4010766⟩,
  ⟨3741751,4010720⟩,
  ⟨3741702,4010675⟩,
  ⟨3741653,4010629⟩,
  ⟨3741604,4010584⟩
]

theorem screenB585100Block10336_10368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10336 screenB585100Boundary10368 screenB585100Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10336 screenB585100Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10368_10400 : List CellEndpoint := [
  ⟨3741554,4010538⟩,
  ⟨3741505,4010493⟩,
  ⟨3741456,4010447⟩,
  ⟨3741407,4010402⟩,
  ⟨3741357,4010356⟩,
  ⟨3741308,4010311⟩,
  ⟨3741259,4010265⟩,
  ⟨3741210,4010220⟩,
  ⟨3741161,4010174⟩,
  ⟨3741111,4010129⟩,
  ⟨3741062,4010083⟩,
  ⟨3741013,4010038⟩,
  ⟨3740964,4009992⟩,
  ⟨3740915,4009947⟩,
  ⟨3740865,4009901⟩,
  ⟨3740816,4009856⟩,
  ⟨3740767,4009810⟩,
  ⟨3740718,4009765⟩,
  ⟨3740669,4009719⟩,
  ⟨3740620,4009674⟩,
  ⟨3740570,4009628⟩,
  ⟨3740521,4009583⟩,
  ⟨3740472,4009537⟩,
  ⟨3740423,4009492⟩,
  ⟨3740374,4009446⟩,
  ⟨3740325,4009401⟩,
  ⟨3740275,4009355⟩,
  ⟨3740226,4009310⟩,
  ⟨3740177,4009265⟩,
  ⟨3740128,4009219⟩,
  ⟨3740079,4009174⟩,
  ⟨3740030,4009128⟩
]

theorem screenB585100Block10368_10400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10368 screenB585100Boundary10400 screenB585100Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10368 screenB585100Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10400_10432 : List CellEndpoint := [
  ⟨3739981,4009083⟩,
  ⟨3739932,4009037⟩,
  ⟨3739883,4008992⟩,
  ⟨3739833,4008947⟩,
  ⟨3739784,4008901⟩,
  ⟨3739735,4008856⟩,
  ⟨3739686,4008810⟩,
  ⟨3739637,4008765⟩,
  ⟨3739588,4008720⟩,
  ⟨3739539,4008674⟩,
  ⟨3739490,4008629⟩,
  ⟨3739441,4008584⟩,
  ⟨3739392,4008538⟩,
  ⟨3739343,4008493⟩,
  ⟨3739294,4008447⟩,
  ⟨3739245,4008402⟩,
  ⟨3739195,4008357⟩,
  ⟨3739146,4008311⟩,
  ⟨3739097,4008266⟩,
  ⟨3739048,4008221⟩,
  ⟨3738999,4008175⟩,
  ⟨3738950,4008130⟩,
  ⟨3738901,4008085⟩,
  ⟨3738852,4008039⟩,
  ⟨3738803,4007994⟩,
  ⟨3738754,4007949⟩,
  ⟨3738705,4007903⟩,
  ⟨3738656,4007858⟩,
  ⟨3738607,4007813⟩,
  ⟨3738558,4007767⟩,
  ⟨3738509,4007722⟩,
  ⟨3738460,4007677⟩
]

theorem screenB585100Block10400_10432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10400 screenB585100Boundary10432 screenB585100Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10400 screenB585100Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10432_10464 : List CellEndpoint := [
  ⟨3738411,4007632⟩,
  ⟨3738362,4007586⟩,
  ⟨3738313,4007541⟩,
  ⟨3738264,4007496⟩,
  ⟨3738215,4007450⟩,
  ⟨3738166,4007405⟩,
  ⟨3738117,4007360⟩,
  ⟨3738068,4007315⟩,
  ⟨3738019,4007269⟩,
  ⟨3737970,4007224⟩,
  ⟨3737921,4007179⟩,
  ⟨3737872,4007134⟩,
  ⟨3737824,4007088⟩,
  ⟨3737775,4007043⟩,
  ⟨3737726,4006998⟩,
  ⟨3737677,4006953⟩,
  ⟨3737628,4006907⟩,
  ⟨3737579,4006862⟩,
  ⟨3737530,4006817⟩,
  ⟨3737481,4006772⟩,
  ⟨3737432,4006726⟩,
  ⟨3737383,4006681⟩,
  ⟨3737334,4006636⟩,
  ⟨3737285,4006591⟩,
  ⟨3737236,4006546⟩,
  ⟨3737187,4006500⟩,
  ⟨3737139,4006455⟩,
  ⟨3737090,4006410⟩,
  ⟨3737041,4006365⟩,
  ⟨3736992,4006320⟩,
  ⟨3736943,4006275⟩,
  ⟨3736894,4006229⟩
]

theorem screenB585100Block10432_10464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10432 screenB585100Boundary10464 screenB585100Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10432 screenB585100Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10464_10496 : List CellEndpoint := [
  ⟨3736845,4006184⟩,
  ⟨3736796,4006139⟩,
  ⟨3736748,4006094⟩,
  ⟨3736699,4006049⟩,
  ⟨3736650,4006004⟩,
  ⟨3736601,4005958⟩,
  ⟨3736552,4005913⟩,
  ⟨3736503,4005868⟩,
  ⟨3736454,4005823⟩,
  ⟨3736406,4005778⟩,
  ⟨3736357,4005733⟩,
  ⟨3736308,4005688⟩,
  ⟨3736259,4005642⟩,
  ⟨3736210,4005597⟩,
  ⟨3736161,4005552⟩,
  ⟨3736113,4005507⟩,
  ⟨3736064,4005462⟩,
  ⟨3736015,4005417⟩,
  ⟨3735966,4005372⟩,
  ⟨3735917,4005327⟩,
  ⟨3735869,4005282⟩,
  ⟨3735820,4005236⟩,
  ⟨3735771,4005191⟩,
  ⟨3735722,4005146⟩,
  ⟨3735673,4005101⟩,
  ⟨3735625,4005056⟩,
  ⟨3735576,4005011⟩,
  ⟨3735527,4004966⟩,
  ⟨3735478,4004921⟩,
  ⟨3735430,4004876⟩,
  ⟨3735381,4004831⟩,
  ⟨3735332,4004786⟩
]

theorem screenB585100Block10464_10496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10464 screenB585100Boundary10496 screenB585100Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10464 screenB585100Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10496_10528 : List CellEndpoint := [
  ⟨3735283,4004741⟩,
  ⟨3735235,4004696⟩,
  ⟨3735186,4004651⟩,
  ⟨3735137,4004606⟩,
  ⟨3735088,4004561⟩,
  ⟨3735040,4004516⟩,
  ⟨3734991,4004471⟩,
  ⟨3734942,4004426⟩,
  ⟨3734893,4004381⟩,
  ⟨3734845,4004335⟩,
  ⟨3734796,4004290⟩,
  ⟨3734747,4004245⟩,
  ⟨3734699,4004200⟩,
  ⟨3734650,4004155⟩,
  ⟨3734601,4004110⟩,
  ⟨3734552,4004065⟩,
  ⟨3734504,4004021⟩,
  ⟨3734455,4003976⟩,
  ⟨3734406,4003931⟩,
  ⟨3734358,4003886⟩,
  ⟨3734309,4003841⟩,
  ⟨3734260,4003796⟩,
  ⟨3734212,4003751⟩,
  ⟨3734163,4003706⟩,
  ⟨3734114,4003661⟩,
  ⟨3734066,4003616⟩,
  ⟨3734017,4003571⟩,
  ⟨3733968,4003526⟩,
  ⟨3733920,4003481⟩,
  ⟨3733871,4003436⟩,
  ⟨3733823,4003391⟩,
  ⟨3733774,4003346⟩
]

theorem screenB585100Block10496_10528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10496 screenB585100Boundary10528 screenB585100Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10496 screenB585100Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10528_10560 : List CellEndpoint := [
  ⟨3733725,4003301⟩,
  ⟨3733677,4003256⟩,
  ⟨3733628,4003211⟩,
  ⟨3733579,4003166⟩,
  ⟨3733531,4003122⟩,
  ⟨3733482,4003077⟩,
  ⟨3733434,4003032⟩,
  ⟨3733385,4002987⟩,
  ⟨3733336,4002942⟩,
  ⟨3733288,4002897⟩,
  ⟨3733239,4002852⟩,
  ⟨3733191,4002807⟩,
  ⟨3733142,4002762⟩,
  ⟨3733094,4002718⟩,
  ⟨3733045,4002673⟩,
  ⟨3732996,4002628⟩,
  ⟨3732948,4002583⟩,
  ⟨3732899,4002538⟩,
  ⟨3732851,4002493⟩,
  ⟨3732802,4002448⟩,
  ⟨3732754,4002404⟩,
  ⟨3732705,4002359⟩,
  ⟨3732657,4002314⟩,
  ⟨3732608,4002269⟩,
  ⟨3732559,4002224⟩,
  ⟨3732511,4002179⟩,
  ⟨3732462,4002135⟩,
  ⟨3732414,4002090⟩,
  ⟨3732365,4002045⟩,
  ⟨3732317,4002000⟩,
  ⟨3732268,4001955⟩,
  ⟨3732220,4001910⟩
]

theorem screenB585100Block10528_10560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10528 screenB585100Boundary10560 screenB585100Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10528 screenB585100Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10560_10592 : List CellEndpoint := [
  ⟨3732171,4001866⟩,
  ⟨3732123,4001821⟩,
  ⟨3732074,4001776⟩,
  ⟨3732026,4001731⟩,
  ⟨3731977,4001686⟩,
  ⟨3731929,4001642⟩,
  ⟨3731880,4001597⟩,
  ⟨3731832,4001552⟩,
  ⟨3731783,4001507⟩,
  ⟨3731735,4001463⟩,
  ⟨3731686,4001418⟩,
  ⟨3731638,4001373⟩,
  ⟨3731589,4001328⟩,
  ⟨3731541,4001284⟩,
  ⟨3731493,4001239⟩,
  ⟨3731444,4001194⟩,
  ⟨3731396,4001149⟩,
  ⟨3731347,4001105⟩,
  ⟨3731299,4001060⟩,
  ⟨3731250,4001015⟩,
  ⟨3731202,4000970⟩,
  ⟨3731153,4000926⟩,
  ⟨3731105,4000881⟩,
  ⟨3731057,4000836⟩,
  ⟨3731008,4000792⟩,
  ⟨3730960,4000747⟩,
  ⟨3730911,4000702⟩,
  ⟨3730863,4000657⟩,
  ⟨3730814,4000613⟩,
  ⟨3730766,4000568⟩,
  ⟨3730718,4000523⟩,
  ⟨3730669,4000479⟩
]

theorem screenB585100Block10560_10592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10560 screenB585100Boundary10592 screenB585100Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10560 screenB585100Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10592_10624 : List CellEndpoint := [
  ⟨3730621,4000434⟩,
  ⟨3730573,4000389⟩,
  ⟨3730524,4000345⟩,
  ⟨3730476,4000300⟩,
  ⟨3730427,4000255⟩,
  ⟨3730379,4000211⟩,
  ⟨3730331,4000166⟩,
  ⟨3730282,4000121⟩,
  ⟨3730234,4000077⟩,
  ⟨3730186,4000032⟩,
  ⟨3730137,3999987⟩,
  ⟨3730089,3999943⟩,
  ⟨3730040,3999898⟩,
  ⟨3729992,3999853⟩,
  ⟨3729944,3999809⟩,
  ⟨3729895,3999764⟩,
  ⟨3729847,3999720⟩,
  ⟨3729799,3999675⟩,
  ⟨3729750,3999630⟩,
  ⟨3729702,3999586⟩,
  ⟨3729654,3999541⟩,
  ⟨3729606,3999496⟩,
  ⟨3729557,3999452⟩,
  ⟨3729509,3999407⟩,
  ⟨3729461,3999363⟩,
  ⟨3729412,3999318⟩,
  ⟨3729364,3999274⟩,
  ⟨3729316,3999229⟩,
  ⟨3729267,3999184⟩,
  ⟨3729219,3999140⟩,
  ⟨3729171,3999095⟩,
  ⟨3729123,3999051⟩
]

theorem screenB585100Block10592_10624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10592 screenB585100Boundary10624 screenB585100Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10592 screenB585100Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10624_10656 : List CellEndpoint := [
  ⟨3729074,3999006⟩,
  ⟨3729026,3998962⟩,
  ⟨3728978,3998917⟩,
  ⟨3728929,3998872⟩,
  ⟨3728881,3998828⟩,
  ⟨3728833,3998783⟩,
  ⟨3728785,3998739⟩,
  ⟨3728736,3998694⟩,
  ⟨3728688,3998650⟩,
  ⟨3728640,3998605⟩,
  ⟨3728592,3998561⟩,
  ⟨3728544,3998516⟩,
  ⟨3728495,3998472⟩,
  ⟨3728447,3998427⟩,
  ⟨3728399,3998383⟩,
  ⟨3728351,3998338⟩,
  ⟨3728302,3998294⟩,
  ⟨3728254,3998249⟩,
  ⟨3728206,3998205⟩,
  ⟨3728158,3998160⟩,
  ⟨3728110,3998116⟩,
  ⟨3728061,3998071⟩,
  ⟨3728013,3998027⟩,
  ⟨3727965,3997982⟩,
  ⟨3727917,3997938⟩,
  ⟨3727869,3997893⟩,
  ⟨3727820,3997849⟩,
  ⟨3727772,3997804⟩,
  ⟨3727724,3997760⟩,
  ⟨3727676,3997715⟩,
  ⟨3727628,3997671⟩,
  ⟨3727580,3997626⟩
]

theorem screenB585100Block10624_10656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10624 screenB585100Boundary10656 screenB585100Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10624 screenB585100Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10656_10688 : List CellEndpoint := [
  ⟨3727532,3997582⟩,
  ⟨3727483,3997538⟩,
  ⟨3727435,3997493⟩,
  ⟨3727387,3997449⟩,
  ⟨3727339,3997404⟩,
  ⟨3727291,3997360⟩,
  ⟨3727243,3997315⟩,
  ⟨3727195,3997271⟩,
  ⟨3727146,3997227⟩,
  ⟨3727098,3997182⟩,
  ⟨3727050,3997138⟩,
  ⟨3727002,3997093⟩,
  ⟨3726954,3997049⟩,
  ⟨3726906,3997005⟩,
  ⟨3726858,3996960⟩,
  ⟨3726810,3996916⟩,
  ⟨3726762,3996871⟩,
  ⟨3726713,3996827⟩,
  ⟨3726665,3996783⟩,
  ⟨3726617,3996738⟩,
  ⟨3726569,3996694⟩,
  ⟨3726521,3996650⟩,
  ⟨3726473,3996605⟩,
  ⟨3726425,3996561⟩,
  ⟨3726377,3996517⟩,
  ⟨3726329,3996472⟩,
  ⟨3726281,3996428⟩,
  ⟨3726233,3996384⟩,
  ⟨3726185,3996339⟩,
  ⟨3726137,3996295⟩,
  ⟨3726089,3996250⟩,
  ⟨3726041,3996206⟩
]

theorem screenB585100Block10656_10688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10656 screenB585100Boundary10688 screenB585100Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10656 screenB585100Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10688_10720 : List CellEndpoint := [
  ⟨3725993,3996162⟩,
  ⟨3725945,3996118⟩,
  ⟨3725897,3996073⟩,
  ⟨3725848,3996029⟩,
  ⟨3725800,3995985⟩,
  ⟨3725752,3995940⟩,
  ⟨3725704,3995896⟩,
  ⟨3725656,3995852⟩,
  ⟨3725608,3995807⟩,
  ⟨3725560,3995763⟩,
  ⟨3725512,3995719⟩,
  ⟨3725464,3995675⟩,
  ⟨3725416,3995630⟩,
  ⟨3725368,3995586⟩,
  ⟨3725320,3995542⟩,
  ⟨3725272,3995497⟩,
  ⟨3725224,3995453⟩,
  ⟨3725177,3995409⟩,
  ⟨3725129,3995365⟩,
  ⟨3725081,3995320⟩,
  ⟨3725033,3995276⟩,
  ⟨3724985,3995232⟩,
  ⟨3724937,3995188⟩,
  ⟨3724889,3995143⟩,
  ⟨3724841,3995099⟩,
  ⟨3724793,3995055⟩,
  ⟨3724745,3995011⟩,
  ⟨3724697,3994966⟩,
  ⟨3724649,3994922⟩,
  ⟨3724601,3994878⟩,
  ⟨3724553,3994834⟩,
  ⟨3724505,3994790⟩
]

theorem screenB585100Block10688_10720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10688 screenB585100Boundary10720 screenB585100Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10688 screenB585100Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10720_10752 : List CellEndpoint := [
  ⟨3724457,3994745⟩,
  ⟨3724409,3994701⟩,
  ⟨3724361,3994657⟩,
  ⟨3724314,3994613⟩,
  ⟨3724266,3994569⟩,
  ⟨3724218,3994524⟩,
  ⟨3724170,3994480⟩,
  ⟨3724122,3994436⟩,
  ⟨3724074,3994392⟩,
  ⟨3724026,3994348⟩,
  ⟨3723978,3994304⟩,
  ⟨3723930,3994259⟩,
  ⟨3723883,3994215⟩,
  ⟨3723835,3994171⟩,
  ⟨3723787,3994127⟩,
  ⟨3723739,3994083⟩,
  ⟨3723691,3994039⟩,
  ⟨3723643,3993994⟩,
  ⟨3723595,3993950⟩,
  ⟨3723548,3993906⟩,
  ⟨3723500,3993862⟩,
  ⟨3723452,3993818⟩,
  ⟨3723404,3993774⟩,
  ⟨3723356,3993730⟩,
  ⟨3723308,3993686⟩,
  ⟨3723261,3993641⟩,
  ⟨3723213,3993597⟩,
  ⟨3723165,3993553⟩,
  ⟨3723117,3993509⟩,
  ⟨3723069,3993465⟩,
  ⟨3723021,3993421⟩,
  ⟨3722974,3993377⟩
]

theorem screenB585100Block10720_10752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10720 screenB585100Boundary10752 screenB585100Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10720 screenB585100Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10752_10784 : List CellEndpoint := [
  ⟨3722926,3993333⟩,
  ⟨3722878,3993289⟩,
  ⟨3722830,3993245⟩,
  ⟨3722782,3993201⟩,
  ⟨3722735,3993156⟩,
  ⟨3722687,3993112⟩,
  ⟨3722639,3993068⟩,
  ⟨3722591,3993024⟩,
  ⟨3722543,3992980⟩,
  ⟨3722496,3992936⟩,
  ⟨3722448,3992892⟩,
  ⟨3722400,3992848⟩,
  ⟨3722352,3992804⟩,
  ⟨3722305,3992760⟩,
  ⟨3722257,3992716⟩,
  ⟨3722209,3992672⟩,
  ⟨3722161,3992628⟩,
  ⟨3722114,3992584⟩,
  ⟨3722066,3992540⟩,
  ⟨3722018,3992496⟩,
  ⟨3721970,3992452⟩,
  ⟨3721923,3992408⟩,
  ⟨3721875,3992364⟩,
  ⟨3721827,3992320⟩,
  ⟨3721780,3992276⟩,
  ⟨3721732,3992232⟩,
  ⟨3721684,3992188⟩,
  ⟨3721636,3992144⟩,
  ⟨3721589,3992100⟩,
  ⟨3721541,3992056⟩,
  ⟨3721493,3992012⟩,
  ⟨3721446,3991968⟩
]

theorem screenB585100Block10752_10784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10752 screenB585100Boundary10784 screenB585100Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10752 screenB585100Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10784_10816 : List CellEndpoint := [
  ⟨3721398,3991924⟩,
  ⟨3721350,3991880⟩,
  ⟨3721302,3991836⟩,
  ⟨3721255,3991792⟩,
  ⟨3721207,3991748⟩,
  ⟨3721159,3991704⟩,
  ⟨3721112,3991660⟩,
  ⟨3721064,3991616⟩,
  ⟨3721016,3991572⟩,
  ⟨3720969,3991528⟩,
  ⟨3720921,3991484⟩,
  ⟨3720874,3991440⟩,
  ⟨3720826,3991397⟩,
  ⟨3720778,3991353⟩,
  ⟨3720731,3991309⟩,
  ⟨3720683,3991265⟩,
  ⟨3720635,3991221⟩,
  ⟨3720588,3991177⟩,
  ⟨3720540,3991133⟩,
  ⟨3720492,3991089⟩,
  ⟨3720445,3991045⟩,
  ⟨3720397,3991001⟩,
  ⟨3720350,3990957⟩,
  ⟨3720302,3990914⟩,
  ⟨3720254,3990870⟩,
  ⟨3720207,3990826⟩,
  ⟨3720159,3990782⟩,
  ⟨3720112,3990738⟩,
  ⟨3720064,3990694⟩,
  ⟨3720016,3990650⟩,
  ⟨3719969,3990606⟩,
  ⟨3719921,3990563⟩
]

theorem screenB585100Block10784_10816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10784 screenB585100Boundary10816 screenB585100Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10784 screenB585100Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10816_10848 : List CellEndpoint := [
  ⟨3719874,3990519⟩,
  ⟨3719826,3990475⟩,
  ⟨3719779,3990431⟩,
  ⟨3719731,3990387⟩,
  ⟨3719683,3990343⟩,
  ⟨3719636,3990299⟩,
  ⟨3719588,3990256⟩,
  ⟨3719541,3990212⟩,
  ⟨3719493,3990168⟩,
  ⟨3719446,3990124⟩,
  ⟨3719398,3990080⟩,
  ⟨3719351,3990037⟩,
  ⟨3719303,3989993⟩,
  ⟨3719255,3989949⟩,
  ⟨3719208,3989905⟩,
  ⟨3719160,3989861⟩,
  ⟨3719113,3989818⟩,
  ⟨3719065,3989774⟩,
  ⟨3719018,3989730⟩,
  ⟨3718970,3989686⟩,
  ⟨3718923,3989642⟩,
  ⟨3718875,3989599⟩,
  ⟨3718828,3989555⟩,
  ⟨3718780,3989511⟩,
  ⟨3718733,3989467⟩,
  ⟨3718685,3989424⟩,
  ⟨3718638,3989380⟩,
  ⟨3718591,3989336⟩,
  ⟨3718543,3989292⟩,
  ⟨3718496,3989248⟩,
  ⟨3718448,3989205⟩,
  ⟨3718401,3989161⟩
]

theorem screenB585100Block10816_10848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10816 screenB585100Boundary10848 screenB585100Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10816 screenB585100Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10848_10880 : List CellEndpoint := [
  ⟨3718353,3989117⟩,
  ⟨3718306,3989074⟩,
  ⟨3718258,3989030⟩,
  ⟨3718211,3988986⟩,
  ⟨3718163,3988942⟩,
  ⟨3718116,3988899⟩,
  ⟨3718069,3988855⟩,
  ⟨3718021,3988811⟩,
  ⟨3717974,3988767⟩,
  ⟨3717926,3988724⟩,
  ⟨3717879,3988680⟩,
  ⟨3717831,3988636⟩,
  ⟨3717784,3988593⟩,
  ⟨3717737,3988549⟩,
  ⟨3717689,3988505⟩,
  ⟨3717642,3988462⟩,
  ⟨3717594,3988418⟩,
  ⟨3717547,3988374⟩,
  ⟨3717500,3988331⟩,
  ⟨3717452,3988287⟩,
  ⟨3717405,3988243⟩,
  ⟨3717357,3988200⟩,
  ⟨3717310,3988156⟩,
  ⟨3717263,3988112⟩,
  ⟨3717215,3988069⟩,
  ⟨3717168,3988025⟩,
  ⟨3717120,3987981⟩,
  ⟨3717073,3987938⟩,
  ⟨3717026,3987894⟩,
  ⟨3716978,3987850⟩,
  ⟨3716931,3987807⟩,
  ⟨3716884,3987763⟩
]

theorem screenB585100Block10848_10880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10848 screenB585100Boundary10880 screenB585100Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10848 screenB585100Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10880_10912 : List CellEndpoint := [
  ⟨3716836,3987719⟩,
  ⟨3716789,3987676⟩,
  ⟨3716742,3987632⟩,
  ⟨3716694,3987589⟩,
  ⟨3716647,3987545⟩,
  ⟨3716600,3987501⟩,
  ⟨3716552,3987458⟩,
  ⟨3716505,3987414⟩,
  ⟨3716458,3987371⟩,
  ⟨3716410,3987327⟩,
  ⟨3716363,3987283⟩,
  ⟨3716316,3987240⟩,
  ⟨3716268,3987196⟩,
  ⟨3716221,3987153⟩,
  ⟨3716174,3987109⟩,
  ⟨3716126,3987066⟩,
  ⟨3716079,3987022⟩,
  ⟨3716032,3986978⟩,
  ⟨3715985,3986935⟩,
  ⟨3715937,3986891⟩,
  ⟨3715890,3986848⟩,
  ⟨3715843,3986804⟩,
  ⟨3715795,3986761⟩,
  ⟨3715748,3986717⟩,
  ⟨3715701,3986674⟩,
  ⟨3715654,3986630⟩,
  ⟨3715606,3986586⟩,
  ⟨3715559,3986543⟩,
  ⟨3715512,3986499⟩,
  ⟨3715465,3986456⟩,
  ⟨3715417,3986412⟩,
  ⟨3715370,3986369⟩
]

theorem screenB585100Block10880_10912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10880 screenB585100Boundary10912 screenB585100Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10880 screenB585100Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10912_10944 : List CellEndpoint := [
  ⟨3715323,3986325⟩,
  ⟨3715276,3986282⟩,
  ⟨3715228,3986238⟩,
  ⟨3715181,3986195⟩,
  ⟨3715134,3986151⟩,
  ⟨3715087,3986108⟩,
  ⟨3715040,3986064⟩,
  ⟨3714992,3986021⟩,
  ⟨3714945,3985977⟩,
  ⟨3714898,3985934⟩,
  ⟨3714851,3985890⟩,
  ⟨3714804,3985847⟩,
  ⟨3714756,3985804⟩,
  ⟨3714709,3985760⟩,
  ⟨3714662,3985717⟩,
  ⟨3714615,3985673⟩,
  ⟨3714568,3985630⟩,
  ⟨3714520,3985586⟩,
  ⟨3714473,3985543⟩,
  ⟨3714426,3985499⟩,
  ⟨3714379,3985456⟩,
  ⟨3714332,3985412⟩,
  ⟨3714285,3985369⟩,
  ⟨3714237,3985326⟩,
  ⟨3714190,3985282⟩,
  ⟨3714143,3985239⟩,
  ⟨3714096,3985195⟩,
  ⟨3714049,3985152⟩,
  ⟨3714002,3985109⟩,
  ⟨3713955,3985065⟩,
  ⟨3713907,3985022⟩,
  ⟨3713860,3984978⟩
]

theorem screenB585100Block10912_10944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10912 screenB585100Boundary10944 screenB585100Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10912 screenB585100Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10944_10976 : List CellEndpoint := [
  ⟨3713813,3984935⟩,
  ⟨3713766,3984892⟩,
  ⟨3713719,3984848⟩,
  ⟨3713672,3984805⟩,
  ⟨3713625,3984761⟩,
  ⟨3713578,3984718⟩,
  ⟨3713530,3984675⟩,
  ⟨3713483,3984631⟩,
  ⟨3713436,3984588⟩,
  ⟨3713389,3984544⟩,
  ⟨3713342,3984501⟩,
  ⟨3713295,3984458⟩,
  ⟨3713248,3984414⟩,
  ⟨3713201,3984371⟩,
  ⟨3713154,3984328⟩,
  ⟨3713107,3984284⟩,
  ⟨3713060,3984241⟩,
  ⟨3713013,3984198⟩,
  ⟨3712966,3984154⟩,
  ⟨3712918,3984111⟩,
  ⟨3712871,3984068⟩,
  ⟨3712824,3984024⟩,
  ⟨3712777,3983981⟩,
  ⟨3712730,3983938⟩,
  ⟨3712683,3983894⟩,
  ⟨3712636,3983851⟩,
  ⟨3712589,3983808⟩,
  ⟨3712542,3983765⟩,
  ⟨3712495,3983721⟩,
  ⟨3712448,3983678⟩,
  ⟨3712401,3983635⟩,
  ⟨3712354,3983591⟩
]

theorem screenB585100Block10944_10976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10944 screenB585100Boundary10976 screenB585100Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10944 screenB585100Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10976_11008 : List CellEndpoint := [
  ⟨3712307,3983548⟩,
  ⟨3712260,3983505⟩,
  ⟨3712213,3983461⟩,
  ⟨3712166,3983418⟩,
  ⟨3712119,3983375⟩,
  ⟨3712072,3983332⟩,
  ⟨3712025,3983288⟩,
  ⟨3711978,3983245⟩,
  ⟨3711931,3983202⟩,
  ⟨3711884,3983159⟩,
  ⟨3711837,3983115⟩,
  ⟨3711790,3983072⟩,
  ⟨3711743,3983029⟩,
  ⟨3711696,3982986⟩,
  ⟨3711649,3982942⟩,
  ⟨3711602,3982899⟩,
  ⟨3711555,3982856⟩,
  ⟨3711508,3982813⟩,
  ⟨3711462,3982770⟩,
  ⟨3711415,3982726⟩,
  ⟨3711368,3982683⟩,
  ⟨3711321,3982640⟩,
  ⟨3711274,3982597⟩,
  ⟨3711227,3982553⟩,
  ⟨3711180,3982510⟩,
  ⟨3711133,3982467⟩,
  ⟨3711086,3982424⟩,
  ⟨3711039,3982381⟩,
  ⟨3710992,3982338⟩,
  ⟨3710945,3982294⟩,
  ⟨3710898,3982251⟩,
  ⟨3710851,3982208⟩
]

theorem screenB585100Block10976_11008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10976 screenB585100Boundary11008 screenB585100Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 10976 screenB585100Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11008_11040 : List CellEndpoint := [
  ⟨3710805,3982165⟩,
  ⟨3710758,3982122⟩,
  ⟨3710711,3982078⟩,
  ⟨3710664,3982035⟩,
  ⟨3710617,3981992⟩,
  ⟨3710570,3981949⟩,
  ⟨3710523,3981906⟩,
  ⟨3710476,3981863⟩,
  ⟨3710429,3981820⟩,
  ⟨3710383,3981776⟩,
  ⟨3710336,3981733⟩,
  ⟨3710289,3981690⟩,
  ⟨3710242,3981647⟩,
  ⟨3710195,3981604⟩,
  ⟨3710148,3981561⟩,
  ⟨3710101,3981518⟩,
  ⟨3710054,3981475⟩,
  ⟨3710008,3981431⟩,
  ⟨3709961,3981388⟩,
  ⟨3709914,3981345⟩,
  ⟨3709867,3981302⟩,
  ⟨3709820,3981259⟩,
  ⟨3709773,3981216⟩,
  ⟨3709727,3981173⟩,
  ⟨3709680,3981130⟩,
  ⟨3709633,3981087⟩,
  ⟨3709586,3981044⟩,
  ⟨3709539,3981000⟩,
  ⟨3709493,3980957⟩,
  ⟨3709446,3980914⟩,
  ⟨3709399,3980871⟩,
  ⟨3709352,3980828⟩
]

theorem screenB585100Block11008_11040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11008 screenB585100Boundary11040 screenB585100Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11008 screenB585100Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11040_11072 : List CellEndpoint := [
  ⟨3709305,3980785⟩,
  ⟨3709259,3980742⟩,
  ⟨3709212,3980699⟩,
  ⟨3709165,3980656⟩,
  ⟨3709118,3980613⟩,
  ⟨3709071,3980570⟩,
  ⟨3709025,3980527⟩,
  ⟨3708978,3980484⟩,
  ⟨3708931,3980441⟩,
  ⟨3708884,3980398⟩,
  ⟨3708838,3980355⟩,
  ⟨3708791,3980312⟩,
  ⟨3708744,3980269⟩,
  ⟨3708697,3980226⟩,
  ⟨3708651,3980183⟩,
  ⟨3708604,3980140⟩,
  ⟨3708557,3980097⟩,
  ⟨3708510,3980054⟩,
  ⟨3708464,3980011⟩,
  ⟨3708417,3979968⟩,
  ⟨3708370,3979925⟩,
  ⟨3708323,3979882⟩,
  ⟨3708277,3979839⟩,
  ⟨3708230,3979796⟩,
  ⟨3708183,3979753⟩,
  ⟨3708137,3979710⟩,
  ⟨3708090,3979667⟩,
  ⟨3708043,3979624⟩,
  ⟨3707996,3979581⟩,
  ⟨3707950,3979538⟩,
  ⟨3707903,3979495⟩,
  ⟨3707856,3979452⟩
]

theorem screenB585100Block11040_11072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11040 screenB585100Boundary11072 screenB585100Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11040 screenB585100Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11072_11104 : List CellEndpoint := [
  ⟨3707810,3979409⟩,
  ⟨3707763,3979366⟩,
  ⟨3707716,3979323⟩,
  ⟨3707670,3979280⟩,
  ⟨3707623,3979237⟩,
  ⟨3707576,3979194⟩,
  ⟨3707530,3979151⟩,
  ⟨3707483,3979109⟩,
  ⟨3707436,3979066⟩,
  ⟨3707390,3979023⟩,
  ⟨3707343,3978980⟩,
  ⟨3707296,3978937⟩,
  ⟨3707250,3978894⟩,
  ⟨3707203,3978851⟩,
  ⟨3707157,3978808⟩,
  ⟨3707110,3978765⟩,
  ⟨3707063,3978722⟩,
  ⟨3707017,3978679⟩,
  ⟨3706970,3978637⟩,
  ⟨3706923,3978594⟩,
  ⟨3706877,3978551⟩,
  ⟨3706830,3978508⟩,
  ⟨3706784,3978465⟩,
  ⟨3706737,3978422⟩,
  ⟨3706690,3978379⟩,
  ⟨3706644,3978336⟩,
  ⟨3706597,3978294⟩,
  ⟨3706551,3978251⟩,
  ⟨3706504,3978208⟩,
  ⟨3706457,3978165⟩,
  ⟨3706411,3978122⟩,
  ⟨3706364,3978079⟩
]

theorem screenB585100Block11072_11104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11072 screenB585100Boundary11104 screenB585100Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11072 screenB585100Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11104_11136 : List CellEndpoint := [
  ⟨3706318,3978037⟩,
  ⟨3706271,3977994⟩,
  ⟨3706225,3977951⟩,
  ⟨3706178,3977908⟩,
  ⟨3706131,3977865⟩,
  ⟨3706085,3977822⟩,
  ⟨3706038,3977780⟩,
  ⟨3705992,3977737⟩,
  ⟨3705945,3977694⟩,
  ⟨3705899,3977651⟩,
  ⟨3705852,3977608⟩,
  ⟨3705806,3977566⟩,
  ⟨3705759,3977523⟩,
  ⟨3705713,3977480⟩,
  ⟨3705666,3977437⟩,
  ⟨3705620,3977394⟩,
  ⟨3705573,3977352⟩,
  ⟨3705527,3977309⟩,
  ⟨3705480,3977266⟩,
  ⟨3705433,3977223⟩,
  ⟨3705387,3977180⟩,
  ⟨3705340,3977138⟩,
  ⟨3705294,3977095⟩,
  ⟨3705247,3977052⟩,
  ⟨3705201,3977009⟩,
  ⟨3705155,3976967⟩,
  ⟨3705108,3976924⟩,
  ⟨3705062,3976881⟩,
  ⟨3705015,3976838⟩,
  ⟨3704969,3976796⟩,
  ⟨3704922,3976753⟩,
  ⟨3704876,3976710⟩
]

theorem screenB585100Block11104_11136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11104 screenB585100Boundary11136 screenB585100Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11104 screenB585100Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11136_11168 : List CellEndpoint := [
  ⟨3704829,3976667⟩,
  ⟨3704783,3976625⟩,
  ⟨3704736,3976582⟩,
  ⟨3704690,3976539⟩,
  ⟨3704643,3976497⟩,
  ⟨3704597,3976454⟩,
  ⟨3704550,3976411⟩,
  ⟨3704504,3976368⟩,
  ⟨3704458,3976326⟩,
  ⟨3704411,3976283⟩,
  ⟨3704365,3976240⟩,
  ⟨3704318,3976198⟩,
  ⟨3704272,3976155⟩,
  ⟨3704225,3976112⟩,
  ⟨3704179,3976070⟩,
  ⟨3704132,3976027⟩,
  ⟨3704086,3975984⟩,
  ⟨3704040,3975942⟩,
  ⟨3703993,3975899⟩,
  ⟨3703947,3975856⟩,
  ⟨3703900,3975814⟩,
  ⟨3703854,3975771⟩,
  ⟨3703808,3975728⟩,
  ⟨3703761,3975686⟩,
  ⟨3703715,3975643⟩,
  ⟨3703668,3975600⟩,
  ⟨3703622,3975558⟩,
  ⟨3703576,3975515⟩,
  ⟨3703529,3975472⟩,
  ⟨3703483,3975430⟩,
  ⟨3703437,3975387⟩,
  ⟨3703390,3975345⟩
]

theorem screenB585100Block11136_11168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11136 screenB585100Boundary11168 screenB585100Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11136 screenB585100Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11168_11200 : List CellEndpoint := [
  ⟨3703344,3975302⟩,
  ⟨3703297,3975259⟩,
  ⟨3703251,3975217⟩,
  ⟨3703205,3975174⟩,
  ⟨3703158,3975132⟩,
  ⟨3703112,3975089⟩,
  ⟨3703066,3975046⟩,
  ⟨3703019,3975004⟩,
  ⟨3702973,3974961⟩,
  ⟨3702927,3974919⟩,
  ⟨3702880,3974876⟩,
  ⟨3702834,3974833⟩,
  ⟨3702788,3974791⟩,
  ⟨3702741,3974748⟩,
  ⟨3702695,3974706⟩,
  ⟨3702649,3974663⟩,
  ⟨3702602,3974621⟩,
  ⟨3702556,3974578⟩,
  ⟨3702510,3974535⟩,
  ⟨3702464,3974493⟩,
  ⟨3702417,3974450⟩,
  ⟨3702371,3974408⟩,
  ⟨3702325,3974365⟩,
  ⟨3702278,3974323⟩,
  ⟨3702232,3974280⟩,
  ⟨3702186,3974238⟩,
  ⟨3702140,3974195⟩,
  ⟨3702093,3974153⟩,
  ⟨3702047,3974110⟩,
  ⟨3702001,3974067⟩,
  ⟨3701954,3974025⟩,
  ⟨3701908,3973982⟩
]

theorem screenB585100Block11168_11200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11168 screenB585100Boundary11200 screenB585100Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11168 screenB585100Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11200_11232 : List CellEndpoint := [
  ⟨3701862,3973940⟩,
  ⟨3701816,3973897⟩,
  ⟨3701769,3973855⟩,
  ⟨3701723,3973812⟩,
  ⟨3701677,3973770⟩,
  ⟨3701631,3973727⟩,
  ⟨3701585,3973685⟩,
  ⟨3701538,3973642⟩,
  ⟨3701492,3973600⟩,
  ⟨3701446,3973558⟩,
  ⟨3701400,3973515⟩,
  ⟨3701353,3973473⟩,
  ⟨3701307,3973430⟩,
  ⟨3701261,3973388⟩,
  ⟨3701215,3973345⟩,
  ⟨3701169,3973303⟩,
  ⟨3701122,3973260⟩,
  ⟨3701076,3973218⟩,
  ⟨3701030,3973175⟩,
  ⟨3700984,3973133⟩,
  ⟨3700938,3973090⟩,
  ⟨3700891,3973048⟩,
  ⟨3700845,3973006⟩,
  ⟨3700799,3972963⟩,
  ⟨3700753,3972921⟩,
  ⟨3700707,3972878⟩,
  ⟨3700661,3972836⟩,
  ⟨3700614,3972793⟩,
  ⟨3700568,3972751⟩,
  ⟨3700522,3972709⟩,
  ⟨3700476,3972666⟩,
  ⟨3700430,3972624⟩
]

theorem screenB585100Block11200_11232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11200 screenB585100Boundary11232 screenB585100Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11200 screenB585100Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11232_11264 : List CellEndpoint := [
  ⟨3700384,3972581⟩,
  ⟨3700338,3972539⟩,
  ⟨3700291,3972497⟩,
  ⟨3700245,3972454⟩,
  ⟨3700199,3972412⟩,
  ⟨3700153,3972369⟩,
  ⟨3700107,3972327⟩,
  ⟨3700061,3972285⟩,
  ⟨3700015,3972242⟩,
  ⟨3699969,3972200⟩,
  ⟨3699922,3972158⟩,
  ⟨3699876,3972115⟩,
  ⟨3699830,3972073⟩,
  ⟨3699784,3972030⟩,
  ⟨3699738,3971988⟩,
  ⟨3699692,3971946⟩,
  ⟨3699646,3971903⟩,
  ⟨3699600,3971861⟩,
  ⟨3699554,3971819⟩,
  ⟨3699508,3971776⟩,
  ⟨3699462,3971734⟩,
  ⟨3699415,3971692⟩,
  ⟨3699369,3971649⟩,
  ⟨3699323,3971607⟩,
  ⟨3699277,3971565⟩,
  ⟨3699231,3971522⟩,
  ⟨3699185,3971480⟩,
  ⟨3699139,3971438⟩,
  ⟨3699093,3971395⟩,
  ⟨3699047,3971353⟩,
  ⟨3699001,3971311⟩,
  ⟨3698955,3971269⟩
]

theorem screenB585100Block11232_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11232 screenB585100Boundary11264 screenB585100Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11232 screenB585100Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows10240_10304 : List CellEndpoint := screenB585100Rows10240_10272++screenB585100Rows10272_10304
theorem screenB585100Block10240_10304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary10304 screenB585100Rows10240_10304 :=
  screenB585100Block10240_10272.append screenB585100Block10272_10304

def screenB585100Rows10304_10368 : List CellEndpoint := screenB585100Rows10304_10336++screenB585100Rows10336_10368
theorem screenB585100Block10304_10368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10304 screenB585100Boundary10368 screenB585100Rows10304_10368 :=
  screenB585100Block10304_10336.append screenB585100Block10336_10368

def screenB585100Rows10240_10368 : List CellEndpoint := screenB585100Rows10240_10304++screenB585100Rows10304_10368
theorem screenB585100Block10240_10368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary10368 screenB585100Rows10240_10368 :=
  screenB585100Block10240_10304.append screenB585100Block10304_10368

def screenB585100Rows10368_10432 : List CellEndpoint := screenB585100Rows10368_10400++screenB585100Rows10400_10432
theorem screenB585100Block10368_10432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10368 screenB585100Boundary10432 screenB585100Rows10368_10432 :=
  screenB585100Block10368_10400.append screenB585100Block10400_10432

def screenB585100Rows10432_10496 : List CellEndpoint := screenB585100Rows10432_10464++screenB585100Rows10464_10496
theorem screenB585100Block10432_10496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10432 screenB585100Boundary10496 screenB585100Rows10432_10496 :=
  screenB585100Block10432_10464.append screenB585100Block10464_10496

def screenB585100Rows10368_10496 : List CellEndpoint := screenB585100Rows10368_10432++screenB585100Rows10432_10496
theorem screenB585100Block10368_10496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10368 screenB585100Boundary10496 screenB585100Rows10368_10496 :=
  screenB585100Block10368_10432.append screenB585100Block10432_10496

def screenB585100Rows10240_10496 : List CellEndpoint := screenB585100Rows10240_10368++screenB585100Rows10368_10496
theorem screenB585100Block10240_10496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary10496 screenB585100Rows10240_10496 :=
  screenB585100Block10240_10368.append screenB585100Block10368_10496

def screenB585100Rows10496_10560 : List CellEndpoint := screenB585100Rows10496_10528++screenB585100Rows10528_10560
theorem screenB585100Block10496_10560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10496 screenB585100Boundary10560 screenB585100Rows10496_10560 :=
  screenB585100Block10496_10528.append screenB585100Block10528_10560

def screenB585100Rows10560_10624 : List CellEndpoint := screenB585100Rows10560_10592++screenB585100Rows10592_10624
theorem screenB585100Block10560_10624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10560 screenB585100Boundary10624 screenB585100Rows10560_10624 :=
  screenB585100Block10560_10592.append screenB585100Block10592_10624

def screenB585100Rows10496_10624 : List CellEndpoint := screenB585100Rows10496_10560++screenB585100Rows10560_10624
theorem screenB585100Block10496_10624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10496 screenB585100Boundary10624 screenB585100Rows10496_10624 :=
  screenB585100Block10496_10560.append screenB585100Block10560_10624

def screenB585100Rows10624_10688 : List CellEndpoint := screenB585100Rows10624_10656++screenB585100Rows10656_10688
theorem screenB585100Block10624_10688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10624 screenB585100Boundary10688 screenB585100Rows10624_10688 :=
  screenB585100Block10624_10656.append screenB585100Block10656_10688

def screenB585100Rows10688_10752 : List CellEndpoint := screenB585100Rows10688_10720++screenB585100Rows10720_10752
theorem screenB585100Block10688_10752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10688 screenB585100Boundary10752 screenB585100Rows10688_10752 :=
  screenB585100Block10688_10720.append screenB585100Block10720_10752

def screenB585100Rows10624_10752 : List CellEndpoint := screenB585100Rows10624_10688++screenB585100Rows10688_10752
theorem screenB585100Block10624_10752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10624 screenB585100Boundary10752 screenB585100Rows10624_10752 :=
  screenB585100Block10624_10688.append screenB585100Block10688_10752

def screenB585100Rows10496_10752 : List CellEndpoint := screenB585100Rows10496_10624++screenB585100Rows10624_10752
theorem screenB585100Block10496_10752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10496 screenB585100Boundary10752 screenB585100Rows10496_10752 :=
  screenB585100Block10496_10624.append screenB585100Block10624_10752

def screenB585100Rows10240_10752 : List CellEndpoint := screenB585100Rows10240_10496++screenB585100Rows10496_10752
theorem screenB585100Block10240_10752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary10752 screenB585100Rows10240_10752 :=
  screenB585100Block10240_10496.append screenB585100Block10496_10752

def screenB585100Rows10752_10816 : List CellEndpoint := screenB585100Rows10752_10784++screenB585100Rows10784_10816
theorem screenB585100Block10752_10816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10752 screenB585100Boundary10816 screenB585100Rows10752_10816 :=
  screenB585100Block10752_10784.append screenB585100Block10784_10816

def screenB585100Rows10816_10880 : List CellEndpoint := screenB585100Rows10816_10848++screenB585100Rows10848_10880
theorem screenB585100Block10816_10880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10816 screenB585100Boundary10880 screenB585100Rows10816_10880 :=
  screenB585100Block10816_10848.append screenB585100Block10848_10880

def screenB585100Rows10752_10880 : List CellEndpoint := screenB585100Rows10752_10816++screenB585100Rows10816_10880
theorem screenB585100Block10752_10880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10752 screenB585100Boundary10880 screenB585100Rows10752_10880 :=
  screenB585100Block10752_10816.append screenB585100Block10816_10880

def screenB585100Rows10880_10944 : List CellEndpoint := screenB585100Rows10880_10912++screenB585100Rows10912_10944
theorem screenB585100Block10880_10944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10880 screenB585100Boundary10944 screenB585100Rows10880_10944 :=
  screenB585100Block10880_10912.append screenB585100Block10912_10944

def screenB585100Rows10944_11008 : List CellEndpoint := screenB585100Rows10944_10976++screenB585100Rows10976_11008
theorem screenB585100Block10944_11008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10944 screenB585100Boundary11008 screenB585100Rows10944_11008 :=
  screenB585100Block10944_10976.append screenB585100Block10976_11008

def screenB585100Rows10880_11008 : List CellEndpoint := screenB585100Rows10880_10944++screenB585100Rows10944_11008
theorem screenB585100Block10880_11008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10880 screenB585100Boundary11008 screenB585100Rows10880_11008 :=
  screenB585100Block10880_10944.append screenB585100Block10944_11008

def screenB585100Rows10752_11008 : List CellEndpoint := screenB585100Rows10752_10880++screenB585100Rows10880_11008
theorem screenB585100Block10752_11008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10752 screenB585100Boundary11008 screenB585100Rows10752_11008 :=
  screenB585100Block10752_10880.append screenB585100Block10880_11008

def screenB585100Rows11008_11072 : List CellEndpoint := screenB585100Rows11008_11040++screenB585100Rows11040_11072
theorem screenB585100Block11008_11072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11008 screenB585100Boundary11072 screenB585100Rows11008_11072 :=
  screenB585100Block11008_11040.append screenB585100Block11040_11072

def screenB585100Rows11072_11136 : List CellEndpoint := screenB585100Rows11072_11104++screenB585100Rows11104_11136
theorem screenB585100Block11072_11136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11072 screenB585100Boundary11136 screenB585100Rows11072_11136 :=
  screenB585100Block11072_11104.append screenB585100Block11104_11136

def screenB585100Rows11008_11136 : List CellEndpoint := screenB585100Rows11008_11072++screenB585100Rows11072_11136
theorem screenB585100Block11008_11136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11008 screenB585100Boundary11136 screenB585100Rows11008_11136 :=
  screenB585100Block11008_11072.append screenB585100Block11072_11136

def screenB585100Rows11136_11200 : List CellEndpoint := screenB585100Rows11136_11168++screenB585100Rows11168_11200
theorem screenB585100Block11136_11200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11136 screenB585100Boundary11200 screenB585100Rows11136_11200 :=
  screenB585100Block11136_11168.append screenB585100Block11168_11200

def screenB585100Rows11200_11264 : List CellEndpoint := screenB585100Rows11200_11232++screenB585100Rows11232_11264
theorem screenB585100Block11200_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11200 screenB585100Boundary11264 screenB585100Rows11200_11264 :=
  screenB585100Block11200_11232.append screenB585100Block11232_11264

def screenB585100Rows11136_11264 : List CellEndpoint := screenB585100Rows11136_11200++screenB585100Rows11200_11264
theorem screenB585100Block11136_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11136 screenB585100Boundary11264 screenB585100Rows11136_11264 :=
  screenB585100Block11136_11200.append screenB585100Block11200_11264

def screenB585100Rows11008_11264 : List CellEndpoint := screenB585100Rows11008_11136++screenB585100Rows11136_11264
theorem screenB585100Block11008_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11008 screenB585100Boundary11264 screenB585100Rows11008_11264 :=
  screenB585100Block11008_11136.append screenB585100Block11136_11264

def screenB585100Rows10752_11264 : List CellEndpoint := screenB585100Rows10752_11008++screenB585100Rows11008_11264
theorem screenB585100Block10752_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10752 screenB585100Boundary11264 screenB585100Rows10752_11264 :=
  screenB585100Block10752_11008.append screenB585100Block11008_11264

def screenB585100Rows10240_11264 : List CellEndpoint := screenB585100Rows10240_10752++screenB585100Rows10752_11264
theorem screenB585100Block10240_11264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary11264 screenB585100Rows10240_11264 :=
  screenB585100Block10240_10752.append screenB585100Block10752_11264

end V8.RealModel.ScreenGrid
