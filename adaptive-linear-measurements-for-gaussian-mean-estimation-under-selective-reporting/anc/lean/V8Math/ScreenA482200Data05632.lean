import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows05632_05664 : List CellEndpoint := [
  ⟨3990645,4244018⟩,
  ⟨3990560,4243938⟩,
  ⟨3990476,4243859⟩,
  ⟨3990392,4243779⟩,
  ⟨3990308,4243700⟩,
  ⟨3990224,4243620⟩,
  ⟨3990139,4243540⟩,
  ⟨3990055,4243461⟩,
  ⟨3989971,4243381⟩,
  ⟨3989887,4243302⟩,
  ⟨3989803,4243222⟩,
  ⟨3989719,4243143⟩,
  ⟨3989635,4243063⟩,
  ⟨3989551,4242984⟩,
  ⟨3989467,4242904⟩,
  ⟨3989383,4242825⟩,
  ⟨3989299,4242745⟩,
  ⟨3989215,4242666⟩,
  ⟨3989131,4242586⟩,
  ⟨3989047,4242507⟩,
  ⟨3988963,4242428⟩,
  ⟨3988879,4242348⟩,
  ⟨3988795,4242269⟩,
  ⟨3988711,4242190⟩,
  ⟨3988627,4242110⟩,
  ⟨3988543,4242031⟩,
  ⟨3988459,4241952⟩,
  ⟨3988375,4241872⟩,
  ⟨3988291,4241793⟩,
  ⟨3988208,4241714⟩,
  ⟨3988124,4241634⟩,
  ⟨3988040,4241555⟩
]

theorem screenA482200Block05632_05664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05632 screenA482200Boundary05664 screenA482200Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5632 screenA482200Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05664_05696 : List CellEndpoint := [
  ⟨3987956,4241476⟩,
  ⟨3987872,4241397⟩,
  ⟨3987789,4241317⟩,
  ⟨3987705,4241238⟩,
  ⟨3987621,4241159⟩,
  ⟨3987537,4241080⟩,
  ⟨3987454,4241001⟩,
  ⟨3987370,4240922⟩,
  ⟨3987286,4240842⟩,
  ⟨3987202,4240763⟩,
  ⟨3987119,4240684⟩,
  ⟨3987035,4240605⟩,
  ⟨3986951,4240526⟩,
  ⟨3986868,4240447⟩,
  ⟨3986784,4240368⟩,
  ⟨3986701,4240289⟩,
  ⟨3986617,4240210⟩,
  ⟨3986533,4240131⟩,
  ⟨3986450,4240052⟩,
  ⟨3986366,4239973⟩,
  ⟨3986283,4239894⟩,
  ⟨3986199,4239815⟩,
  ⟨3986116,4239736⟩,
  ⟨3986032,4239657⟩,
  ⟨3985949,4239578⟩,
  ⟨3985865,4239499⟩,
  ⟨3985782,4239420⟩,
  ⟨3985698,4239341⟩,
  ⟨3985615,4239262⟩,
  ⟨3985531,4239183⟩,
  ⟨3985448,4239104⟩,
  ⟨3985365,4239026⟩
]

theorem screenA482200Block05664_05696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05664 screenA482200Boundary05696 screenA482200Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5664 screenA482200Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05696_05728 : List CellEndpoint := [
  ⟨3985281,4238947⟩,
  ⟨3985198,4238868⟩,
  ⟨3985114,4238789⟩,
  ⟨3985031,4238710⟩,
  ⟨3984948,4238632⟩,
  ⟨3984864,4238553⟩,
  ⟨3984781,4238474⟩,
  ⟨3984698,4238395⟩,
  ⟨3984615,4238316⟩,
  ⟨3984531,4238238⟩,
  ⟨3984448,4238159⟩,
  ⟨3984365,4238080⟩,
  ⟨3984282,4238002⟩,
  ⟨3984198,4237923⟩,
  ⟨3984115,4237844⟩,
  ⟨3984032,4237766⟩,
  ⟨3983949,4237687⟩,
  ⟨3983866,4237608⟩,
  ⟨3983782,4237530⟩,
  ⟨3983699,4237451⟩,
  ⟨3983616,4237373⟩,
  ⟨3983533,4237294⟩,
  ⟨3983450,4237215⟩,
  ⟨3983367,4237137⟩,
  ⟨3983284,4237058⟩,
  ⟨3983201,4236980⟩,
  ⟨3983118,4236901⟩,
  ⟨3983035,4236823⟩,
  ⟨3982952,4236744⟩,
  ⟨3982869,4236666⟩,
  ⟨3982786,4236587⟩,
  ⟨3982703,4236509⟩
]

theorem screenA482200Block05696_05728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05696 screenA482200Boundary05728 screenA482200Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5696 screenA482200Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05728_05760 : List CellEndpoint := [
  ⟨3982620,4236430⟩,
  ⟨3982537,4236352⟩,
  ⟨3982454,4236274⟩,
  ⟨3982371,4236195⟩,
  ⟨3982288,4236117⟩,
  ⟨3982205,4236038⟩,
  ⟨3982122,4235960⟩,
  ⟨3982039,4235882⟩,
  ⟨3981956,4235803⟩,
  ⟨3981873,4235725⟩,
  ⟨3981791,4235647⟩,
  ⟨3981708,4235568⟩,
  ⟨3981625,4235490⟩,
  ⟨3981542,4235412⟩,
  ⟨3981459,4235333⟩,
  ⟨3981377,4235255⟩,
  ⟨3981294,4235177⟩,
  ⟨3981211,4235099⟩,
  ⟨3981128,4235021⟩,
  ⟨3981046,4234942⟩,
  ⟨3980963,4234864⟩,
  ⟨3980880,4234786⟩,
  ⟨3980797,4234708⟩,
  ⟨3980715,4234630⟩,
  ⟨3980632,4234551⟩,
  ⟨3980549,4234473⟩,
  ⟨3980467,4234395⟩,
  ⟨3980384,4234317⟩,
  ⟨3980302,4234239⟩,
  ⟨3980219,4234161⟩,
  ⟨3980136,4234083⟩,
  ⟨3980054,4234005⟩
]

theorem screenA482200Block05728_05760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05728 screenA482200Boundary05760 screenA482200Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5728 screenA482200Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05760_05792 : List CellEndpoint := [
  ⟨3979971,4233927⟩,
  ⟨3979889,4233849⟩,
  ⟨3979806,4233771⟩,
  ⟨3979724,4233693⟩,
  ⟨3979641,4233615⟩,
  ⟨3979559,4233537⟩,
  ⟨3979476,4233459⟩,
  ⟨3979394,4233381⟩,
  ⟨3979311,4233303⟩,
  ⟨3979229,4233225⟩,
  ⟨3979146,4233147⟩,
  ⟨3979064,4233069⟩,
  ⟨3978981,4232991⟩,
  ⟨3978899,4232913⟩,
  ⟨3978817,4232835⟩,
  ⟨3978734,4232757⟩,
  ⟨3978652,4232680⟩,
  ⟨3978570,4232602⟩,
  ⟨3978487,4232524⟩,
  ⟨3978405,4232446⟩,
  ⟨3978323,4232368⟩,
  ⟨3978240,4232291⟩,
  ⟨3978158,4232213⟩,
  ⟨3978076,4232135⟩,
  ⟨3977993,4232057⟩,
  ⟨3977911,4231979⟩,
  ⟨3977829,4231902⟩,
  ⟨3977747,4231824⟩,
  ⟨3977665,4231746⟩,
  ⟨3977582,4231669⟩,
  ⟨3977500,4231591⟩,
  ⟨3977418,4231513⟩
]

theorem screenA482200Block05760_05792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05760 screenA482200Boundary05792 screenA482200Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5760 screenA482200Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05792_05824 : List CellEndpoint := [
  ⟨3977336,4231436⟩,
  ⟨3977254,4231358⟩,
  ⟨3977172,4231280⟩,
  ⟨3977089,4231203⟩,
  ⟨3977007,4231125⟩,
  ⟨3976925,4231047⟩,
  ⟨3976843,4230970⟩,
  ⟨3976761,4230892⟩,
  ⟨3976679,4230815⟩,
  ⟨3976597,4230737⟩,
  ⟨3976515,4230660⟩,
  ⟨3976433,4230582⟩,
  ⟨3976351,4230505⟩,
  ⟨3976269,4230427⟩,
  ⟨3976187,4230350⟩,
  ⟨3976105,4230272⟩,
  ⟨3976023,4230195⟩,
  ⟨3975941,4230117⟩,
  ⟨3975859,4230040⟩,
  ⟨3975777,4229962⟩,
  ⟨3975695,4229885⟩,
  ⟨3975613,4229808⟩,
  ⟨3975532,4229730⟩,
  ⟨3975450,4229653⟩,
  ⟨3975368,4229575⟩,
  ⟨3975286,4229498⟩,
  ⟨3975204,4229421⟩,
  ⟨3975122,4229343⟩,
  ⟨3975040,4229266⟩,
  ⟨3974959,4229189⟩,
  ⟨3974877,4229111⟩,
  ⟨3974795,4229034⟩
]

theorem screenA482200Block05792_05824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05792 screenA482200Boundary05824 screenA482200Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5792 screenA482200Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05824_05856 : List CellEndpoint := [
  ⟨3974713,4228957⟩,
  ⟨3974632,4228880⟩,
  ⟨3974550,4228802⟩,
  ⟨3974468,4228725⟩,
  ⟨3974386,4228648⟩,
  ⟨3974305,4228571⟩,
  ⟨3974223,4228493⟩,
  ⟨3974141,4228416⟩,
  ⟨3974060,4228339⟩,
  ⟨3973978,4228262⟩,
  ⟨3973896,4228185⟩,
  ⟨3973815,4228108⟩,
  ⟨3973733,4228030⟩,
  ⟨3973652,4227953⟩,
  ⟨3973570,4227876⟩,
  ⟨3973488,4227799⟩,
  ⟨3973407,4227722⟩,
  ⟨3973325,4227645⟩,
  ⟨3973244,4227568⟩,
  ⟨3973162,4227491⟩,
  ⟨3973081,4227414⟩,
  ⟨3972999,4227337⟩,
  ⟨3972918,4227260⟩,
  ⟨3972836,4227183⟩,
  ⟨3972755,4227106⟩,
  ⟨3972673,4227029⟩,
  ⟨3972592,4226952⟩,
  ⟨3972511,4226875⟩,
  ⟨3972429,4226798⟩,
  ⟨3972348,4226721⟩,
  ⟨3972266,4226644⟩,
  ⟨3972185,4226567⟩
]

theorem screenA482200Block05824_05856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05824 screenA482200Boundary05856 screenA482200Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5824 screenA482200Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05856_05888 : List CellEndpoint := [
  ⟨3972104,4226490⟩,
  ⟨3972022,4226413⟩,
  ⟨3971941,4226337⟩,
  ⟨3971860,4226260⟩,
  ⟨3971778,4226183⟩,
  ⟨3971697,4226106⟩,
  ⟨3971616,4226029⟩,
  ⟨3971535,4225952⟩,
  ⟨3971453,4225876⟩,
  ⟨3971372,4225799⟩,
  ⟨3971291,4225722⟩,
  ⟨3971210,4225645⟩,
  ⟨3971128,4225569⟩,
  ⟨3971047,4225492⟩,
  ⟨3970966,4225415⟩,
  ⟨3970885,4225338⟩,
  ⟨3970804,4225262⟩,
  ⟨3970722,4225185⟩,
  ⟨3970641,4225108⟩,
  ⟨3970560,4225032⟩,
  ⟨3970479,4224955⟩,
  ⟨3970398,4224878⟩,
  ⟨3970317,4224802⟩,
  ⟨3970236,4224725⟩,
  ⟨3970155,4224648⟩,
  ⟨3970074,4224572⟩,
  ⟨3969993,4224495⟩,
  ⟨3969912,4224419⟩,
  ⟨3969831,4224342⟩,
  ⟨3969750,4224266⟩,
  ⟨3969669,4224189⟩,
  ⟨3969588,4224113⟩
]

theorem screenA482200Block05856_05888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05856 screenA482200Boundary05888 screenA482200Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5856 screenA482200Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05888_05920 : List CellEndpoint := [
  ⟨3969507,4224036⟩,
  ⟨3969426,4223960⟩,
  ⟨3969345,4223883⟩,
  ⟨3969264,4223807⟩,
  ⟨3969183,4223730⟩,
  ⟨3969102,4223654⟩,
  ⟨3969021,4223577⟩,
  ⟨3968940,4223501⟩,
  ⟨3968859,4223424⟩,
  ⟨3968778,4223348⟩,
  ⟨3968698,4223271⟩,
  ⟨3968617,4223195⟩,
  ⟨3968536,4223119⟩,
  ⟨3968455,4223042⟩,
  ⟨3968374,4222966⟩,
  ⟨3968294,4222890⟩,
  ⟨3968213,4222813⟩,
  ⟨3968132,4222737⟩,
  ⟨3968051,4222661⟩,
  ⟨3967971,4222584⟩,
  ⟨3967890,4222508⟩,
  ⟨3967809,4222432⟩,
  ⟨3967728,4222356⟩,
  ⟨3967648,4222279⟩,
  ⟨3967567,4222203⟩,
  ⟨3967486,4222127⟩,
  ⟨3967406,4222051⟩,
  ⟨3967325,4221975⟩,
  ⟨3967244,4221898⟩,
  ⟨3967164,4221822⟩,
  ⟨3967083,4221746⟩,
  ⟨3967003,4221670⟩
]

theorem screenA482200Block05888_05920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05888 screenA482200Boundary05920 screenA482200Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5888 screenA482200Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05920_05952 : List CellEndpoint := [
  ⟨3966922,4221594⟩,
  ⟨3966842,4221518⟩,
  ⟨3966761,4221441⟩,
  ⟨3966680,4221365⟩,
  ⟨3966600,4221289⟩,
  ⟨3966519,4221213⟩,
  ⟨3966439,4221137⟩,
  ⟨3966358,4221061⟩,
  ⟨3966278,4220985⟩,
  ⟨3966197,4220909⟩,
  ⟨3966117,4220833⟩,
  ⟨3966037,4220757⟩,
  ⟨3965956,4220681⟩,
  ⟨3965876,4220605⟩,
  ⟨3965795,4220529⟩,
  ⟨3965715,4220453⟩,
  ⟨3965634,4220377⟩,
  ⟨3965554,4220301⟩,
  ⟨3965474,4220225⟩,
  ⟨3965393,4220149⟩,
  ⟨3965313,4220073⟩,
  ⟨3965233,4219997⟩,
  ⟨3965152,4219921⟩,
  ⟨3965072,4219846⟩,
  ⟨3964992,4219770⟩,
  ⟨3964911,4219694⟩,
  ⟨3964831,4219618⟩,
  ⟨3964751,4219542⟩,
  ⟨3964671,4219466⟩,
  ⟨3964591,4219391⟩,
  ⟨3964510,4219315⟩,
  ⟨3964430,4219239⟩
]

theorem screenA482200Block05920_05952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05920 screenA482200Boundary05952 screenA482200Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5920 screenA482200Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05952_05984 : List CellEndpoint := [
  ⟨3964350,4219163⟩,
  ⟨3964270,4219087⟩,
  ⟨3964190,4219012⟩,
  ⟨3964109,4218936⟩,
  ⟨3964029,4218860⟩,
  ⟨3963949,4218785⟩,
  ⟨3963869,4218709⟩,
  ⟨3963789,4218633⟩,
  ⟨3963709,4218557⟩,
  ⟨3963629,4218482⟩,
  ⟨3963549,4218406⟩,
  ⟨3963469,4218331⟩,
  ⟨3963388,4218255⟩,
  ⟨3963308,4218179⟩,
  ⟨3963228,4218104⟩,
  ⟨3963148,4218028⟩,
  ⟨3963068,4217952⟩,
  ⟨3962988,4217877⟩,
  ⟨3962908,4217801⟩,
  ⟨3962828,4217726⟩,
  ⟨3962748,4217650⟩,
  ⟨3962669,4217575⟩,
  ⟨3962589,4217499⟩,
  ⟨3962509,4217424⟩,
  ⟨3962429,4217348⟩,
  ⟨3962349,4217273⟩,
  ⟨3962269,4217197⟩,
  ⟨3962189,4217122⟩,
  ⟨3962109,4217046⟩,
  ⟨3962029,4216971⟩,
  ⟨3961950,4216895⟩,
  ⟨3961870,4216820⟩
]

theorem screenA482200Block05952_05984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05952 screenA482200Boundary05984 screenA482200Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5952 screenA482200Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05984_06016 : List CellEndpoint := [
  ⟨3961790,4216745⟩,
  ⟨3961710,4216669⟩,
  ⟨3961630,4216594⟩,
  ⟨3961551,4216518⟩,
  ⟨3961471,4216443⟩,
  ⟨3961391,4216368⟩,
  ⟨3961311,4216292⟩,
  ⟨3961232,4216217⟩,
  ⟨3961152,4216142⟩,
  ⟨3961072,4216066⟩,
  ⟨3960992,4215991⟩,
  ⟨3960913,4215916⟩,
  ⟨3960833,4215841⟩,
  ⟨3960753,4215765⟩,
  ⟨3960674,4215690⟩,
  ⟨3960594,4215615⟩,
  ⟨3960515,4215540⟩,
  ⟨3960435,4215464⟩,
  ⟨3960355,4215389⟩,
  ⟨3960276,4215314⟩,
  ⟨3960196,4215239⟩,
  ⟨3960117,4215164⟩,
  ⟨3960037,4215089⟩,
  ⟨3959957,4215013⟩,
  ⟨3959878,4214938⟩,
  ⟨3959798,4214863⟩,
  ⟨3959719,4214788⟩,
  ⟨3959639,4214713⟩,
  ⟨3959560,4214638⟩,
  ⟨3959480,4214563⟩,
  ⟨3959401,4214488⟩,
  ⟨3959322,4214413⟩
]

theorem screenA482200Block05984_06016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05984 screenA482200Boundary06016 screenA482200Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5984 screenA482200Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06016_06048 : List CellEndpoint := [
  ⟨3959242,4214338⟩,
  ⟨3959163,4214263⟩,
  ⟨3959083,4214187⟩,
  ⟨3959004,4214112⟩,
  ⟨3958924,4214037⟩,
  ⟨3958845,4213963⟩,
  ⟨3958766,4213888⟩,
  ⟨3958686,4213813⟩,
  ⟨3958607,4213738⟩,
  ⟨3958528,4213663⟩,
  ⟨3958448,4213588⟩,
  ⟨3958369,4213513⟩,
  ⟨3958290,4213438⟩,
  ⟨3958210,4213363⟩,
  ⟨3958131,4213288⟩,
  ⟨3958052,4213213⟩,
  ⟨3957973,4213138⟩,
  ⟨3957893,4213064⟩,
  ⟨3957814,4212989⟩,
  ⟨3957735,4212914⟩,
  ⟨3957656,4212839⟩,
  ⟨3957577,4212764⟩,
  ⟨3957497,4212689⟩,
  ⟨3957418,4212615⟩,
  ⟨3957339,4212540⟩,
  ⟨3957260,4212465⟩,
  ⟨3957181,4212390⟩,
  ⟨3957102,4212316⟩,
  ⟨3957023,4212241⟩,
  ⟨3956943,4212166⟩,
  ⟨3956864,4212091⟩,
  ⟨3956785,4212017⟩
]

theorem screenA482200Block06016_06048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06016 screenA482200Boundary06048 screenA482200Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6016 screenA482200Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06048_06080 : List CellEndpoint := [
  ⟨3956706,4211942⟩,
  ⟨3956627,4211867⟩,
  ⟨3956548,4211793⟩,
  ⟨3956469,4211718⟩,
  ⟨3956390,4211643⟩,
  ⟨3956311,4211569⟩,
  ⟨3956232,4211494⟩,
  ⟨3956153,4211420⟩,
  ⟨3956074,4211345⟩,
  ⟨3955995,4211270⟩,
  ⟨3955916,4211196⟩,
  ⟨3955837,4211121⟩,
  ⟨3955758,4211047⟩,
  ⟨3955679,4210972⟩,
  ⟨3955601,4210898⟩,
  ⟨3955522,4210823⟩,
  ⟨3955443,4210749⟩,
  ⟨3955364,4210674⟩,
  ⟨3955285,4210600⟩,
  ⟨3955206,4210525⟩,
  ⟨3955127,4210451⟩,
  ⟨3955049,4210376⟩,
  ⟨3954970,4210302⟩,
  ⟨3954891,4210227⟩,
  ⟨3954812,4210153⟩,
  ⟨3954733,4210079⟩,
  ⟨3954655,4210004⟩,
  ⟨3954576,4209930⟩,
  ⟨3954497,4209855⟩,
  ⟨3954418,4209781⟩,
  ⟨3954340,4209707⟩,
  ⟨3954261,4209632⟩
]

theorem screenA482200Block06048_06080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06048 screenA482200Boundary06080 screenA482200Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6048 screenA482200Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06080_06112 : List CellEndpoint := [
  ⟨3954182,4209558⟩,
  ⟨3954104,4209484⟩,
  ⟨3954025,4209409⟩,
  ⟨3953946,4209335⟩,
  ⟨3953868,4209261⟩,
  ⟨3953789,4209186⟩,
  ⟨3953710,4209112⟩,
  ⟨3953632,4209038⟩,
  ⟨3953553,4208964⟩,
  ⟨3953475,4208889⟩,
  ⟨3953396,4208815⟩,
  ⟨3953317,4208741⟩,
  ⟨3953239,4208667⟩,
  ⟨3953160,4208593⟩,
  ⟨3953082,4208518⟩,
  ⟨3953003,4208444⟩,
  ⟨3952925,4208370⟩,
  ⟨3952846,4208296⟩,
  ⟨3952768,4208222⟩,
  ⟨3952689,4208148⟩,
  ⟨3952611,4208074⟩,
  ⟨3952532,4208000⟩,
  ⟨3952454,4207925⟩,
  ⟨3952375,4207851⟩,
  ⟨3952297,4207777⟩,
  ⟨3952219,4207703⟩,
  ⟨3952140,4207629⟩,
  ⟨3952062,4207555⟩,
  ⟨3951983,4207481⟩,
  ⟨3951905,4207407⟩,
  ⟨3951827,4207333⟩,
  ⟨3951748,4207259⟩
]

theorem screenA482200Block06080_06112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06080 screenA482200Boundary06112 screenA482200Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6080 screenA482200Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06112_06144 : List CellEndpoint := [
  ⟨3951670,4207185⟩,
  ⟨3951592,4207111⟩,
  ⟨3951513,4207037⟩,
  ⟨3951435,4206963⟩,
  ⟨3951357,4206889⟩,
  ⟨3951279,4206815⟩,
  ⟨3951200,4206742⟩,
  ⟨3951122,4206668⟩,
  ⟨3951044,4206594⟩,
  ⟨3950966,4206520⟩,
  ⟨3950887,4206446⟩,
  ⟨3950809,4206372⟩,
  ⟨3950731,4206298⟩,
  ⟨3950653,4206224⟩,
  ⟨3950575,4206151⟩,
  ⟨3950496,4206077⟩,
  ⟨3950418,4206003⟩,
  ⟨3950340,4205929⟩,
  ⟨3950262,4205855⟩,
  ⟨3950184,4205782⟩,
  ⟨3950106,4205708⟩,
  ⟨3950028,4205634⟩,
  ⟨3949950,4205560⟩,
  ⟨3949872,4205487⟩,
  ⟨3949793,4205413⟩,
  ⟨3949715,4205339⟩,
  ⟨3949637,4205266⟩,
  ⟨3949559,4205192⟩,
  ⟨3949481,4205118⟩,
  ⟨3949403,4205045⟩,
  ⟨3949325,4204971⟩,
  ⟨3949247,4204897⟩
]

theorem screenA482200Block06112_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06112 screenA482200Boundary06144 screenA482200Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6112 screenA482200Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05632_05696 : List CellEndpoint := screenA482200Rows05632_05664++screenA482200Rows05664_05696
theorem screenA482200Block05632_05696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05632 screenA482200Boundary05696 screenA482200Rows05632_05696 :=
  screenA482200Block05632_05664.append screenA482200Block05664_05696

def screenA482200Rows05696_05760 : List CellEndpoint := screenA482200Rows05696_05728++screenA482200Rows05728_05760
theorem screenA482200Block05696_05760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05696 screenA482200Boundary05760 screenA482200Rows05696_05760 :=
  screenA482200Block05696_05728.append screenA482200Block05728_05760

def screenA482200Rows05632_05760 : List CellEndpoint := screenA482200Rows05632_05696++screenA482200Rows05696_05760
theorem screenA482200Block05632_05760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05632 screenA482200Boundary05760 screenA482200Rows05632_05760 :=
  screenA482200Block05632_05696.append screenA482200Block05696_05760

def screenA482200Rows05760_05824 : List CellEndpoint := screenA482200Rows05760_05792++screenA482200Rows05792_05824
theorem screenA482200Block05760_05824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05760 screenA482200Boundary05824 screenA482200Rows05760_05824 :=
  screenA482200Block05760_05792.append screenA482200Block05792_05824

def screenA482200Rows05824_05888 : List CellEndpoint := screenA482200Rows05824_05856++screenA482200Rows05856_05888
theorem screenA482200Block05824_05888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05824 screenA482200Boundary05888 screenA482200Rows05824_05888 :=
  screenA482200Block05824_05856.append screenA482200Block05856_05888

def screenA482200Rows05760_05888 : List CellEndpoint := screenA482200Rows05760_05824++screenA482200Rows05824_05888
theorem screenA482200Block05760_05888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05760 screenA482200Boundary05888 screenA482200Rows05760_05888 :=
  screenA482200Block05760_05824.append screenA482200Block05824_05888

def screenA482200Rows05632_05888 : List CellEndpoint := screenA482200Rows05632_05760++screenA482200Rows05760_05888
theorem screenA482200Block05632_05888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05632 screenA482200Boundary05888 screenA482200Rows05632_05888 :=
  screenA482200Block05632_05760.append screenA482200Block05760_05888

def screenA482200Rows05888_05952 : List CellEndpoint := screenA482200Rows05888_05920++screenA482200Rows05920_05952
theorem screenA482200Block05888_05952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05888 screenA482200Boundary05952 screenA482200Rows05888_05952 :=
  screenA482200Block05888_05920.append screenA482200Block05920_05952

def screenA482200Rows05952_06016 : List CellEndpoint := screenA482200Rows05952_05984++screenA482200Rows05984_06016
theorem screenA482200Block05952_06016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05952 screenA482200Boundary06016 screenA482200Rows05952_06016 :=
  screenA482200Block05952_05984.append screenA482200Block05984_06016

def screenA482200Rows05888_06016 : List CellEndpoint := screenA482200Rows05888_05952++screenA482200Rows05952_06016
theorem screenA482200Block05888_06016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05888 screenA482200Boundary06016 screenA482200Rows05888_06016 :=
  screenA482200Block05888_05952.append screenA482200Block05952_06016

def screenA482200Rows06016_06080 : List CellEndpoint := screenA482200Rows06016_06048++screenA482200Rows06048_06080
theorem screenA482200Block06016_06080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06016 screenA482200Boundary06080 screenA482200Rows06016_06080 :=
  screenA482200Block06016_06048.append screenA482200Block06048_06080

def screenA482200Rows06080_06144 : List CellEndpoint := screenA482200Rows06080_06112++screenA482200Rows06112_06144
theorem screenA482200Block06080_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06080 screenA482200Boundary06144 screenA482200Rows06080_06144 :=
  screenA482200Block06080_06112.append screenA482200Block06112_06144

def screenA482200Rows06016_06144 : List CellEndpoint := screenA482200Rows06016_06080++screenA482200Rows06080_06144
theorem screenA482200Block06016_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06016 screenA482200Boundary06144 screenA482200Rows06016_06144 :=
  screenA482200Block06016_06080.append screenA482200Block06080_06144

def screenA482200Rows05888_06144 : List CellEndpoint := screenA482200Rows05888_06016++screenA482200Rows06016_06144
theorem screenA482200Block05888_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05888 screenA482200Boundary06144 screenA482200Rows05888_06144 :=
  screenA482200Block05888_06016.append screenA482200Block06016_06144

def screenA482200Rows05632_06144 : List CellEndpoint := screenA482200Rows05632_05888++screenA482200Rows05888_06144
theorem screenA482200Block05632_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05632 screenA482200Boundary06144 screenA482200Rows05632_06144 :=
  screenA482200Block05632_05888.append screenA482200Block05888_06144

end V8.RealModel.ScreenGrid
