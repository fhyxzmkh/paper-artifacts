import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows06144_06176 : List CellEndpoint := [
  ⟨3986951,4240544⟩,
  ⟨3986874,4240470⟩,
  ⟨3986796,4240397⟩,
  ⟨3986719,4240324⟩,
  ⟨3986642,4240251⟩,
  ⟨3986564,4240178⟩,
  ⟨3986487,4240105⟩,
  ⟨3986410,4240032⟩,
  ⟨3986333,4239959⟩,
  ⟨3986256,4239886⟩,
  ⟨3986178,4239813⟩,
  ⟨3986101,4239740⟩,
  ⟨3986024,4239668⟩,
  ⟨3985947,4239595⟩,
  ⟨3985870,4239522⟩,
  ⟨3985793,4239449⟩,
  ⟨3985715,4239376⟩,
  ⟨3985638,4239303⟩,
  ⟨3985561,4239230⟩,
  ⟨3985484,4239157⟩,
  ⟨3985407,4239084⟩,
  ⟨3985330,4239012⟩,
  ⟨3985253,4238939⟩,
  ⟨3985176,4238866⟩,
  ⟨3985099,4238793⟩,
  ⟨3985022,4238720⟩,
  ⟨3984945,4238648⟩,
  ⟨3984868,4238575⟩,
  ⟨3984791,4238502⟩,
  ⟨3984714,4238429⟩,
  ⟨3984637,4238356⟩,
  ⟨3984560,4238284⟩
]

theorem screenB558500Block06144_06176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary06176 screenB558500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6144 screenB558500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06176_06208 : List CellEndpoint := [
  ⟨3984483,4238211⟩,
  ⟨3984406,4238138⟩,
  ⟨3984329,4238066⟩,
  ⟨3984252,4237993⟩,
  ⟨3984175,4237920⟩,
  ⟨3984098,4237848⟩,
  ⟨3984021,4237775⟩,
  ⟨3983944,4237702⟩,
  ⟨3983867,4237630⟩,
  ⟨3983791,4237557⟩,
  ⟨3983714,4237484⟩,
  ⟨3983637,4237412⟩,
  ⟨3983560,4237339⟩,
  ⟨3983483,4237267⟩,
  ⟨3983406,4237194⟩,
  ⟨3983330,4237121⟩,
  ⟨3983253,4237049⟩,
  ⟨3983176,4236976⟩,
  ⟨3983099,4236904⟩,
  ⟨3983023,4236831⟩,
  ⟨3982946,4236759⟩,
  ⟨3982869,4236686⟩,
  ⟨3982792,4236614⟩,
  ⟨3982716,4236541⟩,
  ⟨3982639,4236469⟩,
  ⟨3982562,4236396⟩,
  ⟨3982486,4236324⟩,
  ⟨3982409,4236251⟩,
  ⟨3982332,4236179⟩,
  ⟨3982256,4236107⟩,
  ⟨3982179,4236034⟩,
  ⟨3982102,4235962⟩
]

theorem screenB558500Block06176_06208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06176 screenB558500Boundary06208 screenB558500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6176 screenB558500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06208_06240 : List CellEndpoint := [
  ⟨3982026,4235889⟩,
  ⟨3981949,4235817⟩,
  ⟨3981873,4235745⟩,
  ⟨3981796,4235672⟩,
  ⟨3981719,4235600⟩,
  ⟨3981643,4235528⟩,
  ⟨3981566,4235455⟩,
  ⟨3981490,4235383⟩,
  ⟨3981413,4235311⟩,
  ⟨3981337,4235238⟩,
  ⟨3981260,4235166⟩,
  ⟨3981184,4235094⟩,
  ⟨3981107,4235022⟩,
  ⟨3981031,4234949⟩,
  ⟨3980954,4234877⟩,
  ⟨3980878,4234805⟩,
  ⟨3980802,4234733⟩,
  ⟨3980725,4234660⟩,
  ⟨3980649,4234588⟩,
  ⟨3980572,4234516⟩,
  ⟨3980496,4234444⟩,
  ⟨3980420,4234372⟩,
  ⟨3980343,4234300⟩,
  ⟨3980267,4234227⟩,
  ⟨3980190,4234155⟩,
  ⟨3980114,4234083⟩,
  ⟨3980038,4234011⟩,
  ⟨3979961,4233939⟩,
  ⟨3979885,4233867⟩,
  ⟨3979809,4233795⟩,
  ⟨3979733,4233723⟩,
  ⟨3979656,4233651⟩
]

theorem screenB558500Block06208_06240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06208 screenB558500Boundary06240 screenB558500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6208 screenB558500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06240_06272 : List CellEndpoint := [
  ⟨3979580,4233579⟩,
  ⟨3979504,4233507⟩,
  ⟨3979428,4233435⟩,
  ⟨3979351,4233363⟩,
  ⟨3979275,4233291⟩,
  ⟨3979199,4233219⟩,
  ⟨3979123,4233147⟩,
  ⟨3979047,4233075⟩,
  ⟨3978970,4233003⟩,
  ⟨3978894,4232931⟩,
  ⟨3978818,4232859⟩,
  ⟨3978742,4232787⟩,
  ⟨3978666,4232715⟩,
  ⟨3978590,4232643⟩,
  ⟨3978514,4232571⟩,
  ⟨3978437,4232499⟩,
  ⟨3978361,4232427⟩,
  ⟨3978285,4232355⟩,
  ⟨3978209,4232283⟩,
  ⟨3978133,4232212⟩,
  ⟨3978057,4232140⟩,
  ⟨3977981,4232068⟩,
  ⟨3977905,4231996⟩,
  ⟨3977829,4231924⟩,
  ⟨3977753,4231853⟩,
  ⟨3977677,4231781⟩,
  ⟨3977601,4231709⟩,
  ⟨3977525,4231637⟩,
  ⟨3977449,4231565⟩,
  ⟨3977373,4231494⟩,
  ⟨3977297,4231422⟩,
  ⟨3977221,4231350⟩
]

theorem screenB558500Block06240_06272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06240 screenB558500Boundary06272 screenB558500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6240 screenB558500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06272_06304 : List CellEndpoint := [
  ⟨3977145,4231278⟩,
  ⟨3977069,4231207⟩,
  ⟨3976994,4231135⟩,
  ⟨3976918,4231063⟩,
  ⟨3976842,4230992⟩,
  ⟨3976766,4230920⟩,
  ⟨3976690,4230848⟩,
  ⟨3976614,4230777⟩,
  ⟨3976538,4230705⟩,
  ⟨3976463,4230633⟩,
  ⟨3976387,4230562⟩,
  ⟨3976311,4230490⟩,
  ⟨3976235,4230419⟩,
  ⟨3976159,4230347⟩,
  ⟨3976084,4230275⟩,
  ⟨3976008,4230204⟩,
  ⟨3975932,4230132⟩,
  ⟨3975856,4230061⟩,
  ⟨3975781,4229989⟩,
  ⟨3975705,4229918⟩,
  ⟨3975629,4229846⟩,
  ⟨3975554,4229775⟩,
  ⟨3975478,4229703⟩,
  ⟨3975402,4229632⟩,
  ⟨3975327,4229560⟩,
  ⟨3975251,4229489⟩,
  ⟨3975175,4229417⟩,
  ⟨3975100,4229346⟩,
  ⟨3975024,4229275⟩,
  ⟨3974949,4229203⟩,
  ⟨3974873,4229132⟩,
  ⟨3974797,4229060⟩
]

theorem screenB558500Block06272_06304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06272 screenB558500Boundary06304 screenB558500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6272 screenB558500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06304_06336 : List CellEndpoint := [
  ⟨3974722,4228989⟩,
  ⟨3974646,4228918⟩,
  ⟨3974571,4228846⟩,
  ⟨3974495,4228775⟩,
  ⟨3974420,4228703⟩,
  ⟨3974344,4228632⟩,
  ⟨3974269,4228561⟩,
  ⟨3974193,4228489⟩,
  ⟨3974118,4228418⟩,
  ⟨3974042,4228347⟩,
  ⟨3973967,4228276⟩,
  ⟨3973891,4228204⟩,
  ⟨3973816,4228133⟩,
  ⟨3973740,4228062⟩,
  ⟨3973665,4227991⟩,
  ⟨3973589,4227919⟩,
  ⟨3973514,4227848⟩,
  ⟨3973439,4227777⟩,
  ⟨3973363,4227706⟩,
  ⟨3973288,4227634⟩,
  ⟨3973212,4227563⟩,
  ⟨3973137,4227492⟩,
  ⟨3973062,4227421⟩,
  ⟨3972986,4227350⟩,
  ⟨3972911,4227279⟩,
  ⟨3972836,4227207⟩,
  ⟨3972760,4227136⟩,
  ⟨3972685,4227065⟩,
  ⟨3972610,4226994⟩,
  ⟨3972535,4226923⟩,
  ⟨3972459,4226852⟩,
  ⟨3972384,4226781⟩
]

theorem screenB558500Block06304_06336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06304 screenB558500Boundary06336 screenB558500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6304 screenB558500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06336_06368 : List CellEndpoint := [
  ⟨3972309,4226710⟩,
  ⟨3972234,4226639⟩,
  ⟨3972158,4226568⟩,
  ⟨3972083,4226497⟩,
  ⟨3972008,4226426⟩,
  ⟨3971933,4226355⟩,
  ⟨3971858,4226284⟩,
  ⟨3971783,4226213⟩,
  ⟨3971707,4226142⟩,
  ⟨3971632,4226071⟩,
  ⟨3971557,4226000⟩,
  ⟨3971482,4225929⟩,
  ⟨3971407,4225858⟩,
  ⟨3971332,4225787⟩,
  ⟨3971257,4225716⟩,
  ⟨3971182,4225645⟩,
  ⟨3971106,4225574⟩,
  ⟨3971031,4225503⟩,
  ⟨3970956,4225432⟩,
  ⟨3970881,4225362⟩,
  ⟨3970806,4225291⟩,
  ⟨3970731,4225220⟩,
  ⟨3970656,4225149⟩,
  ⟨3970581,4225078⟩,
  ⟨3970506,4225007⟩,
  ⟨3970431,4224936⟩,
  ⟨3970356,4224866⟩,
  ⟨3970281,4224795⟩,
  ⟨3970206,4224724⟩,
  ⟨3970132,4224653⟩,
  ⟨3970057,4224583⟩,
  ⟨3969982,4224512⟩
]

theorem screenB558500Block06336_06368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06336 screenB558500Boundary06368 screenB558500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6336 screenB558500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06368_06400 : List CellEndpoint := [
  ⟨3969907,4224441⟩,
  ⟨3969832,4224370⟩,
  ⟨3969757,4224300⟩,
  ⟨3969682,4224229⟩,
  ⟨3969607,4224158⟩,
  ⟨3969532,4224088⟩,
  ⟨3969458,4224017⟩,
  ⟨3969383,4223946⟩,
  ⟨3969308,4223876⟩,
  ⟨3969233,4223805⟩,
  ⟨3969158,4223734⟩,
  ⟨3969084,4223664⟩,
  ⟨3969009,4223593⟩,
  ⟨3968934,4223522⟩,
  ⟨3968859,4223452⟩,
  ⟨3968784,4223381⟩,
  ⟨3968710,4223311⟩,
  ⟨3968635,4223240⟩,
  ⟨3968560,4223169⟩,
  ⟨3968486,4223099⟩,
  ⟨3968411,4223028⟩,
  ⟨3968336,4222958⟩,
  ⟨3968262,4222887⟩,
  ⟨3968187,4222817⟩,
  ⟨3968112,4222746⟩,
  ⟨3968038,4222676⟩,
  ⟨3967963,4222605⟩,
  ⟨3967888,4222535⟩,
  ⟨3967814,4222464⟩,
  ⟨3967739,4222394⟩,
  ⟨3967665,4222324⟩,
  ⟨3967590,4222253⟩
]

theorem screenB558500Block06368_06400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06368 screenB558500Boundary06400 screenB558500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6368 screenB558500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06400_06432 : List CellEndpoint := [
  ⟨3967515,4222183⟩,
  ⟨3967441,4222112⟩,
  ⟨3967366,4222042⟩,
  ⟨3967292,4221971⟩,
  ⟨3967217,4221901⟩,
  ⟨3967143,4221831⟩,
  ⟨3967068,4221760⟩,
  ⟨3966994,4221690⟩,
  ⟨3966919,4221620⟩,
  ⟨3966845,4221549⟩,
  ⟨3966770,4221479⟩,
  ⟨3966696,4221409⟩,
  ⟨3966621,4221338⟩,
  ⟨3966547,4221268⟩,
  ⟨3966472,4221198⟩,
  ⟨3966398,4221128⟩,
  ⟨3966324,4221057⟩,
  ⟨3966249,4220987⟩,
  ⟨3966175,4220917⟩,
  ⟨3966100,4220847⟩,
  ⟨3966026,4220776⟩,
  ⟨3965952,4220706⟩,
  ⟨3965877,4220636⟩,
  ⟨3965803,4220566⟩,
  ⟨3965729,4220495⟩,
  ⟨3965654,4220425⟩,
  ⟨3965580,4220355⟩,
  ⟨3965506,4220285⟩,
  ⟨3965431,4220215⟩,
  ⟨3965357,4220145⟩,
  ⟨3965283,4220075⟩,
  ⟨3965209,4220004⟩
]

theorem screenB558500Block06400_06432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06400 screenB558500Boundary06432 screenB558500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6400 screenB558500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06432_06464 : List CellEndpoint := [
  ⟨3965134,4219934⟩,
  ⟨3965060,4219864⟩,
  ⟨3964986,4219794⟩,
  ⟨3964912,4219724⟩,
  ⟨3964838,4219654⟩,
  ⟨3964763,4219584⟩,
  ⟨3964689,4219514⟩,
  ⟨3964615,4219444⟩,
  ⟨3964541,4219374⟩,
  ⟨3964467,4219304⟩,
  ⟨3964393,4219234⟩,
  ⟨3964318,4219164⟩,
  ⟨3964244,4219094⟩,
  ⟨3964170,4219024⟩,
  ⟨3964096,4218954⟩,
  ⟨3964022,4218884⟩,
  ⟨3963948,4218814⟩,
  ⟨3963874,4218744⟩,
  ⟨3963800,4218674⟩,
  ⟨3963726,4218604⟩,
  ⟨3963652,4218534⟩,
  ⟨3963578,4218464⟩,
  ⟨3963504,4218395⟩,
  ⟨3963430,4218325⟩,
  ⟨3963356,4218255⟩,
  ⟨3963282,4218185⟩,
  ⟨3963208,4218115⟩,
  ⟨3963134,4218045⟩,
  ⟨3963060,4217975⟩,
  ⟨3962986,4217906⟩,
  ⟨3962912,4217836⟩,
  ⟨3962838,4217766⟩
]

theorem screenB558500Block06432_06464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06432 screenB558500Boundary06464 screenB558500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6432 screenB558500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06464_06496 : List CellEndpoint := [
  ⟨3962764,4217696⟩,
  ⟨3962690,4217626⟩,
  ⟨3962616,4217557⟩,
  ⟨3962542,4217487⟩,
  ⟨3962468,4217417⟩,
  ⟨3962394,4217347⟩,
  ⟨3962321,4217278⟩,
  ⟨3962247,4217208⟩,
  ⟨3962173,4217138⟩,
  ⟨3962099,4217068⟩,
  ⟨3962025,4216999⟩,
  ⟨3961951,4216929⟩,
  ⟨3961878,4216859⟩,
  ⟨3961804,4216790⟩,
  ⟨3961730,4216720⟩,
  ⟨3961656,4216650⟩,
  ⟨3961583,4216581⟩,
  ⟨3961509,4216511⟩,
  ⟨3961435,4216442⟩,
  ⟨3961361,4216372⟩,
  ⟨3961288,4216302⟩,
  ⟨3961214,4216233⟩,
  ⟨3961140,4216163⟩,
  ⟨3961067,4216094⟩,
  ⟨3960993,4216024⟩,
  ⟨3960919,4215955⟩,
  ⟨3960846,4215885⟩,
  ⟨3960772,4215815⟩,
  ⟨3960698,4215746⟩,
  ⟨3960625,4215676⟩,
  ⟨3960551,4215607⟩,
  ⟨3960477,4215537⟩
]

theorem screenB558500Block06464_06496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06464 screenB558500Boundary06496 screenB558500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6464 screenB558500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06496_06528 : List CellEndpoint := [
  ⟨3960404,4215468⟩,
  ⟨3960330,4215398⟩,
  ⟨3960257,4215329⟩,
  ⟨3960183,4215260⟩,
  ⟨3960109,4215190⟩,
  ⟨3960036,4215121⟩,
  ⟨3959962,4215051⟩,
  ⟨3959889,4214982⟩,
  ⟨3959815,4214912⟩,
  ⟨3959742,4214843⟩,
  ⟨3959668,4214774⟩,
  ⟨3959595,4214704⟩,
  ⟨3959521,4214635⟩,
  ⟨3959448,4214566⟩,
  ⟨3959374,4214496⟩,
  ⟨3959301,4214427⟩,
  ⟨3959228,4214358⟩,
  ⟨3959154,4214288⟩,
  ⟨3959081,4214219⟩,
  ⟨3959007,4214150⟩,
  ⟨3958934,4214080⟩,
  ⟨3958861,4214011⟩,
  ⟨3958787,4213942⟩,
  ⟨3958714,4213873⟩,
  ⟨3958640,4213803⟩,
  ⟨3958567,4213734⟩,
  ⟨3958494,4213665⟩,
  ⟨3958420,4213596⟩,
  ⟨3958347,4213526⟩,
  ⟨3958274,4213457⟩,
  ⟨3958200,4213388⟩,
  ⟨3958127,4213319⟩
]

theorem screenB558500Block06496_06528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06496 screenB558500Boundary06528 screenB558500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6496 screenB558500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06528_06560 : List CellEndpoint := [
  ⟨3958054,4213250⟩,
  ⟨3957981,4213180⟩,
  ⟨3957907,4213111⟩,
  ⟨3957834,4213042⟩,
  ⟨3957761,4212973⟩,
  ⟨3957688,4212904⟩,
  ⟨3957614,4212835⟩,
  ⟨3957541,4212766⟩,
  ⟨3957468,4212697⟩,
  ⟨3957395,4212627⟩,
  ⟨3957322,4212558⟩,
  ⟨3957248,4212489⟩,
  ⟨3957175,4212420⟩,
  ⟨3957102,4212351⟩,
  ⟨3957029,4212282⟩,
  ⟨3956956,4212213⟩,
  ⟨3956883,4212144⟩,
  ⟨3956810,4212075⟩,
  ⟨3956736,4212006⟩,
  ⟨3956663,4211937⟩,
  ⟨3956590,4211868⟩,
  ⟨3956517,4211799⟩,
  ⟨3956444,4211730⟩,
  ⟨3956371,4211661⟩,
  ⟨3956298,4211592⟩,
  ⟨3956225,4211523⟩,
  ⟨3956152,4211454⟩,
  ⟨3956079,4211386⟩,
  ⟨3956006,4211317⟩,
  ⟨3955933,4211248⟩,
  ⟨3955860,4211179⟩,
  ⟨3955787,4211110⟩
]

theorem screenB558500Block06528_06560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06528 screenB558500Boundary06560 screenB558500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6528 screenB558500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06560_06592 : List CellEndpoint := [
  ⟨3955714,4211041⟩,
  ⟨3955641,4210972⟩,
  ⟨3955568,4210903⟩,
  ⟨3955495,4210835⟩,
  ⟨3955422,4210766⟩,
  ⟨3955349,4210697⟩,
  ⟨3955276,4210628⟩,
  ⟨3955204,4210559⟩,
  ⟨3955131,4210490⟩,
  ⟨3955058,4210422⟩,
  ⟨3954985,4210353⟩,
  ⟨3954912,4210284⟩,
  ⟨3954839,4210215⟩,
  ⟨3954766,4210147⟩,
  ⟨3954693,4210078⟩,
  ⟨3954621,4210009⟩,
  ⟨3954548,4209940⟩,
  ⟨3954475,4209872⟩,
  ⟨3954402,4209803⟩,
  ⟨3954329,4209734⟩,
  ⟨3954257,4209666⟩,
  ⟨3954184,4209597⟩,
  ⟨3954111,4209528⟩,
  ⟨3954038,4209460⟩,
  ⟨3953966,4209391⟩,
  ⟨3953893,4209322⟩,
  ⟨3953820,4209254⟩,
  ⟨3953748,4209185⟩,
  ⟨3953675,4209117⟩,
  ⟨3953602,4209048⟩,
  ⟨3953530,4208979⟩,
  ⟨3953457,4208911⟩
]

theorem screenB558500Block06560_06592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06560 screenB558500Boundary06592 screenB558500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6560 screenB558500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06592_06624 : List CellEndpoint := [
  ⟨3953384,4208842⟩,
  ⟨3953312,4208774⟩,
  ⟨3953239,4208705⟩,
  ⟨3953166,4208637⟩,
  ⟨3953094,4208568⟩,
  ⟨3953021,4208500⟩,
  ⟨3952949,4208431⟩,
  ⟨3952876,4208362⟩,
  ⟨3952803,4208294⟩,
  ⟨3952731,4208226⟩,
  ⟨3952658,4208157⟩,
  ⟨3952586,4208089⟩,
  ⟨3952513,4208020⟩,
  ⟨3952441,4207952⟩,
  ⟨3952368,4207883⟩,
  ⟨3952296,4207815⟩,
  ⟨3952223,4207746⟩,
  ⟨3952151,4207678⟩,
  ⟨3952078,4207610⟩,
  ⟨3952006,4207541⟩,
  ⟨3951933,4207473⟩,
  ⟨3951861,4207404⟩,
  ⟨3951788,4207336⟩,
  ⟨3951716,4207268⟩,
  ⟨3951644,4207199⟩,
  ⟨3951571,4207131⟩,
  ⟨3951499,4207063⟩,
  ⟨3951426,4206994⟩,
  ⟨3951354,4206926⟩,
  ⟨3951282,4206858⟩,
  ⟨3951209,4206790⟩,
  ⟨3951137,4206721⟩
]

theorem screenB558500Block06592_06624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06592 screenB558500Boundary06624 screenB558500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6592 screenB558500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06624_06656 : List CellEndpoint := [
  ⟨3951065,4206653⟩,
  ⟨3950992,4206585⟩,
  ⟨3950920,4206516⟩,
  ⟨3950848,4206448⟩,
  ⟨3950775,4206380⟩,
  ⟨3950703,4206312⟩,
  ⟨3950631,4206244⟩,
  ⟨3950558,4206175⟩,
  ⟨3950486,4206107⟩,
  ⟨3950414,4206039⟩,
  ⟨3950342,4205971⟩,
  ⟨3950269,4205903⟩,
  ⟨3950197,4205834⟩,
  ⟨3950125,4205766⟩,
  ⟨3950053,4205698⟩,
  ⟨3949980,4205630⟩,
  ⟨3949908,4205562⟩,
  ⟨3949836,4205494⟩,
  ⟨3949764,4205426⟩,
  ⟨3949692,4205358⟩,
  ⟨3949620,4205290⟩,
  ⟨3949547,4205221⟩,
  ⟨3949475,4205153⟩,
  ⟨3949403,4205085⟩,
  ⟨3949331,4205017⟩,
  ⟨3949259,4204949⟩,
  ⟨3949187,4204881⟩,
  ⟨3949115,4204813⟩,
  ⟨3949043,4204745⟩,
  ⟨3948971,4204677⟩,
  ⟨3948899,4204609⟩,
  ⟨3948826,4204541⟩
]

theorem screenB558500Block06624_06656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06624 screenB558500Boundary06656 screenB558500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6624 screenB558500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06656_06688 : List CellEndpoint := [
  ⟨3948754,4204473⟩,
  ⟨3948682,4204405⟩,
  ⟨3948610,4204337⟩,
  ⟨3948538,4204269⟩,
  ⟨3948466,4204201⟩,
  ⟨3948394,4204134⟩,
  ⟨3948322,4204066⟩,
  ⟨3948250,4203998⟩,
  ⟨3948178,4203930⟩,
  ⟨3948106,4203862⟩,
  ⟨3948035,4203794⟩,
  ⟨3947963,4203726⟩,
  ⟨3947891,4203658⟩,
  ⟨3947819,4203590⟩,
  ⟨3947747,4203523⟩,
  ⟨3947675,4203455⟩,
  ⟨3947603,4203387⟩,
  ⟨3947531,4203319⟩,
  ⟨3947459,4203251⟩,
  ⟨3947387,4203184⟩,
  ⟨3947316,4203116⟩,
  ⟨3947244,4203048⟩,
  ⟨3947172,4202980⟩,
  ⟨3947100,4202912⟩,
  ⟨3947028,4202845⟩,
  ⟨3946956,4202777⟩,
  ⟨3946885,4202709⟩,
  ⟨3946813,4202641⟩,
  ⟨3946741,4202574⟩,
  ⟨3946669,4202506⟩,
  ⟨3946598,4202438⟩,
  ⟨3946526,4202371⟩
]

theorem screenB558500Block06656_06688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06656 screenB558500Boundary06688 screenB558500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6656 screenB558500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06688_06720 : List CellEndpoint := [
  ⟨3946454,4202303⟩,
  ⟨3946382,4202235⟩,
  ⟨3946311,4202168⟩,
  ⟨3946239,4202100⟩,
  ⟨3946167,4202032⟩,
  ⟨3946096,4201965⟩,
  ⟨3946024,4201897⟩,
  ⟨3945952,4201829⟩,
  ⟨3945881,4201762⟩,
  ⟨3945809,4201694⟩,
  ⟨3945737,4201627⟩,
  ⟨3945666,4201559⟩,
  ⟨3945594,4201492⟩,
  ⟨3945522,4201424⟩,
  ⟨3945451,4201356⟩,
  ⟨3945379,4201289⟩,
  ⟨3945308,4201221⟩,
  ⟨3945236,4201154⟩,
  ⟨3945165,4201086⟩,
  ⟨3945093,4201019⟩,
  ⟨3945021,4200951⟩,
  ⟨3944950,4200884⟩,
  ⟨3944878,4200816⟩,
  ⟨3944807,4200749⟩,
  ⟨3944735,4200681⟩,
  ⟨3944664,4200614⟩,
  ⟨3944592,4200547⟩,
  ⟨3944521,4200479⟩,
  ⟨3944449,4200412⟩,
  ⟨3944378,4200344⟩,
  ⟨3944307,4200277⟩,
  ⟨3944235,4200209⟩
]

theorem screenB558500Block06688_06720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06688 screenB558500Boundary06720 screenB558500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6688 screenB558500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06720_06752 : List CellEndpoint := [
  ⟨3944164,4200142⟩,
  ⟨3944092,4200075⟩,
  ⟨3944021,4200007⟩,
  ⟨3943949,4199940⟩,
  ⟨3943878,4199873⟩,
  ⟨3943807,4199805⟩,
  ⟨3943735,4199738⟩,
  ⟨3943664,4199671⟩,
  ⟨3943593,4199603⟩,
  ⟨3943521,4199536⟩,
  ⟨3943450,4199469⟩,
  ⟨3943378,4199401⟩,
  ⟨3943307,4199334⟩,
  ⟨3943236,4199267⟩,
  ⟨3943165,4199200⟩,
  ⟨3943093,4199132⟩,
  ⟨3943022,4199065⟩,
  ⟨3942951,4198998⟩,
  ⟨3942879,4198931⟩,
  ⟨3942808,4198863⟩,
  ⟨3942737,4198796⟩,
  ⟨3942666,4198729⟩,
  ⟨3942594,4198662⟩,
  ⟨3942523,4198595⟩,
  ⟨3942452,4198527⟩,
  ⟨3942381,4198460⟩,
  ⟨3942310,4198393⟩,
  ⟨3942238,4198326⟩,
  ⟨3942167,4198259⟩,
  ⟨3942096,4198192⟩,
  ⟨3942025,4198125⟩,
  ⟨3941954,4198057⟩
]

theorem screenB558500Block06720_06752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06720 screenB558500Boundary06752 screenB558500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6720 screenB558500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06752_06784 : List CellEndpoint := [
  ⟨3941883,4197990⟩,
  ⟨3941811,4197923⟩,
  ⟨3941740,4197856⟩,
  ⟨3941669,4197789⟩,
  ⟨3941598,4197722⟩,
  ⟨3941527,4197655⟩,
  ⟨3941456,4197588⟩,
  ⟨3941385,4197521⟩,
  ⟨3941314,4197454⟩,
  ⟨3941243,4197387⟩,
  ⟨3941172,4197320⟩,
  ⟨3941101,4197253⟩,
  ⟨3941030,4197186⟩,
  ⟨3940959,4197119⟩,
  ⟨3940888,4197052⟩,
  ⟨3940817,4196985⟩,
  ⟨3940746,4196918⟩,
  ⟨3940675,4196851⟩,
  ⟨3940604,4196784⟩,
  ⟨3940533,4196717⟩,
  ⟨3940462,4196650⟩,
  ⟨3940391,4196583⟩,
  ⟨3940320,4196516⟩,
  ⟨3940249,4196450⟩,
  ⟨3940178,4196383⟩,
  ⟨3940107,4196316⟩,
  ⟨3940036,4196249⟩,
  ⟨3939965,4196182⟩,
  ⟨3939894,4196115⟩,
  ⟨3939824,4196048⟩,
  ⟨3939753,4195981⟩,
  ⟨3939682,4195915⟩
]

theorem screenB558500Block06752_06784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06752 screenB558500Boundary06784 screenB558500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6752 screenB558500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06784_06816 : List CellEndpoint := [
  ⟨3939611,4195848⟩,
  ⟨3939540,4195781⟩,
  ⟨3939469,4195714⟩,
  ⟨3939398,4195647⟩,
  ⟨3939328,4195581⟩,
  ⟨3939257,4195514⟩,
  ⟨3939186,4195447⟩,
  ⟨3939115,4195380⟩,
  ⟨3939045,4195314⟩,
  ⟨3938974,4195247⟩,
  ⟨3938903,4195180⟩,
  ⟨3938832,4195113⟩,
  ⟨3938762,4195047⟩,
  ⟨3938691,4194980⟩,
  ⟨3938620,4194913⟩,
  ⟨3938549,4194847⟩,
  ⟨3938479,4194780⟩,
  ⟨3938408,4194713⟩,
  ⟨3938337,4194647⟩,
  ⟨3938267,4194580⟩,
  ⟨3938196,4194513⟩,
  ⟨3938125,4194447⟩,
  ⟨3938055,4194380⟩,
  ⟨3937984,4194314⟩,
  ⟨3937913,4194247⟩,
  ⟨3937843,4194180⟩,
  ⟨3937772,4194114⟩,
  ⟨3937702,4194047⟩,
  ⟨3937631,4193981⟩,
  ⟨3937560,4193914⟩,
  ⟨3937490,4193848⟩,
  ⟨3937419,4193781⟩
]

theorem screenB558500Block06784_06816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06784 screenB558500Boundary06816 screenB558500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6784 screenB558500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06816_06848 : List CellEndpoint := [
  ⟨3937349,4193714⟩,
  ⟨3937278,4193648⟩,
  ⟨3937208,4193581⟩,
  ⟨3937137,4193515⟩,
  ⟨3937067,4193448⟩,
  ⟨3936996,4193382⟩,
  ⟨3936926,4193315⟩,
  ⟨3936855,4193249⟩,
  ⟨3936785,4193183⟩,
  ⟨3936714,4193116⟩,
  ⟨3936644,4193050⟩,
  ⟨3936573,4192983⟩,
  ⟨3936503,4192917⟩,
  ⟨3936433,4192850⟩,
  ⟨3936362,4192784⟩,
  ⟨3936292,4192718⟩,
  ⟨3936221,4192651⟩,
  ⟨3936151,4192585⟩,
  ⟨3936080,4192518⟩,
  ⟨3936010,4192452⟩,
  ⟨3935940,4192386⟩,
  ⟨3935869,4192319⟩,
  ⟨3935799,4192253⟩,
  ⟨3935729,4192187⟩,
  ⟨3935658,4192120⟩,
  ⟨3935588,4192054⟩,
  ⟨3935518,4191988⟩,
  ⟨3935447,4191921⟩,
  ⟨3935377,4191855⟩,
  ⟨3935307,4191789⟩,
  ⟨3935237,4191723⟩,
  ⟨3935166,4191656⟩
]

theorem screenB558500Block06816_06848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06816 screenB558500Boundary06848 screenB558500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6816 screenB558500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06848_06880 : List CellEndpoint := [
  ⟨3935096,4191590⟩,
  ⟨3935026,4191524⟩,
  ⟨3934956,4191458⟩,
  ⟨3934885,4191391⟩,
  ⟨3934815,4191325⟩,
  ⟨3934745,4191259⟩,
  ⟨3934675,4191193⟩,
  ⟨3934604,4191127⟩,
  ⟨3934534,4191060⟩,
  ⟨3934464,4190994⟩,
  ⟨3934394,4190928⟩,
  ⟨3934324,4190862⟩,
  ⟨3934254,4190796⟩,
  ⟨3934183,4190730⟩,
  ⟨3934113,4190663⟩,
  ⟨3934043,4190597⟩,
  ⟨3933973,4190531⟩,
  ⟨3933903,4190465⟩,
  ⟨3933833,4190399⟩,
  ⟨3933763,4190333⟩,
  ⟨3933693,4190267⟩,
  ⟨3933623,4190201⟩,
  ⟨3933552,4190135⟩,
  ⟨3933482,4190069⟩,
  ⟨3933412,4190003⟩,
  ⟨3933342,4189937⟩,
  ⟨3933272,4189871⟩,
  ⟨3933202,4189805⟩,
  ⟨3933132,4189739⟩,
  ⟨3933062,4189673⟩,
  ⟨3932992,4189607⟩,
  ⟨3932922,4189541⟩
]

theorem screenB558500Block06848_06880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06848 screenB558500Boundary06880 screenB558500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6848 screenB558500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06880_06912 : List CellEndpoint := [
  ⟨3932852,4189475⟩,
  ⟨3932782,4189409⟩,
  ⟨3932712,4189343⟩,
  ⟨3932642,4189277⟩,
  ⟨3932572,4189211⟩,
  ⟨3932503,4189145⟩,
  ⟨3932433,4189079⟩,
  ⟨3932363,4189013⟩,
  ⟨3932293,4188947⟩,
  ⟨3932223,4188881⟩,
  ⟨3932153,4188815⟩,
  ⟨3932083,4188749⟩,
  ⟨3932013,4188684⟩,
  ⟨3931943,4188618⟩,
  ⟨3931874,4188552⟩,
  ⟨3931804,4188486⟩,
  ⟨3931734,4188420⟩,
  ⟨3931664,4188354⟩,
  ⟨3931594,4188289⟩,
  ⟨3931524,4188223⟩,
  ⟨3931455,4188157⟩,
  ⟨3931385,4188091⟩,
  ⟨3931315,4188025⟩,
  ⟨3931245,4187960⟩,
  ⟨3931176,4187894⟩,
  ⟨3931106,4187828⟩,
  ⟨3931036,4187762⟩,
  ⟨3930966,4187697⟩,
  ⟨3930897,4187631⟩,
  ⟨3930827,4187565⟩,
  ⟨3930757,4187499⟩,
  ⟨3930687,4187434⟩
]

theorem screenB558500Block06880_06912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06880 screenB558500Boundary06912 screenB558500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6880 screenB558500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06912_06944 : List CellEndpoint := [
  ⟨3930618,4187368⟩,
  ⟨3930548,4187302⟩,
  ⟨3930478,4187237⟩,
  ⟨3930409,4187171⟩,
  ⟨3930339,4187105⟩,
  ⟨3930269,4187040⟩,
  ⟨3930200,4186974⟩,
  ⟨3930130,4186908⟩,
  ⟨3930061,4186843⟩,
  ⟨3929991,4186777⟩,
  ⟨3929921,4186711⟩,
  ⟨3929852,4186646⟩,
  ⟨3929782,4186580⟩,
  ⟨3929713,4186515⟩,
  ⟨3929643,4186449⟩,
  ⟨3929573,4186384⟩,
  ⟨3929504,4186318⟩,
  ⟨3929434,4186252⟩,
  ⟨3929365,4186187⟩,
  ⟨3929295,4186121⟩,
  ⟨3929226,4186056⟩,
  ⟨3929156,4185990⟩,
  ⟨3929087,4185925⟩,
  ⟨3929017,4185859⟩,
  ⟨3928948,4185794⟩,
  ⟨3928878,4185728⟩,
  ⟨3928809,4185663⟩,
  ⟨3928739,4185597⟩,
  ⟨3928670,4185532⟩,
  ⟨3928601,4185466⟩,
  ⟨3928531,4185401⟩,
  ⟨3928462,4185336⟩
]

theorem screenB558500Block06912_06944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06912 screenB558500Boundary06944 screenB558500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6912 screenB558500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06944_06976 : List CellEndpoint := [
  ⟨3928392,4185270⟩,
  ⟨3928323,4185205⟩,
  ⟨3928254,4185139⟩,
  ⟨3928184,4185074⟩,
  ⟨3928115,4185009⟩,
  ⟨3928045,4184943⟩,
  ⟨3927976,4184878⟩,
  ⟨3927907,4184812⟩,
  ⟨3927837,4184747⟩,
  ⟨3927768,4184682⟩,
  ⟨3927699,4184616⟩,
  ⟨3927629,4184551⟩,
  ⟨3927560,4184486⟩,
  ⟨3927491,4184420⟩,
  ⟨3927421,4184355⟩,
  ⟨3927352,4184290⟩,
  ⟨3927283,4184224⟩,
  ⟨3927214,4184159⟩,
  ⟨3927144,4184094⟩,
  ⟨3927075,4184029⟩,
  ⟨3927006,4183963⟩,
  ⟨3926937,4183898⟩,
  ⟨3926868,4183833⟩,
  ⟨3926798,4183768⟩,
  ⟨3926729,4183702⟩,
  ⟨3926660,4183637⟩,
  ⟨3926591,4183572⟩,
  ⟨3926522,4183507⟩,
  ⟨3926452,4183442⟩,
  ⟨3926383,4183376⟩,
  ⟨3926314,4183311⟩,
  ⟨3926245,4183246⟩
]

theorem screenB558500Block06944_06976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06944 screenB558500Boundary06976 screenB558500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6944 screenB558500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06976_07008 : List CellEndpoint := [
  ⟨3926176,4183181⟩,
  ⟨3926107,4183116⟩,
  ⟨3926038,4183051⟩,
  ⟨3925968,4182986⟩,
  ⟨3925899,4182920⟩,
  ⟨3925830,4182855⟩,
  ⟨3925761,4182790⟩,
  ⟨3925692,4182725⟩,
  ⟨3925623,4182660⟩,
  ⟨3925554,4182595⟩,
  ⟨3925485,4182530⟩,
  ⟨3925416,4182465⟩,
  ⟨3925347,4182400⟩,
  ⟨3925278,4182335⟩,
  ⟨3925209,4182270⟩,
  ⟨3925140,4182205⟩,
  ⟨3925071,4182140⟩,
  ⟨3925002,4182075⟩,
  ⟨3924933,4182010⟩,
  ⟨3924864,4181945⟩,
  ⟨3924795,4181880⟩,
  ⟨3924726,4181815⟩,
  ⟨3924657,4181750⟩,
  ⟨3924588,4181685⟩,
  ⟨3924519,4181620⟩,
  ⟨3924450,4181555⟩,
  ⟨3924381,4181490⟩,
  ⟨3924312,4181425⟩,
  ⟨3924243,4181360⟩,
  ⟨3924175,4181295⟩,
  ⟨3924106,4181230⟩,
  ⟨3924037,4181165⟩
]

theorem screenB558500Block06976_07008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06976 screenB558500Boundary07008 screenB558500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 6976 screenB558500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07008_07040 : List CellEndpoint := [
  ⟨3923968,4181100⟩,
  ⟨3923899,4181036⟩,
  ⟨3923830,4180971⟩,
  ⟨3923761,4180906⟩,
  ⟨3923693,4180841⟩,
  ⟨3923624,4180776⟩,
  ⟨3923555,4180711⟩,
  ⟨3923486,4180647⟩,
  ⟨3923417,4180582⟩,
  ⟨3923349,4180517⟩,
  ⟨3923280,4180452⟩,
  ⟨3923211,4180387⟩,
  ⟨3923142,4180322⟩,
  ⟨3923074,4180258⟩,
  ⟨3923005,4180193⟩,
  ⟨3922936,4180128⟩,
  ⟨3922867,4180063⟩,
  ⟨3922799,4179999⟩,
  ⟨3922730,4179934⟩,
  ⟨3922661,4179869⟩,
  ⟨3922593,4179804⟩,
  ⟨3922524,4179740⟩,
  ⟨3922455,4179675⟩,
  ⟨3922387,4179610⟩,
  ⟨3922318,4179546⟩,
  ⟨3922249,4179481⟩,
  ⟨3922181,4179416⟩,
  ⟨3922112,4179352⟩,
  ⟨3922044,4179287⟩,
  ⟨3921975,4179222⟩,
  ⟨3921906,4179158⟩,
  ⟨3921838,4179093⟩
]

theorem screenB558500Block07008_07040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07008 screenB558500Boundary07040 screenB558500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7008 screenB558500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07040_07072 : List CellEndpoint := [
  ⟨3921769,4179028⟩,
  ⟨3921701,4178964⟩,
  ⟨3921632,4178899⟩,
  ⟨3921563,4178835⟩,
  ⟨3921495,4178770⟩,
  ⟨3921426,4178706⟩,
  ⟨3921358,4178641⟩,
  ⟨3921289,4178576⟩,
  ⟨3921221,4178512⟩,
  ⟨3921152,4178447⟩,
  ⟨3921084,4178383⟩,
  ⟨3921015,4178318⟩,
  ⟨3920947,4178254⟩,
  ⟨3920878,4178189⟩,
  ⟨3920810,4178125⟩,
  ⟨3920742,4178060⟩,
  ⟨3920673,4177996⟩,
  ⟨3920605,4177931⟩,
  ⟨3920536,4177867⟩,
  ⟨3920468,4177802⟩,
  ⟨3920399,4177738⟩,
  ⟨3920331,4177673⟩,
  ⟨3920263,4177609⟩,
  ⟨3920194,4177544⟩,
  ⟨3920126,4177480⟩,
  ⟨3920057,4177416⟩,
  ⟨3919989,4177351⟩,
  ⟨3919921,4177287⟩,
  ⟨3919852,4177222⟩,
  ⟨3919784,4177158⟩,
  ⟨3919716,4177094⟩,
  ⟨3919647,4177029⟩
]

theorem screenB558500Block07040_07072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07040 screenB558500Boundary07072 screenB558500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7040 screenB558500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07072_07104 : List CellEndpoint := [
  ⟨3919579,4176965⟩,
  ⟨3919511,4176901⟩,
  ⟨3919442,4176836⟩,
  ⟨3919374,4176772⟩,
  ⟨3919306,4176708⟩,
  ⟨3919238,4176643⟩,
  ⟨3919169,4176579⟩,
  ⟨3919101,4176515⟩,
  ⟨3919033,4176450⟩,
  ⟨3918965,4176386⟩,
  ⟨3918896,4176322⟩,
  ⟨3918828,4176258⟩,
  ⟨3918760,4176193⟩,
  ⟨3918692,4176129⟩,
  ⟨3918624,4176065⟩,
  ⟨3918555,4176001⟩,
  ⟨3918487,4175936⟩,
  ⟨3918419,4175872⟩,
  ⟨3918351,4175808⟩,
  ⟨3918283,4175744⟩,
  ⟨3918215,4175680⟩,
  ⟨3918146,4175615⟩,
  ⟨3918078,4175551⟩,
  ⟨3918010,4175487⟩,
  ⟨3917942,4175423⟩,
  ⟨3917874,4175359⟩,
  ⟨3917806,4175295⟩,
  ⟨3917738,4175230⟩,
  ⟨3917670,4175166⟩,
  ⟨3917602,4175102⟩,
  ⟨3917534,4175038⟩,
  ⟨3917466,4174974⟩
]

theorem screenB558500Block07072_07104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07072 screenB558500Boundary07104 screenB558500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7072 screenB558500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07104_07136 : List CellEndpoint := [
  ⟨3917398,4174910⟩,
  ⟨3917329,4174846⟩,
  ⟨3917261,4174782⟩,
  ⟨3917193,4174718⟩,
  ⟨3917125,4174654⟩,
  ⟨3917057,4174590⟩,
  ⟨3916989,4174525⟩,
  ⟨3916921,4174461⟩,
  ⟨3916853,4174397⟩,
  ⟨3916785,4174333⟩,
  ⟨3916718,4174269⟩,
  ⟨3916650,4174205⟩,
  ⟨3916582,4174141⟩,
  ⟨3916514,4174077⟩,
  ⟨3916446,4174013⟩,
  ⟨3916378,4173949⟩,
  ⟨3916310,4173885⟩,
  ⟨3916242,4173821⟩,
  ⟨3916174,4173758⟩,
  ⟨3916106,4173694⟩,
  ⟨3916038,4173630⟩,
  ⟨3915971,4173566⟩,
  ⟨3915903,4173502⟩,
  ⟨3915835,4173438⟩,
  ⟨3915767,4173374⟩,
  ⟨3915699,4173310⟩,
  ⟨3915631,4173246⟩,
  ⟨3915563,4173182⟩,
  ⟨3915496,4173118⟩,
  ⟨3915428,4173055⟩,
  ⟨3915360,4172991⟩,
  ⟨3915292,4172927⟩
]

theorem screenB558500Block07104_07136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07104 screenB558500Boundary07136 screenB558500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7104 screenB558500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07136_07168 : List CellEndpoint := [
  ⟨3915225,4172863⟩,
  ⟨3915157,4172799⟩,
  ⟨3915089,4172735⟩,
  ⟨3915021,4172672⟩,
  ⟨3914953,4172608⟩,
  ⟨3914886,4172544⟩,
  ⟨3914818,4172480⟩,
  ⟨3914750,4172416⟩,
  ⟨3914683,4172353⟩,
  ⟨3914615,4172289⟩,
  ⟨3914547,4172225⟩,
  ⟨3914480,4172161⟩,
  ⟨3914412,4172098⟩,
  ⟨3914344,4172034⟩,
  ⟨3914277,4171970⟩,
  ⟨3914209,4171906⟩,
  ⟨3914141,4171843⟩,
  ⟨3914074,4171779⟩,
  ⟨3914006,4171715⟩,
  ⟨3913938,4171652⟩,
  ⟨3913871,4171588⟩,
  ⟨3913803,4171524⟩,
  ⟨3913736,4171461⟩,
  ⟨3913668,4171397⟩,
  ⟨3913600,4171333⟩,
  ⟨3913533,4171270⟩,
  ⟨3913465,4171206⟩,
  ⟨3913398,4171143⟩,
  ⟨3913330,4171079⟩,
  ⟨3913263,4171015⟩,
  ⟨3913195,4170952⟩,
  ⟨3913128,4170888⟩
]

theorem screenB558500Block07136_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07136 screenB558500Boundary07168 screenB558500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7136 screenB558500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows06144_06208 : List CellEndpoint := screenB558500Rows06144_06176++screenB558500Rows06176_06208
theorem screenB558500Block06144_06208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary06208 screenB558500Rows06144_06208 :=
  screenB558500Block06144_06176.append screenB558500Block06176_06208

def screenB558500Rows06208_06272 : List CellEndpoint := screenB558500Rows06208_06240++screenB558500Rows06240_06272
theorem screenB558500Block06208_06272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06208 screenB558500Boundary06272 screenB558500Rows06208_06272 :=
  screenB558500Block06208_06240.append screenB558500Block06240_06272

def screenB558500Rows06144_06272 : List CellEndpoint := screenB558500Rows06144_06208++screenB558500Rows06208_06272
theorem screenB558500Block06144_06272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary06272 screenB558500Rows06144_06272 :=
  screenB558500Block06144_06208.append screenB558500Block06208_06272

def screenB558500Rows06272_06336 : List CellEndpoint := screenB558500Rows06272_06304++screenB558500Rows06304_06336
theorem screenB558500Block06272_06336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06272 screenB558500Boundary06336 screenB558500Rows06272_06336 :=
  screenB558500Block06272_06304.append screenB558500Block06304_06336

def screenB558500Rows06336_06400 : List CellEndpoint := screenB558500Rows06336_06368++screenB558500Rows06368_06400
theorem screenB558500Block06336_06400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06336 screenB558500Boundary06400 screenB558500Rows06336_06400 :=
  screenB558500Block06336_06368.append screenB558500Block06368_06400

def screenB558500Rows06272_06400 : List CellEndpoint := screenB558500Rows06272_06336++screenB558500Rows06336_06400
theorem screenB558500Block06272_06400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06272 screenB558500Boundary06400 screenB558500Rows06272_06400 :=
  screenB558500Block06272_06336.append screenB558500Block06336_06400

def screenB558500Rows06144_06400 : List CellEndpoint := screenB558500Rows06144_06272++screenB558500Rows06272_06400
theorem screenB558500Block06144_06400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary06400 screenB558500Rows06144_06400 :=
  screenB558500Block06144_06272.append screenB558500Block06272_06400

def screenB558500Rows06400_06464 : List CellEndpoint := screenB558500Rows06400_06432++screenB558500Rows06432_06464
theorem screenB558500Block06400_06464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06400 screenB558500Boundary06464 screenB558500Rows06400_06464 :=
  screenB558500Block06400_06432.append screenB558500Block06432_06464

def screenB558500Rows06464_06528 : List CellEndpoint := screenB558500Rows06464_06496++screenB558500Rows06496_06528
theorem screenB558500Block06464_06528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06464 screenB558500Boundary06528 screenB558500Rows06464_06528 :=
  screenB558500Block06464_06496.append screenB558500Block06496_06528

def screenB558500Rows06400_06528 : List CellEndpoint := screenB558500Rows06400_06464++screenB558500Rows06464_06528
theorem screenB558500Block06400_06528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06400 screenB558500Boundary06528 screenB558500Rows06400_06528 :=
  screenB558500Block06400_06464.append screenB558500Block06464_06528

def screenB558500Rows06528_06592 : List CellEndpoint := screenB558500Rows06528_06560++screenB558500Rows06560_06592
theorem screenB558500Block06528_06592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06528 screenB558500Boundary06592 screenB558500Rows06528_06592 :=
  screenB558500Block06528_06560.append screenB558500Block06560_06592

def screenB558500Rows06592_06656 : List CellEndpoint := screenB558500Rows06592_06624++screenB558500Rows06624_06656
theorem screenB558500Block06592_06656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06592 screenB558500Boundary06656 screenB558500Rows06592_06656 :=
  screenB558500Block06592_06624.append screenB558500Block06624_06656

def screenB558500Rows06528_06656 : List CellEndpoint := screenB558500Rows06528_06592++screenB558500Rows06592_06656
theorem screenB558500Block06528_06656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06528 screenB558500Boundary06656 screenB558500Rows06528_06656 :=
  screenB558500Block06528_06592.append screenB558500Block06592_06656

def screenB558500Rows06400_06656 : List CellEndpoint := screenB558500Rows06400_06528++screenB558500Rows06528_06656
theorem screenB558500Block06400_06656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06400 screenB558500Boundary06656 screenB558500Rows06400_06656 :=
  screenB558500Block06400_06528.append screenB558500Block06528_06656

def screenB558500Rows06144_06656 : List CellEndpoint := screenB558500Rows06144_06400++screenB558500Rows06400_06656
theorem screenB558500Block06144_06656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary06656 screenB558500Rows06144_06656 :=
  screenB558500Block06144_06400.append screenB558500Block06400_06656

def screenB558500Rows06656_06720 : List CellEndpoint := screenB558500Rows06656_06688++screenB558500Rows06688_06720
theorem screenB558500Block06656_06720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06656 screenB558500Boundary06720 screenB558500Rows06656_06720 :=
  screenB558500Block06656_06688.append screenB558500Block06688_06720

def screenB558500Rows06720_06784 : List CellEndpoint := screenB558500Rows06720_06752++screenB558500Rows06752_06784
theorem screenB558500Block06720_06784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06720 screenB558500Boundary06784 screenB558500Rows06720_06784 :=
  screenB558500Block06720_06752.append screenB558500Block06752_06784

def screenB558500Rows06656_06784 : List CellEndpoint := screenB558500Rows06656_06720++screenB558500Rows06720_06784
theorem screenB558500Block06656_06784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06656 screenB558500Boundary06784 screenB558500Rows06656_06784 :=
  screenB558500Block06656_06720.append screenB558500Block06720_06784

def screenB558500Rows06784_06848 : List CellEndpoint := screenB558500Rows06784_06816++screenB558500Rows06816_06848
theorem screenB558500Block06784_06848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06784 screenB558500Boundary06848 screenB558500Rows06784_06848 :=
  screenB558500Block06784_06816.append screenB558500Block06816_06848

def screenB558500Rows06848_06912 : List CellEndpoint := screenB558500Rows06848_06880++screenB558500Rows06880_06912
theorem screenB558500Block06848_06912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06848 screenB558500Boundary06912 screenB558500Rows06848_06912 :=
  screenB558500Block06848_06880.append screenB558500Block06880_06912

def screenB558500Rows06784_06912 : List CellEndpoint := screenB558500Rows06784_06848++screenB558500Rows06848_06912
theorem screenB558500Block06784_06912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06784 screenB558500Boundary06912 screenB558500Rows06784_06912 :=
  screenB558500Block06784_06848.append screenB558500Block06848_06912

def screenB558500Rows06656_06912 : List CellEndpoint := screenB558500Rows06656_06784++screenB558500Rows06784_06912
theorem screenB558500Block06656_06912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06656 screenB558500Boundary06912 screenB558500Rows06656_06912 :=
  screenB558500Block06656_06784.append screenB558500Block06784_06912

def screenB558500Rows06912_06976 : List CellEndpoint := screenB558500Rows06912_06944++screenB558500Rows06944_06976
theorem screenB558500Block06912_06976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06912 screenB558500Boundary06976 screenB558500Rows06912_06976 :=
  screenB558500Block06912_06944.append screenB558500Block06944_06976

def screenB558500Rows06976_07040 : List CellEndpoint := screenB558500Rows06976_07008++screenB558500Rows07008_07040
theorem screenB558500Block06976_07040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06976 screenB558500Boundary07040 screenB558500Rows06976_07040 :=
  screenB558500Block06976_07008.append screenB558500Block07008_07040

def screenB558500Rows06912_07040 : List CellEndpoint := screenB558500Rows06912_06976++screenB558500Rows06976_07040
theorem screenB558500Block06912_07040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06912 screenB558500Boundary07040 screenB558500Rows06912_07040 :=
  screenB558500Block06912_06976.append screenB558500Block06976_07040

def screenB558500Rows07040_07104 : List CellEndpoint := screenB558500Rows07040_07072++screenB558500Rows07072_07104
theorem screenB558500Block07040_07104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07040 screenB558500Boundary07104 screenB558500Rows07040_07104 :=
  screenB558500Block07040_07072.append screenB558500Block07072_07104

def screenB558500Rows07104_07168 : List CellEndpoint := screenB558500Rows07104_07136++screenB558500Rows07136_07168
theorem screenB558500Block07104_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07104 screenB558500Boundary07168 screenB558500Rows07104_07168 :=
  screenB558500Block07104_07136.append screenB558500Block07136_07168

def screenB558500Rows07040_07168 : List CellEndpoint := screenB558500Rows07040_07104++screenB558500Rows07104_07168
theorem screenB558500Block07040_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07040 screenB558500Boundary07168 screenB558500Rows07040_07168 :=
  screenB558500Block07040_07104.append screenB558500Block07104_07168

def screenB558500Rows06912_07168 : List CellEndpoint := screenB558500Rows06912_07040++screenB558500Rows07040_07168
theorem screenB558500Block06912_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06912 screenB558500Boundary07168 screenB558500Rows06912_07168 :=
  screenB558500Block06912_07040.append screenB558500Block07040_07168

def screenB558500Rows06656_07168 : List CellEndpoint := screenB558500Rows06656_06912++screenB558500Rows06912_07168
theorem screenB558500Block06656_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06656 screenB558500Boundary07168 screenB558500Rows06656_07168 :=
  screenB558500Block06656_06912.append screenB558500Block06912_07168

def screenB558500Rows06144_07168 : List CellEndpoint := screenB558500Rows06144_06656++screenB558500Rows06656_07168
theorem screenB558500Block06144_07168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary07168 screenB558500Rows06144_07168 :=
  screenB558500Block06144_06656.append screenB558500Block06656_07168

end V8.RealModel.ScreenGrid
