import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows06144_06176 : List CellEndpoint := [
  ⟨3992089,4245399⟩,
  ⟨3992012,4245326⟩,
  ⟨3991935,4245253⟩,
  ⟨3991858,4245180⟩,
  ⟨3991781,4245107⟩,
  ⟨3991703,4245035⟩,
  ⟨3991626,4244962⟩,
  ⟨3991549,4244889⟩,
  ⟨3991472,4244816⟩,
  ⟨3991395,4244743⟩,
  ⟨3991318,4244670⟩,
  ⟨3991241,4244597⟩,
  ⟨3991164,4244524⟩,
  ⟨3991087,4244451⟩,
  ⟨3991009,4244379⟩,
  ⟨3990932,4244306⟩,
  ⟨3990855,4244233⟩,
  ⟨3990778,4244160⟩,
  ⟨3990701,4244087⟩,
  ⟨3990624,4244015⟩,
  ⟨3990547,4243942⟩,
  ⟨3990470,4243869⟩,
  ⟨3990393,4243796⟩,
  ⟨3990316,4243723⟩,
  ⟨3990239,4243651⟩,
  ⟨3990163,4243578⟩,
  ⟨3990086,4243505⟩,
  ⟨3990009,4243433⟩,
  ⟨3989932,4243360⟩,
  ⟨3989855,4243287⟩,
  ⟨3989778,4243215⟩,
  ⟨3989701,4243142⟩
]

theorem screenB570600Block06144_06176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary06176 screenB570600Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6144 screenB570600Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06176_06208 : List CellEndpoint := [
  ⟨3989624,4243069⟩,
  ⟨3989547,4242997⟩,
  ⟨3989470,4242924⟩,
  ⟨3989394,4242851⟩,
  ⟨3989317,4242779⟩,
  ⟨3989240,4242706⟩,
  ⟨3989163,4242634⟩,
  ⟨3989086,4242561⟩,
  ⟨3989010,4242488⟩,
  ⟨3988933,4242416⟩,
  ⟨3988856,4242343⟩,
  ⟨3988779,4242271⟩,
  ⟨3988703,4242198⟩,
  ⟨3988626,4242126⟩,
  ⟨3988549,4242053⟩,
  ⟨3988473,4241981⟩,
  ⟨3988396,4241908⟩,
  ⟨3988319,4241836⟩,
  ⟨3988242,4241763⟩,
  ⟨3988166,4241691⟩,
  ⟨3988089,4241618⟩,
  ⟨3988013,4241546⟩,
  ⟨3987936,4241474⟩,
  ⟨3987859,4241401⟩,
  ⟨3987783,4241329⟩,
  ⟨3987706,4241256⟩,
  ⟨3987630,4241184⟩,
  ⟨3987553,4241112⟩,
  ⟨3987476,4241039⟩,
  ⟨3987400,4240967⟩,
  ⟨3987323,4240895⟩,
  ⟨3987247,4240822⟩
]

theorem screenB570600Block06176_06208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06176 screenB570600Boundary06208 screenB570600Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6176 screenB570600Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06208_06240 : List CellEndpoint := [
  ⟨3987170,4240750⟩,
  ⟨3987094,4240678⟩,
  ⟨3987017,4240605⟩,
  ⟨3986941,4240533⟩,
  ⟨3986864,4240461⟩,
  ⟨3986788,4240389⟩,
  ⟨3986711,4240316⟩,
  ⟨3986635,4240244⟩,
  ⟨3986559,4240172⟩,
  ⟨3986482,4240100⟩,
  ⟨3986406,4240028⟩,
  ⟨3986329,4239955⟩,
  ⟨3986253,4239883⟩,
  ⟨3986177,4239811⟩,
  ⟨3986100,4239739⟩,
  ⟨3986024,4239667⟩,
  ⟨3985948,4239595⟩,
  ⟨3985871,4239522⟩,
  ⟨3985795,4239450⟩,
  ⟨3985719,4239378⟩,
  ⟨3985642,4239306⟩,
  ⟨3985566,4239234⟩,
  ⟨3985490,4239162⟩,
  ⟨3985413,4239090⟩,
  ⟨3985337,4239018⟩,
  ⟨3985261,4238946⟩,
  ⟨3985185,4238874⟩,
  ⟨3985109,4238802⟩,
  ⟨3985032,4238730⟩,
  ⟨3984956,4238658⟩,
  ⟨3984880,4238586⟩,
  ⟨3984804,4238514⟩
]

theorem screenB570600Block06208_06240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06208 screenB570600Boundary06240 screenB570600Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6208 screenB570600Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06240_06272 : List CellEndpoint := [
  ⟨3984728,4238442⟩,
  ⟨3984651,4238370⟩,
  ⟨3984575,4238298⟩,
  ⟨3984499,4238226⟩,
  ⟨3984423,4238154⟩,
  ⟨3984347,4238082⟩,
  ⟨3984271,4238010⟩,
  ⟨3984195,4237938⟩,
  ⟨3984119,4237866⟩,
  ⟨3984043,4237794⟩,
  ⟨3983967,4237722⟩,
  ⟨3983891,4237651⟩,
  ⟨3983814,4237579⟩,
  ⟨3983738,4237507⟩,
  ⟨3983662,4237435⟩,
  ⟨3983586,4237363⟩,
  ⟨3983510,4237291⟩,
  ⟨3983434,4237220⟩,
  ⟨3983358,4237148⟩,
  ⟨3983283,4237076⟩,
  ⟨3983207,4237004⟩,
  ⟨3983131,4236933⟩,
  ⟨3983055,4236861⟩,
  ⟨3982979,4236789⟩,
  ⟨3982903,4236717⟩,
  ⟨3982827,4236646⟩,
  ⟨3982751,4236574⟩,
  ⟨3982675,4236502⟩,
  ⟨3982599,4236431⟩,
  ⟨3982524,4236359⟩,
  ⟨3982448,4236287⟩,
  ⟨3982372,4236216⟩
]

theorem screenB570600Block06240_06272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06240 screenB570600Boundary06272 screenB570600Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6240 screenB570600Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06272_06304 : List CellEndpoint := [
  ⟨3982296,4236144⟩,
  ⟨3982220,4236072⟩,
  ⟨3982144,4236001⟩,
  ⟨3982069,4235929⟩,
  ⟨3981993,4235857⟩,
  ⟨3981917,4235786⟩,
  ⟨3981841,4235714⟩,
  ⟨3981766,4235643⟩,
  ⟨3981690,4235571⟩,
  ⟨3981614,4235500⟩,
  ⟨3981538,4235428⟩,
  ⟨3981463,4235357⟩,
  ⟨3981387,4235285⟩,
  ⟨3981311,4235214⟩,
  ⟨3981236,4235142⟩,
  ⟨3981160,4235071⟩,
  ⟨3981084,4234999⟩,
  ⟨3981009,4234928⟩,
  ⟨3980933,4234856⟩,
  ⟨3980857,4234785⟩,
  ⟨3980782,4234713⟩,
  ⟨3980706,4234642⟩,
  ⟨3980631,4234570⟩,
  ⟨3980555,4234499⟩,
  ⟨3980479,4234428⟩,
  ⟨3980404,4234356⟩,
  ⟨3980328,4234285⟩,
  ⟨3980253,4234213⟩,
  ⟨3980177,4234142⟩,
  ⟨3980102,4234071⟩,
  ⟨3980026,4233999⟩,
  ⟨3979951,4233928⟩
]

theorem screenB570600Block06272_06304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06272 screenB570600Boundary06304 screenB570600Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6272 screenB570600Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06304_06336 : List CellEndpoint := [
  ⟨3979875,4233857⟩,
  ⟨3979800,4233785⟩,
  ⟨3979724,4233714⟩,
  ⟨3979649,4233643⟩,
  ⟨3979573,4233572⟩,
  ⟨3979498,4233500⟩,
  ⟨3979423,4233429⟩,
  ⟨3979347,4233358⟩,
  ⟨3979272,4233287⟩,
  ⟨3979196,4233215⟩,
  ⟨3979121,4233144⟩,
  ⟨3979046,4233073⟩,
  ⟨3978970,4233002⟩,
  ⟨3978895,4232931⟩,
  ⟨3978820,4232859⟩,
  ⟨3978744,4232788⟩,
  ⟨3978669,4232717⟩,
  ⟨3978594,4232646⟩,
  ⟨3978518,4232575⟩,
  ⟨3978443,4232504⟩,
  ⟨3978368,4232433⟩,
  ⟨3978293,4232362⟩,
  ⟨3978217,4232290⟩,
  ⟨3978142,4232219⟩,
  ⟨3978067,4232148⟩,
  ⟨3977992,4232077⟩,
  ⟨3977916,4232006⟩,
  ⟨3977841,4231935⟩,
  ⟨3977766,4231864⟩,
  ⟨3977691,4231793⟩,
  ⟨3977616,4231722⟩,
  ⟨3977541,4231651⟩
]

theorem screenB570600Block06304_06336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06304 screenB570600Boundary06336 screenB570600Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6304 screenB570600Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06336_06368 : List CellEndpoint := [
  ⟨3977465,4231580⟩,
  ⟨3977390,4231509⟩,
  ⟨3977315,4231438⟩,
  ⟨3977240,4231367⟩,
  ⟨3977165,4231296⟩,
  ⟨3977090,4231225⟩,
  ⟨3977015,4231154⟩,
  ⟨3976940,4231083⟩,
  ⟨3976865,4231013⟩,
  ⟨3976790,4230942⟩,
  ⟨3976715,4230871⟩,
  ⟨3976640,4230800⟩,
  ⟨3976565,4230729⟩,
  ⟨3976490,4230658⟩,
  ⟨3976415,4230587⟩,
  ⟨3976340,4230516⟩,
  ⟨3976265,4230446⟩,
  ⟨3976190,4230375⟩,
  ⟨3976115,4230304⟩,
  ⟨3976040,4230233⟩,
  ⟨3975965,4230162⟩,
  ⟨3975890,4230092⟩,
  ⟨3975815,4230021⟩,
  ⟨3975740,4229950⟩,
  ⟨3975665,4229879⟩,
  ⟨3975590,4229809⟩,
  ⟨3975515,4229738⟩,
  ⟨3975441,4229667⟩,
  ⟨3975366,4229596⟩,
  ⟨3975291,4229526⟩,
  ⟨3975216,4229455⟩,
  ⟨3975141,4229384⟩
]

theorem screenB570600Block06336_06368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06336 screenB570600Boundary06368 screenB570600Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6336 screenB570600Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06368_06400 : List CellEndpoint := [
  ⟨3975066,4229314⟩,
  ⟨3974992,4229243⟩,
  ⟨3974917,4229172⟩,
  ⟨3974842,4229102⟩,
  ⟨3974767,4229031⟩,
  ⟨3974693,4228961⟩,
  ⟨3974618,4228890⟩,
  ⟨3974543,4228819⟩,
  ⟨3974468,4228749⟩,
  ⟨3974394,4228678⟩,
  ⟨3974319,4228608⟩,
  ⟨3974244,4228537⟩,
  ⟨3974170,4228467⟩,
  ⟨3974095,4228396⟩,
  ⟨3974020,4228325⟩,
  ⟨3973946,4228255⟩,
  ⟨3973871,4228184⟩,
  ⟨3973796,4228114⟩,
  ⟨3973722,4228043⟩,
  ⟨3973647,4227973⟩,
  ⟨3973572,4227902⟩,
  ⟨3973498,4227832⟩,
  ⟨3973423,4227762⟩,
  ⟨3973349,4227691⟩,
  ⟨3973274,4227621⟩,
  ⟨3973200,4227550⟩,
  ⟨3973125,4227480⟩,
  ⟨3973050,4227409⟩,
  ⟨3972976,4227339⟩,
  ⟨3972901,4227269⟩,
  ⟨3972827,4227198⟩,
  ⟨3972752,4227128⟩
]

theorem screenB570600Block06368_06400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06368 screenB570600Boundary06400 screenB570600Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6368 screenB570600Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06400_06432 : List CellEndpoint := [
  ⟨3972678,4227058⟩,
  ⟨3972603,4226987⟩,
  ⟨3972529,4226917⟩,
  ⟨3972455,4226847⟩,
  ⟨3972380,4226776⟩,
  ⟨3972306,4226706⟩,
  ⟨3972231,4226636⟩,
  ⟨3972157,4226565⟩,
  ⟨3972082,4226495⟩,
  ⟨3972008,4226425⟩,
  ⟨3971934,4226355⟩,
  ⟨3971859,4226284⟩,
  ⟨3971785,4226214⟩,
  ⟨3971711,4226144⟩,
  ⟨3971636,4226074⟩,
  ⟨3971562,4226004⟩,
  ⟨3971488,4225933⟩,
  ⟨3971413,4225863⟩,
  ⟨3971339,4225793⟩,
  ⟨3971265,4225723⟩,
  ⟨3971191,4225653⟩,
  ⟨3971116,4225583⟩,
  ⟨3971042,4225512⟩,
  ⟨3970968,4225442⟩,
  ⟨3970894,4225372⟩,
  ⟨3970819,4225302⟩,
  ⟨3970745,4225232⟩,
  ⟨3970671,4225162⟩,
  ⟨3970597,4225092⟩,
  ⟨3970523,4225022⟩,
  ⟨3970448,4224952⟩,
  ⟨3970374,4224882⟩
]

theorem screenB570600Block06400_06432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06400 screenB570600Boundary06432 screenB570600Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6400 screenB570600Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06432_06464 : List CellEndpoint := [
  ⟨3970300,4224812⟩,
  ⟨3970226,4224742⟩,
  ⟨3970152,4224672⟩,
  ⟨3970078,4224602⟩,
  ⟨3970004,4224532⟩,
  ⟨3969929,4224462⟩,
  ⟨3969855,4224392⟩,
  ⟨3969781,4224322⟩,
  ⟨3969707,4224252⟩,
  ⟨3969633,4224182⟩,
  ⟨3969559,4224112⟩,
  ⟨3969485,4224042⟩,
  ⟨3969411,4223972⟩,
  ⟨3969337,4223902⟩,
  ⟨3969263,4223832⟩,
  ⟨3969189,4223762⟩,
  ⟨3969115,4223693⟩,
  ⟨3969041,4223623⟩,
  ⟨3968967,4223553⟩,
  ⟨3968893,4223483⟩,
  ⟨3968819,4223413⟩,
  ⟨3968745,4223343⟩,
  ⟨3968671,4223274⟩,
  ⟨3968597,4223204⟩,
  ⟨3968523,4223134⟩,
  ⟨3968450,4223064⟩,
  ⟨3968376,4222994⟩,
  ⟨3968302,4222925⟩,
  ⟨3968228,4222855⟩,
  ⟨3968154,4222785⟩,
  ⟨3968080,4222715⟩,
  ⟨3968006,4222646⟩
]

theorem screenB570600Block06432_06464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06432 screenB570600Boundary06464 screenB570600Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6432 screenB570600Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06464_06496 : List CellEndpoint := [
  ⟨3967933,4222576⟩,
  ⟨3967859,4222506⟩,
  ⟨3967785,4222436⟩,
  ⟨3967711,4222367⟩,
  ⟨3967637,4222297⟩,
  ⟨3967564,4222227⟩,
  ⟨3967490,4222158⟩,
  ⟨3967416,4222088⟩,
  ⟨3967342,4222018⟩,
  ⟨3967269,4221949⟩,
  ⟨3967195,4221879⟩,
  ⟨3967121,4221810⟩,
  ⟨3967047,4221740⟩,
  ⟨3966974,4221670⟩,
  ⟨3966900,4221601⟩,
  ⟨3966826,4221531⟩,
  ⟨3966753,4221462⟩,
  ⟨3966679,4221392⟩,
  ⟨3966605,4221323⟩,
  ⟨3966532,4221253⟩,
  ⟨3966458,4221184⟩,
  ⟨3966385,4221114⟩,
  ⟨3966311,4221045⟩,
  ⟨3966237,4220975⟩,
  ⟨3966164,4220906⟩,
  ⟨3966090,4220836⟩,
  ⟨3966017,4220767⟩,
  ⟨3965943,4220697⟩,
  ⟨3965869,4220628⟩,
  ⟨3965796,4220558⟩,
  ⟨3965722,4220489⟩,
  ⟨3965649,4220419⟩
]

theorem screenB570600Block06464_06496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06464 screenB570600Boundary06496 screenB570600Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6464 screenB570600Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06496_06528 : List CellEndpoint := [
  ⟨3965575,4220350⟩,
  ⟨3965502,4220281⟩,
  ⟨3965428,4220211⟩,
  ⟨3965355,4220142⟩,
  ⟨3965281,4220072⟩,
  ⟨3965208,4220003⟩,
  ⟨3965135,4219934⟩,
  ⟨3965061,4219864⟩,
  ⟨3964988,4219795⟩,
  ⟨3964914,4219726⟩,
  ⟨3964841,4219656⟩,
  ⟨3964767,4219587⟩,
  ⟨3964694,4219518⟩,
  ⟨3964621,4219449⟩,
  ⟨3964547,4219379⟩,
  ⟨3964474,4219310⟩,
  ⟨3964401,4219241⟩,
  ⟨3964327,4219172⟩,
  ⟨3964254,4219102⟩,
  ⟨3964181,4219033⟩,
  ⟨3964107,4218964⟩,
  ⟨3964034,4218895⟩,
  ⟨3963961,4218825⟩,
  ⟨3963887,4218756⟩,
  ⟨3963814,4218687⟩,
  ⟨3963741,4218618⟩,
  ⟨3963668,4218549⟩,
  ⟨3963594,4218480⟩,
  ⟨3963521,4218410⟩,
  ⟨3963448,4218341⟩,
  ⟨3963375,4218272⟩,
  ⟨3963302,4218203⟩
]

theorem screenB570600Block06496_06528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06496 screenB570600Boundary06528 screenB570600Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6496 screenB570600Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06528_06560 : List CellEndpoint := [
  ⟨3963228,4218134⟩,
  ⟨3963155,4218065⟩,
  ⟨3963082,4217996⟩,
  ⟨3963009,4217927⟩,
  ⟨3962936,4217858⟩,
  ⟨3962863,4217789⟩,
  ⟨3962790,4217720⟩,
  ⟨3962716,4217651⟩,
  ⟨3962643,4217582⟩,
  ⟨3962570,4217513⟩,
  ⟨3962497,4217444⟩,
  ⟨3962424,4217375⟩,
  ⟨3962351,4217306⟩,
  ⟨3962278,4217237⟩,
  ⟨3962205,4217168⟩,
  ⟨3962132,4217099⟩,
  ⟨3962059,4217030⟩,
  ⟨3961986,4216961⟩,
  ⟨3961913,4216892⟩,
  ⟨3961840,4216823⟩,
  ⟨3961767,4216754⟩,
  ⟨3961694,4216685⟩,
  ⟨3961621,4216616⟩,
  ⟨3961548,4216547⟩,
  ⟨3961475,4216478⟩,
  ⟨3961402,4216410⟩,
  ⟨3961329,4216341⟩,
  ⟨3961256,4216272⟩,
  ⟨3961183,4216203⟩,
  ⟨3961110,4216134⟩,
  ⟨3961037,4216065⟩,
  ⟨3960965,4215997⟩
]

theorem screenB570600Block06528_06560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06528 screenB570600Boundary06560 screenB570600Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6528 screenB570600Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06560_06592 : List CellEndpoint := [
  ⟨3960892,4215928⟩,
  ⟨3960819,4215859⟩,
  ⟨3960746,4215790⟩,
  ⟨3960673,4215721⟩,
  ⟨3960600,4215653⟩,
  ⟨3960527,4215584⟩,
  ⟨3960455,4215515⟩,
  ⟨3960382,4215446⟩,
  ⟨3960309,4215378⟩,
  ⟨3960236,4215309⟩,
  ⟨3960163,4215240⟩,
  ⟨3960091,4215172⟩,
  ⟨3960018,4215103⟩,
  ⟨3959945,4215034⟩,
  ⟨3959872,4214966⟩,
  ⟨3959800,4214897⟩,
  ⟨3959727,4214828⟩,
  ⟨3959654,4214760⟩,
  ⟨3959582,4214691⟩,
  ⟨3959509,4214622⟩,
  ⟨3959436,4214554⟩,
  ⟨3959364,4214485⟩,
  ⟨3959291,4214417⟩,
  ⟨3959218,4214348⟩,
  ⟨3959146,4214279⟩,
  ⟨3959073,4214211⟩,
  ⟨3959000,4214142⟩,
  ⟨3958928,4214074⟩,
  ⟨3958855,4214005⟩,
  ⟨3958783,4213937⟩,
  ⟨3958710,4213868⟩,
  ⟨3958637,4213800⟩
]

theorem screenB570600Block06560_06592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06560 screenB570600Boundary06592 screenB570600Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6560 screenB570600Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06592_06624 : List CellEndpoint := [
  ⟨3958565,4213731⟩,
  ⟨3958492,4213663⟩,
  ⟨3958420,4213594⟩,
  ⟨3958347,4213526⟩,
  ⟨3958275,4213457⟩,
  ⟨3958202,4213389⟩,
  ⟨3958130,4213320⟩,
  ⟨3958057,4213252⟩,
  ⟨3957985,4213184⟩,
  ⟨3957912,4213115⟩,
  ⟨3957840,4213047⟩,
  ⟨3957767,4212978⟩,
  ⟨3957695,4212910⟩,
  ⟨3957622,4212842⟩,
  ⟨3957550,4212773⟩,
  ⟨3957478,4212705⟩,
  ⟨3957405,4212637⟩,
  ⟨3957333,4212568⟩,
  ⟨3957260,4212500⟩,
  ⟨3957188,4212432⟩,
  ⟨3957116,4212363⟩,
  ⟨3957043,4212295⟩,
  ⟨3956971,4212227⟩,
  ⟨3956899,4212158⟩,
  ⟨3956826,4212090⟩,
  ⟨3956754,4212022⟩,
  ⟨3956682,4211954⟩,
  ⟨3956609,4211885⟩,
  ⟨3956537,4211817⟩,
  ⟨3956465,4211749⟩,
  ⟨3956393,4211681⟩,
  ⟨3956320,4211613⟩
]

theorem screenB570600Block06592_06624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06592 screenB570600Boundary06624 screenB570600Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6592 screenB570600Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06624_06656 : List CellEndpoint := [
  ⟨3956248,4211544⟩,
  ⟨3956176,4211476⟩,
  ⟨3956104,4211408⟩,
  ⟨3956031,4211340⟩,
  ⟨3955959,4211272⟩,
  ⟨3955887,4211203⟩,
  ⟨3955815,4211135⟩,
  ⟨3955742,4211067⟩,
  ⟨3955670,4210999⟩,
  ⟨3955598,4210931⟩,
  ⟨3955526,4210863⟩,
  ⟨3955454,4210795⟩,
  ⟨3955382,4210727⟩,
  ⟨3955310,4210659⟩,
  ⟨3955237,4210591⟩,
  ⟨3955165,4210522⟩,
  ⟨3955093,4210454⟩,
  ⟨3955021,4210386⟩,
  ⟨3954949,4210318⟩,
  ⟨3954877,4210250⟩,
  ⟨3954805,4210182⟩,
  ⟨3954733,4210114⟩,
  ⟨3954661,4210046⟩,
  ⟨3954589,4209978⟩,
  ⟨3954517,4209910⟩,
  ⟨3954445,4209842⟩,
  ⟨3954373,4209774⟩,
  ⟨3954301,4209707⟩,
  ⟨3954229,4209639⟩,
  ⟨3954157,4209571⟩,
  ⟨3954085,4209503⟩,
  ⟨3954013,4209435⟩
]

theorem screenB570600Block06624_06656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06624 screenB570600Boundary06656 screenB570600Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6624 screenB570600Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06656_06688 : List CellEndpoint := [
  ⟨3953941,4209367⟩,
  ⟨3953869,4209299⟩,
  ⟨3953797,4209231⟩,
  ⟨3953725,4209163⟩,
  ⟨3953653,4209095⟩,
  ⟨3953581,4209028⟩,
  ⟨3953510,4208960⟩,
  ⟨3953438,4208892⟩,
  ⟨3953366,4208824⟩,
  ⟨3953294,4208756⟩,
  ⟨3953222,4208688⟩,
  ⟨3953150,4208621⟩,
  ⟨3953078,4208553⟩,
  ⟨3953007,4208485⟩,
  ⟨3952935,4208417⟩,
  ⟨3952863,4208350⟩,
  ⟨3952791,4208282⟩,
  ⟨3952719,4208214⟩,
  ⟨3952648,4208146⟩,
  ⟨3952576,4208079⟩,
  ⟨3952504,4208011⟩,
  ⟨3952432,4207943⟩,
  ⟨3952361,4207875⟩,
  ⟨3952289,4207808⟩,
  ⟨3952217,4207740⟩,
  ⟨3952145,4207672⟩,
  ⟨3952074,4207605⟩,
  ⟨3952002,4207537⟩,
  ⟨3951930,4207469⟩,
  ⟨3951859,4207402⟩,
  ⟨3951787,4207334⟩,
  ⟨3951715,4207267⟩
]

theorem screenB570600Block06656_06688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06656 screenB570600Boundary06688 screenB570600Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6656 screenB570600Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06688_06720 : List CellEndpoint := [
  ⟨3951644,4207199⟩,
  ⟨3951572,4207131⟩,
  ⟨3951501,4207064⟩,
  ⟨3951429,4206996⟩,
  ⟨3951357,4206929⟩,
  ⟨3951286,4206861⟩,
  ⟨3951214,4206793⟩,
  ⟨3951143,4206726⟩,
  ⟨3951071,4206658⟩,
  ⟨3950999,4206591⟩,
  ⟨3950928,4206523⟩,
  ⟨3950856,4206456⟩,
  ⟨3950785,4206388⟩,
  ⟨3950713,4206321⟩,
  ⟨3950642,4206253⟩,
  ⟨3950570,4206186⟩,
  ⟨3950499,4206118⟩,
  ⟨3950427,4206051⟩,
  ⟨3950356,4205984⟩,
  ⟨3950284,4205916⟩,
  ⟨3950213,4205849⟩,
  ⟨3950141,4205781⟩,
  ⟨3950070,4205714⟩,
  ⟨3949999,4205646⟩,
  ⟨3949927,4205579⟩,
  ⟨3949856,4205512⟩,
  ⟨3949784,4205444⟩,
  ⟨3949713,4205377⟩,
  ⟨3949642,4205310⟩,
  ⟨3949570,4205242⟩,
  ⟨3949499,4205175⟩,
  ⟨3949428,4205108⟩
]

theorem screenB570600Block06688_06720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06688 screenB570600Boundary06720 screenB570600Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6688 screenB570600Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06720_06752 : List CellEndpoint := [
  ⟨3949356,4205040⟩,
  ⟨3949285,4204973⟩,
  ⟨3949214,4204906⟩,
  ⟨3949142,4204838⟩,
  ⟨3949071,4204771⟩,
  ⟨3949000,4204704⟩,
  ⟨3948928,4204637⟩,
  ⟨3948857,4204569⟩,
  ⟨3948786,4204502⟩,
  ⟨3948714,4204435⟩,
  ⟨3948643,4204368⟩,
  ⟨3948572,4204300⟩,
  ⟨3948501,4204233⟩,
  ⟨3948430,4204166⟩,
  ⟨3948358,4204099⟩,
  ⟨3948287,4204032⟩,
  ⟨3948216,4203964⟩,
  ⟨3948145,4203897⟩,
  ⟨3948074,4203830⟩,
  ⟨3948002,4203763⟩,
  ⟨3947931,4203696⟩,
  ⟨3947860,4203629⟩,
  ⟨3947789,4203562⟩,
  ⟨3947718,4203494⟩,
  ⟨3947647,4203427⟩,
  ⟨3947576,4203360⟩,
  ⟨3947504,4203293⟩,
  ⟨3947433,4203226⟩,
  ⟨3947362,4203159⟩,
  ⟨3947291,4203092⟩,
  ⟨3947220,4203025⟩,
  ⟨3947149,4202958⟩
]

theorem screenB570600Block06720_06752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06720 screenB570600Boundary06752 screenB570600Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6720 screenB570600Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06752_06784 : List CellEndpoint := [
  ⟨3947078,4202891⟩,
  ⟨3947007,4202824⟩,
  ⟨3946936,4202757⟩,
  ⟨3946865,4202690⟩,
  ⟨3946794,4202623⟩,
  ⟨3946723,4202556⟩,
  ⟨3946652,4202489⟩,
  ⟨3946581,4202422⟩,
  ⟨3946510,4202355⟩,
  ⟨3946439,4202288⟩,
  ⟨3946368,4202221⟩,
  ⟨3946297,4202154⟩,
  ⟨3946226,4202087⟩,
  ⟨3946155,4202020⟩,
  ⟨3946084,4201953⟩,
  ⟨3946014,4201887⟩,
  ⟨3945943,4201820⟩,
  ⟨3945872,4201753⟩,
  ⟨3945801,4201686⟩,
  ⟨3945730,4201619⟩,
  ⟨3945659,4201552⟩,
  ⟨3945588,4201485⟩,
  ⟨3945517,4201419⟩,
  ⟨3945447,4201352⟩,
  ⟨3945376,4201285⟩,
  ⟨3945305,4201218⟩,
  ⟨3945234,4201151⟩,
  ⟨3945163,4201084⟩,
  ⟨3945093,4201018⟩,
  ⟨3945022,4200951⟩,
  ⟨3944951,4200884⟩,
  ⟨3944880,4200817⟩
]

theorem screenB570600Block06752_06784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06752 screenB570600Boundary06784 screenB570600Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6752 screenB570600Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06784_06816 : List CellEndpoint := [
  ⟨3944810,4200751⟩,
  ⟨3944739,4200684⟩,
  ⟨3944668,4200617⟩,
  ⟨3944597,4200550⟩,
  ⟨3944527,4200484⟩,
  ⟨3944456,4200417⟩,
  ⟨3944385,4200350⟩,
  ⟨3944315,4200284⟩,
  ⟨3944244,4200217⟩,
  ⟨3944173,4200150⟩,
  ⟨3944103,4200084⟩,
  ⟨3944032,4200017⟩,
  ⟨3943961,4199950⟩,
  ⟨3943891,4199884⟩,
  ⟨3943820,4199817⟩,
  ⟨3943749,4199751⟩,
  ⟨3943679,4199684⟩,
  ⟨3943608,4199617⟩,
  ⟨3943538,4199551⟩,
  ⟨3943467,4199484⟩,
  ⟨3943397,4199418⟩,
  ⟨3943326,4199351⟩,
  ⟨3943255,4199285⟩,
  ⟨3943185,4199218⟩,
  ⟨3943114,4199151⟩,
  ⟨3943044,4199085⟩,
  ⟨3942973,4199018⟩,
  ⟨3942903,4198952⟩,
  ⟨3942832,4198885⟩,
  ⟨3942762,4198819⟩,
  ⟨3942691,4198752⟩,
  ⟨3942621,4198686⟩
]

theorem screenB570600Block06784_06816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06784 screenB570600Boundary06816 screenB570600Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6784 screenB570600Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06816_06848 : List CellEndpoint := [
  ⟨3942550,4198620⟩,
  ⟨3942480,4198553⟩,
  ⟨3942410,4198487⟩,
  ⟨3942339,4198420⟩,
  ⟨3942269,4198354⟩,
  ⟨3942198,4198287⟩,
  ⟨3942128,4198221⟩,
  ⟨3942057,4198155⟩,
  ⟨3941987,4198088⟩,
  ⟨3941917,4198022⟩,
  ⟨3941846,4197955⟩,
  ⟨3941776,4197889⟩,
  ⟨3941706,4197823⟩,
  ⟨3941635,4197756⟩,
  ⟨3941565,4197690⟩,
  ⟨3941495,4197624⟩,
  ⟨3941424,4197557⟩,
  ⟨3941354,4197491⟩,
  ⟨3941284,4197425⟩,
  ⟨3941213,4197358⟩,
  ⟨3941143,4197292⟩,
  ⟨3941073,4197226⟩,
  ⟨3941003,4197160⟩,
  ⟨3940932,4197093⟩,
  ⟨3940862,4197027⟩,
  ⟨3940792,4196961⟩,
  ⟨3940722,4196895⟩,
  ⟨3940651,4196828⟩,
  ⟨3940581,4196762⟩,
  ⟨3940511,4196696⟩,
  ⟨3940441,4196630⟩,
  ⟨3940371,4196564⟩
]

theorem screenB570600Block06816_06848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06816 screenB570600Boundary06848 screenB570600Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6816 screenB570600Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06848_06880 : List CellEndpoint := [
  ⟨3940300,4196497⟩,
  ⟨3940230,4196431⟩,
  ⟨3940160,4196365⟩,
  ⟨3940090,4196299⟩,
  ⟨3940020,4196233⟩,
  ⟨3939950,4196167⟩,
  ⟨3939880,4196100⟩,
  ⟨3939809,4196034⟩,
  ⟨3939739,4195968⟩,
  ⟨3939669,4195902⟩,
  ⟨3939599,4195836⟩,
  ⟨3939529,4195770⟩,
  ⟨3939459,4195704⟩,
  ⟨3939389,4195638⟩,
  ⟨3939319,4195572⟩,
  ⟨3939249,4195506⟩,
  ⟨3939179,4195440⟩,
  ⟨3939109,4195374⟩,
  ⟨3939039,4195308⟩,
  ⟨3938969,4195242⟩,
  ⟨3938899,4195176⟩,
  ⟨3938829,4195110⟩,
  ⟨3938759,4195044⟩,
  ⟨3938689,4194978⟩,
  ⟨3938619,4194912⟩,
  ⟨3938549,4194846⟩,
  ⟨3938479,4194780⟩,
  ⟨3938409,4194714⟩,
  ⟨3938339,4194648⟩,
  ⟨3938269,4194582⟩,
  ⟨3938200,4194516⟩,
  ⟨3938130,4194450⟩
]

theorem screenB570600Block06848_06880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06848 screenB570600Boundary06880 screenB570600Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6848 screenB570600Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06880_06912 : List CellEndpoint := [
  ⟨3938060,4194384⟩,
  ⟨3937990,4194318⟩,
  ⟨3937920,4194252⟩,
  ⟨3937850,4194187⟩,
  ⟨3937780,4194121⟩,
  ⟨3937710,4194055⟩,
  ⟨3937641,4193989⟩,
  ⟨3937571,4193923⟩,
  ⟨3937501,4193857⟩,
  ⟨3937431,4193791⟩,
  ⟨3937361,4193726⟩,
  ⟨3937292,4193660⟩,
  ⟨3937222,4193594⟩,
  ⟨3937152,4193528⟩,
  ⟨3937082,4193462⟩,
  ⟨3937013,4193397⟩,
  ⟨3936943,4193331⟩,
  ⟨3936873,4193265⟩,
  ⟨3936803,4193199⟩,
  ⟨3936734,4193134⟩,
  ⟨3936664,4193068⟩,
  ⟨3936594,4193002⟩,
  ⟨3936525,4192936⟩,
  ⟨3936455,4192871⟩,
  ⟨3936385,4192805⟩,
  ⟨3936316,4192739⟩,
  ⟨3936246,4192674⟩,
  ⟨3936176,4192608⟩,
  ⟨3936107,4192542⟩,
  ⟨3936037,4192477⟩,
  ⟨3935967,4192411⟩,
  ⟨3935898,4192345⟩
]

theorem screenB570600Block06880_06912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06880 screenB570600Boundary06912 screenB570600Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6880 screenB570600Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06912_06944 : List CellEndpoint := [
  ⟨3935828,4192280⟩,
  ⟨3935759,4192214⟩,
  ⟨3935689,4192149⟩,
  ⟨3935620,4192083⟩,
  ⟨3935550,4192017⟩,
  ⟨3935480,4191952⟩,
  ⟨3935411,4191886⟩,
  ⟨3935341,4191821⟩,
  ⟨3935272,4191755⟩,
  ⟨3935202,4191690⟩,
  ⟨3935133,4191624⟩,
  ⟨3935063,4191558⟩,
  ⟨3934994,4191493⟩,
  ⟨3934924,4191427⟩,
  ⟨3934855,4191362⟩,
  ⟨3934785,4191296⟩,
  ⟨3934716,4191231⟩,
  ⟨3934646,4191165⟩,
  ⟨3934577,4191100⟩,
  ⟨3934508,4191035⟩,
  ⟨3934438,4190969⟩,
  ⟨3934369,4190904⟩,
  ⟨3934299,4190838⟩,
  ⟨3934230,4190773⟩,
  ⟨3934161,4190707⟩,
  ⟨3934091,4190642⟩,
  ⟨3934022,4190576⟩,
  ⟨3933952,4190511⟩,
  ⟨3933883,4190446⟩,
  ⟨3933814,4190380⟩,
  ⟨3933744,4190315⟩,
  ⟨3933675,4190250⟩
]

theorem screenB570600Block06912_06944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06912 screenB570600Boundary06944 screenB570600Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6912 screenB570600Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06944_06976 : List CellEndpoint := [
  ⟨3933606,4190184⟩,
  ⟨3933536,4190119⟩,
  ⟨3933467,4190054⟩,
  ⟨3933398,4189988⟩,
  ⟨3933329,4189923⟩,
  ⟨3933259,4189858⟩,
  ⟨3933190,4189792⟩,
  ⟨3933121,4189727⟩,
  ⟨3933051,4189662⟩,
  ⟨3932982,4189596⟩,
  ⟨3932913,4189531⟩,
  ⟨3932844,4189466⟩,
  ⟨3932775,4189401⟩,
  ⟨3932705,4189335⟩,
  ⟨3932636,4189270⟩,
  ⟨3932567,4189205⟩,
  ⟨3932498,4189140⟩,
  ⟨3932429,4189074⟩,
  ⟨3932359,4189009⟩,
  ⟨3932290,4188944⟩,
  ⟨3932221,4188879⟩,
  ⟨3932152,4188814⟩,
  ⟨3932083,4188749⟩,
  ⟨3932014,4188683⟩,
  ⟨3931945,4188618⟩,
  ⟨3931876,4188553⟩,
  ⟨3931806,4188488⟩,
  ⟨3931737,4188423⟩,
  ⟨3931668,4188358⟩,
  ⟨3931599,4188293⟩,
  ⟨3931530,4188227⟩,
  ⟨3931461,4188162⟩
]

theorem screenB570600Block06944_06976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06944 screenB570600Boundary06976 screenB570600Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6944 screenB570600Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06976_07008 : List CellEndpoint := [
  ⟨3931392,4188097⟩,
  ⟨3931323,4188032⟩,
  ⟨3931254,4187967⟩,
  ⟨3931185,4187902⟩,
  ⟨3931116,4187837⟩,
  ⟨3931047,4187772⟩,
  ⟨3930978,4187707⟩,
  ⟨3930909,4187642⟩,
  ⟨3930840,4187577⟩,
  ⟨3930771,4187512⟩,
  ⟨3930702,4187447⟩,
  ⟨3930633,4187382⟩,
  ⟨3930564,4187317⟩,
  ⟨3930495,4187252⟩,
  ⟨3930426,4187187⟩,
  ⟨3930358,4187122⟩,
  ⟨3930289,4187057⟩,
  ⟨3930220,4186992⟩,
  ⟨3930151,4186927⟩,
  ⟨3930082,4186862⟩,
  ⟨3930013,4186797⟩,
  ⟨3929944,4186732⟩,
  ⟨3929875,4186668⟩,
  ⟨3929807,4186603⟩,
  ⟨3929738,4186538⟩,
  ⟨3929669,4186473⟩,
  ⟨3929600,4186408⟩,
  ⟨3929531,4186343⟩,
  ⟨3929463,4186278⟩,
  ⟨3929394,4186213⟩,
  ⟨3929325,4186149⟩,
  ⟨3929256,4186084⟩
]

theorem screenB570600Block06976_07008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06976 screenB570600Boundary07008 screenB570600Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 6976 screenB570600Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07008_07040 : List CellEndpoint := [
  ⟨3929187,4186019⟩,
  ⟨3929119,4185954⟩,
  ⟨3929050,4185889⟩,
  ⟨3928981,4185825⟩,
  ⟨3928913,4185760⟩,
  ⟨3928844,4185695⟩,
  ⟨3928775,4185630⟩,
  ⟨3928706,4185566⟩,
  ⟨3928638,4185501⟩,
  ⟨3928569,4185436⟩,
  ⟨3928500,4185371⟩,
  ⟨3928432,4185307⟩,
  ⟨3928363,4185242⟩,
  ⟨3928294,4185177⟩,
  ⟨3928226,4185112⟩,
  ⟨3928157,4185048⟩,
  ⟨3928088,4184983⟩,
  ⟨3928020,4184918⟩,
  ⟨3927951,4184854⟩,
  ⟨3927883,4184789⟩,
  ⟨3927814,4184724⟩,
  ⟨3927745,4184660⟩,
  ⟨3927677,4184595⟩,
  ⟨3927608,4184530⟩,
  ⟨3927540,4184466⟩,
  ⟨3927471,4184401⟩,
  ⟨3927403,4184337⟩,
  ⟨3927334,4184272⟩,
  ⟨3927266,4184207⟩,
  ⟨3927197,4184143⟩,
  ⟨3927129,4184078⟩,
  ⟨3927060,4184014⟩
]

theorem screenB570600Block07008_07040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07008 screenB570600Boundary07040 screenB570600Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7008 screenB570600Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07040_07072 : List CellEndpoint := [
  ⟨3926992,4183949⟩,
  ⟨3926923,4183885⟩,
  ⟨3926855,4183820⟩,
  ⟨3926786,4183756⟩,
  ⟨3926718,4183691⟩,
  ⟨3926649,4183627⟩,
  ⟨3926581,4183562⟩,
  ⟨3926512,4183498⟩,
  ⟨3926444,4183433⟩,
  ⟨3926376,4183369⟩,
  ⟨3926307,4183304⟩,
  ⟨3926239,4183240⟩,
  ⟨3926170,4183175⟩,
  ⟨3926102,4183111⟩,
  ⟨3926034,4183046⟩,
  ⟨3925965,4182982⟩,
  ⟨3925897,4182918⟩,
  ⟨3925829,4182853⟩,
  ⟨3925760,4182789⟩,
  ⟨3925692,4182724⟩,
  ⟨3925624,4182660⟩,
  ⟨3925555,4182596⟩,
  ⟨3925487,4182531⟩,
  ⟨3925419,4182467⟩,
  ⟨3925350,4182402⟩,
  ⟨3925282,4182338⟩,
  ⟨3925214,4182274⟩,
  ⟨3925146,4182209⟩,
  ⟨3925077,4182145⟩,
  ⟨3925009,4182081⟩,
  ⟨3924941,4182017⟩,
  ⟨3924873,4181952⟩
]

theorem screenB570600Block07040_07072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07040 screenB570600Boundary07072 screenB570600Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7040 screenB570600Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07072_07104 : List CellEndpoint := [
  ⟨3924804,4181888⟩,
  ⟨3924736,4181824⟩,
  ⟨3924668,4181759⟩,
  ⟨3924600,4181695⟩,
  ⟨3924532,4181631⟩,
  ⟨3924463,4181567⟩,
  ⟨3924395,4181502⟩,
  ⟨3924327,4181438⟩,
  ⟨3924259,4181374⟩,
  ⟨3924191,4181310⟩,
  ⟨3924123,4181245⟩,
  ⟨3924055,4181181⟩,
  ⟨3923986,4181117⟩,
  ⟨3923918,4181053⟩,
  ⟨3923850,4180989⟩,
  ⟨3923782,4180925⟩,
  ⟨3923714,4180860⟩,
  ⟨3923646,4180796⟩,
  ⟨3923578,4180732⟩,
  ⟨3923510,4180668⟩,
  ⟨3923442,4180604⟩,
  ⟨3923374,4180540⟩,
  ⟨3923306,4180476⟩,
  ⟨3923238,4180412⟩,
  ⟨3923170,4180347⟩,
  ⟨3923102,4180283⟩,
  ⟨3923034,4180219⟩,
  ⟨3922966,4180155⟩,
  ⟨3922898,4180091⟩,
  ⟨3922830,4180027⟩,
  ⟨3922762,4179963⟩,
  ⟨3922694,4179899⟩
]

theorem screenB570600Block07072_07104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07072 screenB570600Boundary07104 screenB570600Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7072 screenB570600Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07104_07136 : List CellEndpoint := [
  ⟨3922626,4179835⟩,
  ⟨3922558,4179771⟩,
  ⟨3922490,4179707⟩,
  ⟨3922422,4179643⟩,
  ⟨3922354,4179579⟩,
  ⟨3922286,4179515⟩,
  ⟨3922218,4179451⟩,
  ⟨3922150,4179387⟩,
  ⟨3922083,4179323⟩,
  ⟨3922015,4179259⟩,
  ⟨3921947,4179195⟩,
  ⟨3921879,4179131⟩,
  ⟨3921811,4179067⟩,
  ⟨3921743,4179003⟩,
  ⟨3921675,4178939⟩,
  ⟨3921608,4178876⟩,
  ⟨3921540,4178812⟩,
  ⟨3921472,4178748⟩,
  ⟨3921404,4178684⟩,
  ⟨3921336,4178620⟩,
  ⟨3921269,4178556⟩,
  ⟨3921201,4178492⟩,
  ⟨3921133,4178428⟩,
  ⟨3921065,4178365⟩,
  ⟨3920998,4178301⟩,
  ⟨3920930,4178237⟩,
  ⟨3920862,4178173⟩,
  ⟨3920794,4178109⟩,
  ⟨3920727,4178046⟩,
  ⟨3920659,4177982⟩,
  ⟨3920591,4177918⟩,
  ⟨3920524,4177854⟩
]

theorem screenB570600Block07104_07136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07104 screenB570600Boundary07136 screenB570600Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7104 screenB570600Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07136_07168 : List CellEndpoint := [
  ⟨3920456,4177790⟩,
  ⟨3920388,4177727⟩,
  ⟨3920321,4177663⟩,
  ⟨3920253,4177599⟩,
  ⟨3920185,4177535⟩,
  ⟨3920118,4177472⟩,
  ⟨3920050,4177408⟩,
  ⟨3919982,4177344⟩,
  ⟨3919915,4177281⟩,
  ⟨3919847,4177217⟩,
  ⟨3919780,4177153⟩,
  ⟨3919712,4177089⟩,
  ⟨3919644,4177026⟩,
  ⟨3919577,4176962⟩,
  ⟨3919509,4176898⟩,
  ⟨3919442,4176835⟩,
  ⟨3919374,4176771⟩,
  ⟨3919307,4176708⟩,
  ⟨3919239,4176644⟩,
  ⟨3919172,4176580⟩,
  ⟨3919104,4176517⟩,
  ⟨3919036,4176453⟩,
  ⟨3918969,4176390⟩,
  ⟨3918902,4176326⟩,
  ⟨3918834,4176262⟩,
  ⟨3918767,4176199⟩,
  ⟨3918699,4176135⟩,
  ⟨3918632,4176072⟩,
  ⟨3918564,4176008⟩,
  ⟨3918497,4175945⟩,
  ⟨3918429,4175881⟩,
  ⟨3918362,4175818⟩
]

theorem screenB570600Block07136_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07136 screenB570600Boundary07168 screenB570600Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7136 screenB570600Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows06144_06208 : List CellEndpoint := screenB570600Rows06144_06176++screenB570600Rows06176_06208
theorem screenB570600Block06144_06208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary06208 screenB570600Rows06144_06208 :=
  screenB570600Block06144_06176.append screenB570600Block06176_06208

def screenB570600Rows06208_06272 : List CellEndpoint := screenB570600Rows06208_06240++screenB570600Rows06240_06272
theorem screenB570600Block06208_06272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06208 screenB570600Boundary06272 screenB570600Rows06208_06272 :=
  screenB570600Block06208_06240.append screenB570600Block06240_06272

def screenB570600Rows06144_06272 : List CellEndpoint := screenB570600Rows06144_06208++screenB570600Rows06208_06272
theorem screenB570600Block06144_06272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary06272 screenB570600Rows06144_06272 :=
  screenB570600Block06144_06208.append screenB570600Block06208_06272

def screenB570600Rows06272_06336 : List CellEndpoint := screenB570600Rows06272_06304++screenB570600Rows06304_06336
theorem screenB570600Block06272_06336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06272 screenB570600Boundary06336 screenB570600Rows06272_06336 :=
  screenB570600Block06272_06304.append screenB570600Block06304_06336

def screenB570600Rows06336_06400 : List CellEndpoint := screenB570600Rows06336_06368++screenB570600Rows06368_06400
theorem screenB570600Block06336_06400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06336 screenB570600Boundary06400 screenB570600Rows06336_06400 :=
  screenB570600Block06336_06368.append screenB570600Block06368_06400

def screenB570600Rows06272_06400 : List CellEndpoint := screenB570600Rows06272_06336++screenB570600Rows06336_06400
theorem screenB570600Block06272_06400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06272 screenB570600Boundary06400 screenB570600Rows06272_06400 :=
  screenB570600Block06272_06336.append screenB570600Block06336_06400

def screenB570600Rows06144_06400 : List CellEndpoint := screenB570600Rows06144_06272++screenB570600Rows06272_06400
theorem screenB570600Block06144_06400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary06400 screenB570600Rows06144_06400 :=
  screenB570600Block06144_06272.append screenB570600Block06272_06400

def screenB570600Rows06400_06464 : List CellEndpoint := screenB570600Rows06400_06432++screenB570600Rows06432_06464
theorem screenB570600Block06400_06464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06400 screenB570600Boundary06464 screenB570600Rows06400_06464 :=
  screenB570600Block06400_06432.append screenB570600Block06432_06464

def screenB570600Rows06464_06528 : List CellEndpoint := screenB570600Rows06464_06496++screenB570600Rows06496_06528
theorem screenB570600Block06464_06528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06464 screenB570600Boundary06528 screenB570600Rows06464_06528 :=
  screenB570600Block06464_06496.append screenB570600Block06496_06528

def screenB570600Rows06400_06528 : List CellEndpoint := screenB570600Rows06400_06464++screenB570600Rows06464_06528
theorem screenB570600Block06400_06528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06400 screenB570600Boundary06528 screenB570600Rows06400_06528 :=
  screenB570600Block06400_06464.append screenB570600Block06464_06528

def screenB570600Rows06528_06592 : List CellEndpoint := screenB570600Rows06528_06560++screenB570600Rows06560_06592
theorem screenB570600Block06528_06592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06528 screenB570600Boundary06592 screenB570600Rows06528_06592 :=
  screenB570600Block06528_06560.append screenB570600Block06560_06592

def screenB570600Rows06592_06656 : List CellEndpoint := screenB570600Rows06592_06624++screenB570600Rows06624_06656
theorem screenB570600Block06592_06656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06592 screenB570600Boundary06656 screenB570600Rows06592_06656 :=
  screenB570600Block06592_06624.append screenB570600Block06624_06656

def screenB570600Rows06528_06656 : List CellEndpoint := screenB570600Rows06528_06592++screenB570600Rows06592_06656
theorem screenB570600Block06528_06656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06528 screenB570600Boundary06656 screenB570600Rows06528_06656 :=
  screenB570600Block06528_06592.append screenB570600Block06592_06656

def screenB570600Rows06400_06656 : List CellEndpoint := screenB570600Rows06400_06528++screenB570600Rows06528_06656
theorem screenB570600Block06400_06656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06400 screenB570600Boundary06656 screenB570600Rows06400_06656 :=
  screenB570600Block06400_06528.append screenB570600Block06528_06656

def screenB570600Rows06144_06656 : List CellEndpoint := screenB570600Rows06144_06400++screenB570600Rows06400_06656
theorem screenB570600Block06144_06656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary06656 screenB570600Rows06144_06656 :=
  screenB570600Block06144_06400.append screenB570600Block06400_06656

def screenB570600Rows06656_06720 : List CellEndpoint := screenB570600Rows06656_06688++screenB570600Rows06688_06720
theorem screenB570600Block06656_06720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06656 screenB570600Boundary06720 screenB570600Rows06656_06720 :=
  screenB570600Block06656_06688.append screenB570600Block06688_06720

def screenB570600Rows06720_06784 : List CellEndpoint := screenB570600Rows06720_06752++screenB570600Rows06752_06784
theorem screenB570600Block06720_06784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06720 screenB570600Boundary06784 screenB570600Rows06720_06784 :=
  screenB570600Block06720_06752.append screenB570600Block06752_06784

def screenB570600Rows06656_06784 : List CellEndpoint := screenB570600Rows06656_06720++screenB570600Rows06720_06784
theorem screenB570600Block06656_06784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06656 screenB570600Boundary06784 screenB570600Rows06656_06784 :=
  screenB570600Block06656_06720.append screenB570600Block06720_06784

def screenB570600Rows06784_06848 : List CellEndpoint := screenB570600Rows06784_06816++screenB570600Rows06816_06848
theorem screenB570600Block06784_06848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06784 screenB570600Boundary06848 screenB570600Rows06784_06848 :=
  screenB570600Block06784_06816.append screenB570600Block06816_06848

def screenB570600Rows06848_06912 : List CellEndpoint := screenB570600Rows06848_06880++screenB570600Rows06880_06912
theorem screenB570600Block06848_06912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06848 screenB570600Boundary06912 screenB570600Rows06848_06912 :=
  screenB570600Block06848_06880.append screenB570600Block06880_06912

def screenB570600Rows06784_06912 : List CellEndpoint := screenB570600Rows06784_06848++screenB570600Rows06848_06912
theorem screenB570600Block06784_06912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06784 screenB570600Boundary06912 screenB570600Rows06784_06912 :=
  screenB570600Block06784_06848.append screenB570600Block06848_06912

def screenB570600Rows06656_06912 : List CellEndpoint := screenB570600Rows06656_06784++screenB570600Rows06784_06912
theorem screenB570600Block06656_06912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06656 screenB570600Boundary06912 screenB570600Rows06656_06912 :=
  screenB570600Block06656_06784.append screenB570600Block06784_06912

def screenB570600Rows06912_06976 : List CellEndpoint := screenB570600Rows06912_06944++screenB570600Rows06944_06976
theorem screenB570600Block06912_06976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06912 screenB570600Boundary06976 screenB570600Rows06912_06976 :=
  screenB570600Block06912_06944.append screenB570600Block06944_06976

def screenB570600Rows06976_07040 : List CellEndpoint := screenB570600Rows06976_07008++screenB570600Rows07008_07040
theorem screenB570600Block06976_07040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06976 screenB570600Boundary07040 screenB570600Rows06976_07040 :=
  screenB570600Block06976_07008.append screenB570600Block07008_07040

def screenB570600Rows06912_07040 : List CellEndpoint := screenB570600Rows06912_06976++screenB570600Rows06976_07040
theorem screenB570600Block06912_07040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06912 screenB570600Boundary07040 screenB570600Rows06912_07040 :=
  screenB570600Block06912_06976.append screenB570600Block06976_07040

def screenB570600Rows07040_07104 : List CellEndpoint := screenB570600Rows07040_07072++screenB570600Rows07072_07104
theorem screenB570600Block07040_07104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07040 screenB570600Boundary07104 screenB570600Rows07040_07104 :=
  screenB570600Block07040_07072.append screenB570600Block07072_07104

def screenB570600Rows07104_07168 : List CellEndpoint := screenB570600Rows07104_07136++screenB570600Rows07136_07168
theorem screenB570600Block07104_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07104 screenB570600Boundary07168 screenB570600Rows07104_07168 :=
  screenB570600Block07104_07136.append screenB570600Block07136_07168

def screenB570600Rows07040_07168 : List CellEndpoint := screenB570600Rows07040_07104++screenB570600Rows07104_07168
theorem screenB570600Block07040_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07040 screenB570600Boundary07168 screenB570600Rows07040_07168 :=
  screenB570600Block07040_07104.append screenB570600Block07104_07168

def screenB570600Rows06912_07168 : List CellEndpoint := screenB570600Rows06912_07040++screenB570600Rows07040_07168
theorem screenB570600Block06912_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06912 screenB570600Boundary07168 screenB570600Rows06912_07168 :=
  screenB570600Block06912_07040.append screenB570600Block07040_07168

def screenB570600Rows06656_07168 : List CellEndpoint := screenB570600Rows06656_06912++screenB570600Rows06912_07168
theorem screenB570600Block06656_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06656 screenB570600Boundary07168 screenB570600Rows06656_07168 :=
  screenB570600Block06656_06912.append screenB570600Block06912_07168

def screenB570600Rows06144_07168 : List CellEndpoint := screenB570600Rows06144_06656++screenB570600Rows06656_07168
theorem screenB570600Block06144_07168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary07168 screenB570600Rows06144_07168 :=
  screenB570600Block06144_06656.append screenB570600Block06656_07168

end V8.RealModel.ScreenGrid
