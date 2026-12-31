import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows05120_05152 : List CellEndpoint := [
  ⟨3934726,4191178⟩,
  ⟨3934632,4191090⟩,
  ⟨3934539,4191001⟩,
  ⟨3934445,4190912⟩,
  ⟨3934351,4190824⟩,
  ⟨3934257,4190735⟩,
  ⟨3934164,4190647⟩,
  ⟨3934070,4190558⟩,
  ⟨3933976,4190470⟩,
  ⟨3933882,4190381⟩,
  ⟨3933789,4190293⟩,
  ⟨3933695,4190204⟩,
  ⟨3933601,4190116⟩,
  ⟨3933508,4190028⟩,
  ⟨3933414,4189939⟩,
  ⟨3933321,4189851⟩,
  ⟨3933227,4189762⟩,
  ⟨3933133,4189674⟩,
  ⟨3933040,4189586⟩,
  ⟨3932946,4189497⟩,
  ⟨3932853,4189409⟩,
  ⟨3932759,4189321⟩,
  ⟨3932666,4189233⟩,
  ⟨3932572,4189144⟩,
  ⟨3932479,4189056⟩,
  ⟨3932386,4188968⟩,
  ⟨3932292,4188880⟩,
  ⟨3932199,4188791⟩,
  ⟨3932105,4188703⟩,
  ⟨3932012,4188615⟩,
  ⟨3931919,4188527⟩,
  ⟨3931825,4188439⟩
]

theorem screenA322300Block05120_05152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary05152 screenA322300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5120 screenA322300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05152_05184 : List CellEndpoint := [
  ⟨3931732,4188351⟩,
  ⟨3931639,4188262⟩,
  ⟨3931545,4188174⟩,
  ⟨3931452,4188086⟩,
  ⟨3931359,4187998⟩,
  ⟨3931266,4187910⟩,
  ⟨3931172,4187822⟩,
  ⟨3931079,4187734⟩,
  ⟨3930986,4187646⟩,
  ⟨3930893,4187558⟩,
  ⟨3930800,4187470⟩,
  ⟨3930707,4187382⟩,
  ⟨3930613,4187294⟩,
  ⟨3930520,4187206⟩,
  ⟨3930427,4187118⟩,
  ⟨3930334,4187031⟩,
  ⟨3930241,4186943⟩,
  ⟨3930148,4186855⟩,
  ⟨3930055,4186767⟩,
  ⟨3929962,4186679⟩,
  ⟨3929869,4186591⟩,
  ⟨3929776,4186503⟩,
  ⟨3929683,4186416⟩,
  ⟨3929590,4186328⟩,
  ⟨3929497,4186240⟩,
  ⟨3929404,4186152⟩,
  ⟨3929311,4186065⟩,
  ⟨3929218,4185977⟩,
  ⟨3929126,4185889⟩,
  ⟨3929033,4185802⟩,
  ⟨3928940,4185714⟩,
  ⟨3928847,4185626⟩
]

theorem screenA322300Block05152_05184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05152 screenA322300Boundary05184 screenA322300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5152 screenA322300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05184_05216 : List CellEndpoint := [
  ⟨3928754,4185539⟩,
  ⟨3928661,4185451⟩,
  ⟨3928569,4185363⟩,
  ⟨3928476,4185276⟩,
  ⟨3928383,4185188⟩,
  ⟨3928290,4185101⟩,
  ⟨3928198,4185013⟩,
  ⟨3928105,4184926⟩,
  ⟨3928012,4184838⟩,
  ⟨3927920,4184751⟩,
  ⟨3927827,4184663⟩,
  ⟨3927734,4184576⟩,
  ⟨3927642,4184488⟩,
  ⟨3927549,4184401⟩,
  ⟨3927457,4184313⟩,
  ⟨3927364,4184226⟩,
  ⟨3927271,4184139⟩,
  ⟨3927179,4184051⟩,
  ⟨3927086,4183964⟩,
  ⟨3926994,4183876⟩,
  ⟨3926901,4183789⟩,
  ⟨3926809,4183702⟩,
  ⟨3926716,4183615⟩,
  ⟨3926624,4183527⟩,
  ⟨3926532,4183440⟩,
  ⟨3926439,4183353⟩,
  ⟨3926347,4183265⟩,
  ⟨3926254,4183178⟩,
  ⟨3926162,4183091⟩,
  ⟨3926070,4183004⟩,
  ⟨3925977,4182917⟩,
  ⟨3925885,4182830⟩
]

theorem screenA322300Block05184_05216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05184 screenA322300Boundary05216 screenA322300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5184 screenA322300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05216_05248 : List CellEndpoint := [
  ⟨3925793,4182742⟩,
  ⟨3925700,4182655⟩,
  ⟨3925608,4182568⟩,
  ⟨3925516,4182481⟩,
  ⟨3925424,4182394⟩,
  ⟨3925331,4182307⟩,
  ⟨3925239,4182220⟩,
  ⟨3925147,4182133⟩,
  ⟨3925055,4182046⟩,
  ⟨3924963,4181959⟩,
  ⟨3924871,4181872⟩,
  ⟨3924778,4181785⟩,
  ⟨3924686,4181698⟩,
  ⟨3924594,4181611⟩,
  ⟨3924502,4181524⟩,
  ⟨3924410,4181437⟩,
  ⟨3924318,4181350⟩,
  ⟨3924226,4181263⟩,
  ⟨3924134,4181176⟩,
  ⟨3924042,4181089⟩,
  ⟨3923950,4181003⟩,
  ⟨3923858,4180916⟩,
  ⟨3923766,4180829⟩,
  ⟨3923674,4180742⟩,
  ⟨3923582,4180655⟩,
  ⟨3923490,4180569⟩,
  ⟨3923398,4180482⟩,
  ⟨3923306,4180395⟩,
  ⟨3923215,4180308⟩,
  ⟨3923123,4180222⟩,
  ⟨3923031,4180135⟩,
  ⟨3922939,4180048⟩
]

theorem screenA322300Block05216_05248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05216 screenA322300Boundary05248 screenA322300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5216 screenA322300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05248_05280 : List CellEndpoint := [
  ⟨3922847,4179961⟩,
  ⟨3922755,4179875⟩,
  ⟨3922664,4179788⟩,
  ⟨3922572,4179702⟩,
  ⟨3922480,4179615⟩,
  ⟨3922388,4179528⟩,
  ⟨3922297,4179442⟩,
  ⟨3922205,4179355⟩,
  ⟨3922113,4179269⟩,
  ⟨3922022,4179182⟩,
  ⟨3921930,4179096⟩,
  ⟨3921838,4179009⟩,
  ⟨3921747,4178923⟩,
  ⟨3921655,4178836⟩,
  ⟨3921564,4178750⟩,
  ⟨3921472,4178663⟩,
  ⟨3921381,4178577⟩,
  ⟨3921289,4178490⟩,
  ⟨3921197,4178404⟩,
  ⟨3921106,4178318⟩,
  ⟨3921014,4178231⟩,
  ⟨3920923,4178145⟩,
  ⟨3920832,4178058⟩,
  ⟨3920740,4177972⟩,
  ⟨3920649,4177886⟩,
  ⟨3920557,4177800⟩,
  ⟨3920466,4177713⟩,
  ⟨3920374,4177627⟩,
  ⟨3920283,4177541⟩,
  ⟨3920192,4177454⟩,
  ⟨3920100,4177368⟩,
  ⟨3920009,4177282⟩
]

theorem screenA322300Block05248_05280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05248 screenA322300Boundary05280 screenA322300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5248 screenA322300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05280_05312 : List CellEndpoint := [
  ⟨3919918,4177196⟩,
  ⟨3919826,4177110⟩,
  ⟨3919735,4177024⟩,
  ⟨3919644,4176937⟩,
  ⟨3919553,4176851⟩,
  ⟨3919461,4176765⟩,
  ⟨3919370,4176679⟩,
  ⟨3919279,4176593⟩,
  ⟨3919188,4176507⟩,
  ⟨3919097,4176421⟩,
  ⟨3919005,4176335⟩,
  ⟨3918914,4176249⟩,
  ⟨3918823,4176163⟩,
  ⟨3918732,4176077⟩,
  ⟨3918641,4175991⟩,
  ⟨3918550,4175905⟩,
  ⟨3918459,4175819⟩,
  ⟨3918368,4175733⟩,
  ⟨3918277,4175647⟩,
  ⟨3918186,4175561⟩,
  ⟨3918095,4175475⟩,
  ⟨3918004,4175389⟩,
  ⟨3917913,4175303⟩,
  ⟨3917822,4175217⟩,
  ⟨3917731,4175132⟩,
  ⟨3917640,4175046⟩,
  ⟨3917549,4174960⟩,
  ⟨3917458,4174874⟩,
  ⟨3917367,4174788⟩,
  ⟨3917276,4174703⟩,
  ⟨3917185,4174617⟩,
  ⟨3917095,4174531⟩
]

theorem screenA322300Block05280_05312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05280 screenA322300Boundary05312 screenA322300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5280 screenA322300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05312_05344 : List CellEndpoint := [
  ⟨3917004,4174445⟩,
  ⟨3916913,4174360⟩,
  ⟨3916822,4174274⟩,
  ⟨3916731,4174188⟩,
  ⟨3916641,4174103⟩,
  ⟨3916550,4174017⟩,
  ⟨3916459,4173931⟩,
  ⟨3916368,4173846⟩,
  ⟨3916278,4173760⟩,
  ⟨3916187,4173674⟩,
  ⟨3916096,4173589⟩,
  ⟨3916006,4173503⟩,
  ⟨3915915,4173418⟩,
  ⟨3915825,4173332⟩,
  ⟨3915734,4173247⟩,
  ⟨3915643,4173161⟩,
  ⟨3915553,4173076⟩,
  ⟨3915462,4172990⟩,
  ⟨3915372,4172905⟩,
  ⟨3915281,4172819⟩,
  ⟨3915191,4172734⟩,
  ⟨3915100,4172648⟩,
  ⟨3915010,4172563⟩,
  ⟨3914919,4172478⟩,
  ⟨3914829,4172392⟩,
  ⟨3914738,4172307⟩,
  ⟨3914648,4172221⟩,
  ⟨3914557,4172136⟩,
  ⟨3914467,4172051⟩,
  ⟨3914377,4171965⟩,
  ⟨3914286,4171880⟩,
  ⟨3914196,4171795⟩
]

theorem screenA322300Block05312_05344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05312 screenA322300Boundary05344 screenA322300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5312 screenA322300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05344_05376 : List CellEndpoint := [
  ⟨3914105,4171710⟩,
  ⟨3914015,4171624⟩,
  ⟨3913925,4171539⟩,
  ⟨3913835,4171454⟩,
  ⟨3913744,4171369⟩,
  ⟨3913654,4171283⟩,
  ⟨3913564,4171198⟩,
  ⟨3913474,4171113⟩,
  ⟨3913383,4171028⟩,
  ⟨3913293,4170943⟩,
  ⟨3913203,4170858⟩,
  ⟨3913113,4170773⟩,
  ⟨3913023,4170688⟩,
  ⟨3912932,4170602⟩,
  ⟨3912842,4170517⟩,
  ⟨3912752,4170432⟩,
  ⟨3912662,4170347⟩,
  ⟨3912572,4170262⟩,
  ⟨3912482,4170177⟩,
  ⟨3912392,4170092⟩,
  ⟨3912302,4170007⟩,
  ⟨3912212,4169922⟩,
  ⟨3912122,4169837⟩,
  ⟨3912032,4169752⟩,
  ⟨3911942,4169667⟩,
  ⟨3911852,4169583⟩,
  ⟨3911762,4169498⟩,
  ⟨3911672,4169413⟩,
  ⟨3911582,4169328⟩,
  ⟨3911492,4169243⟩,
  ⟨3911402,4169158⟩,
  ⟨3911312,4169073⟩
]

theorem screenA322300Block05344_05376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05344 screenA322300Boundary05376 screenA322300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5344 screenA322300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05376_05408 : List CellEndpoint := [
  ⟨3911223,4168989⟩,
  ⟨3911133,4168904⟩,
  ⟨3911043,4168819⟩,
  ⟨3910953,4168734⟩,
  ⟨3910863,4168650⟩,
  ⟨3910773,4168565⟩,
  ⟨3910684,4168480⟩,
  ⟨3910594,4168395⟩,
  ⟨3910504,4168311⟩,
  ⟨3910414,4168226⟩,
  ⟨3910325,4168141⟩,
  ⟨3910235,4168057⟩,
  ⟨3910145,4167972⟩,
  ⟨3910056,4167887⟩,
  ⟨3909966,4167803⟩,
  ⟨3909876,4167718⟩,
  ⟨3909787,4167634⟩,
  ⟨3909697,4167549⟩,
  ⟨3909607,4167464⟩,
  ⟨3909518,4167380⟩,
  ⟨3909428,4167295⟩,
  ⟨3909339,4167211⟩,
  ⟨3909249,4167126⟩,
  ⟨3909160,4167042⟩,
  ⟨3909070,4166957⟩,
  ⟨3908981,4166873⟩,
  ⟨3908891,4166789⟩,
  ⟨3908802,4166704⟩,
  ⟨3908712,4166620⟩,
  ⟨3908623,4166535⟩,
  ⟨3908533,4166451⟩,
  ⟨3908444,4166367⟩
]

theorem screenA322300Block05376_05408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05376 screenA322300Boundary05408 screenA322300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5376 screenA322300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05408_05440 : List CellEndpoint := [
  ⟨3908355,4166282⟩,
  ⟨3908265,4166198⟩,
  ⟨3908176,4166114⟩,
  ⟨3908087,4166029⟩,
  ⟨3907997,4165945⟩,
  ⟨3907908,4165861⟩,
  ⟨3907819,4165776⟩,
  ⟨3907729,4165692⟩,
  ⟨3907640,4165608⟩,
  ⟨3907551,4165524⟩,
  ⟨3907461,4165439⟩,
  ⟨3907372,4165355⟩,
  ⟨3907283,4165271⟩,
  ⟨3907194,4165187⟩,
  ⟨3907105,4165103⟩,
  ⟨3907015,4165019⟩,
  ⟨3906926,4164934⟩,
  ⟨3906837,4164850⟩,
  ⟨3906748,4164766⟩,
  ⟨3906659,4164682⟩,
  ⟨3906570,4164598⟩,
  ⟨3906481,4164514⟩,
  ⟨3906392,4164430⟩,
  ⟨3906303,4164346⟩,
  ⟨3906214,4164262⟩,
  ⟨3906125,4164178⟩,
  ⟨3906036,4164094⟩,
  ⟨3905947,4164010⟩,
  ⟨3905858,4163926⟩,
  ⟨3905769,4163842⟩,
  ⟨3905680,4163758⟩,
  ⟨3905591,4163674⟩
]

theorem screenA322300Block05408_05440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05408 screenA322300Boundary05440 screenA322300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5408 screenA322300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05440_05472 : List CellEndpoint := [
  ⟨3905502,4163590⟩,
  ⟨3905413,4163506⟩,
  ⟨3905324,4163422⟩,
  ⟨3905235,4163338⟩,
  ⟨3905146,4163255⟩,
  ⟨3905057,4163171⟩,
  ⟨3904969,4163087⟩,
  ⟨3904880,4163003⟩,
  ⟨3904791,4162919⟩,
  ⟨3904702,4162836⟩,
  ⟨3904613,4162752⟩,
  ⟨3904525,4162668⟩,
  ⟨3904436,4162584⟩,
  ⟨3904347,4162501⟩,
  ⟨3904258,4162417⟩,
  ⟨3904170,4162333⟩,
  ⟨3904081,4162249⟩,
  ⟨3903992,4162166⟩,
  ⟨3903904,4162082⟩,
  ⟨3903815,4161998⟩,
  ⟨3903726,4161915⟩,
  ⟨3903638,4161831⟩,
  ⟨3903549,4161748⟩,
  ⟨3903460,4161664⟩,
  ⟨3903372,4161580⟩,
  ⟨3903283,4161497⟩,
  ⟨3903195,4161413⟩,
  ⟨3903106,4161330⟩,
  ⟨3903018,4161246⟩,
  ⟨3902929,4161163⟩,
  ⟨3902841,4161079⟩,
  ⟨3902752,4160996⟩
]

theorem screenA322300Block05440_05472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05440 screenA322300Boundary05472 screenA322300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5440 screenA322300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05472_05504 : List CellEndpoint := [
  ⟨3902664,4160912⟩,
  ⟨3902575,4160829⟩,
  ⟨3902487,4160745⟩,
  ⟨3902398,4160662⟩,
  ⟨3902310,4160579⟩,
  ⟨3902222,4160495⟩,
  ⟨3902133,4160412⟩,
  ⟨3902045,4160328⟩,
  ⟨3901957,4160245⟩,
  ⟨3901868,4160162⟩,
  ⟨3901780,4160078⟩,
  ⟨3901692,4159995⟩,
  ⟨3901603,4159912⟩,
  ⟨3901515,4159828⟩,
  ⟨3901427,4159745⟩,
  ⟨3901338,4159662⟩,
  ⟨3901250,4159579⟩,
  ⟨3901162,4159495⟩,
  ⟨3901074,4159412⟩,
  ⟨3900986,4159329⟩,
  ⟨3900897,4159246⟩,
  ⟨3900809,4159163⟩,
  ⟨3900721,4159079⟩,
  ⟨3900633,4158996⟩,
  ⟨3900545,4158913⟩,
  ⟨3900457,4158830⟩,
  ⟨3900369,4158747⟩,
  ⟨3900281,4158664⟩,
  ⟨3900192,4158581⟩,
  ⟨3900104,4158498⟩,
  ⟨3900016,4158415⟩,
  ⟨3899928,4158332⟩
]

theorem screenA322300Block05472_05504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05472 screenA322300Boundary05504 screenA322300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5472 screenA322300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05504_05536 : List CellEndpoint := [
  ⟨3899840,4158249⟩,
  ⟨3899752,4158166⟩,
  ⟨3899664,4158083⟩,
  ⟨3899576,4158000⟩,
  ⟨3899488,4157917⟩,
  ⟨3899400,4157834⟩,
  ⟨3899313,4157751⟩,
  ⟨3899225,4157668⟩,
  ⟨3899137,4157585⟩,
  ⟨3899049,4157502⟩,
  ⟨3898961,4157419⟩,
  ⟨3898873,4157336⟩,
  ⟨3898785,4157253⟩,
  ⟨3898697,4157170⟩,
  ⟨3898610,4157088⟩,
  ⟨3898522,4157005⟩,
  ⟨3898434,4156922⟩,
  ⟨3898346,4156839⟩,
  ⟨3898259,4156756⟩,
  ⟨3898171,4156674⟩,
  ⟨3898083,4156591⟩,
  ⟨3897995,4156508⟩,
  ⟨3897908,4156425⟩,
  ⟨3897820,4156343⟩,
  ⟨3897732,4156260⟩,
  ⟨3897645,4156177⟩,
  ⟨3897557,4156094⟩,
  ⟨3897469,4156012⟩,
  ⟨3897382,4155929⟩,
  ⟨3897294,4155847⟩,
  ⟨3897207,4155764⟩,
  ⟨3897119,4155681⟩
]

theorem screenA322300Block05504_05536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05504 screenA322300Boundary05536 screenA322300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5504 screenA322300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05536_05568 : List CellEndpoint := [
  ⟨3897031,4155599⟩,
  ⟨3896944,4155516⟩,
  ⟨3896856,4155434⟩,
  ⟨3896769,4155351⟩,
  ⟨3896681,4155268⟩,
  ⟨3896594,4155186⟩,
  ⟨3896506,4155103⟩,
  ⟨3896419,4155021⟩,
  ⟨3896331,4154938⟩,
  ⟨3896244,4154856⟩,
  ⟨3896157,4154773⟩,
  ⟨3896069,4154691⟩,
  ⟨3895982,4154609⟩,
  ⟨3895894,4154526⟩,
  ⟨3895807,4154444⟩,
  ⟨3895720,4154361⟩,
  ⟨3895632,4154279⟩,
  ⟨3895545,4154197⟩,
  ⟨3895458,4154114⟩,
  ⟨3895370,4154032⟩,
  ⟨3895283,4153950⟩,
  ⟨3895196,4153867⟩,
  ⟨3895109,4153785⟩,
  ⟨3895021,4153703⟩,
  ⟨3894934,4153620⟩,
  ⟨3894847,4153538⟩,
  ⟨3894760,4153456⟩,
  ⟨3894673,4153374⟩,
  ⟨3894585,4153291⟩,
  ⟨3894498,4153209⟩,
  ⟨3894411,4153127⟩,
  ⟨3894324,4153045⟩
]

theorem screenA322300Block05536_05568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05536 screenA322300Boundary05568 screenA322300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5536 screenA322300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05568_05600 : List CellEndpoint := [
  ⟨3894237,4152963⟩,
  ⟨3894150,4152880⟩,
  ⟨3894063,4152798⟩,
  ⟨3893976,4152716⟩,
  ⟨3893888,4152634⟩,
  ⟨3893801,4152552⟩,
  ⟨3893714,4152470⟩,
  ⟨3893627,4152388⟩,
  ⟨3893540,4152306⟩,
  ⟨3893453,4152224⟩,
  ⟨3893366,4152142⟩,
  ⟨3893279,4152060⟩,
  ⟨3893193,4151978⟩,
  ⟨3893106,4151896⟩,
  ⟨3893019,4151814⟩,
  ⟨3892932,4151732⟩,
  ⟨3892845,4151650⟩,
  ⟨3892758,4151568⟩,
  ⟨3892671,4151486⟩,
  ⟨3892584,4151404⟩,
  ⟨3892497,4151322⟩,
  ⟨3892411,4151240⟩,
  ⟨3892324,4151158⟩,
  ⟨3892237,4151076⟩,
  ⟨3892150,4150994⟩,
  ⟨3892063,4150913⟩,
  ⟨3891977,4150831⟩,
  ⟨3891890,4150749⟩,
  ⟨3891803,4150667⟩,
  ⟨3891716,4150585⟩,
  ⟨3891630,4150504⟩,
  ⟨3891543,4150422⟩
]

theorem screenA322300Block05568_05600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05568 screenA322300Boundary05600 screenA322300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5568 screenA322300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05600_05632 : List CellEndpoint := [
  ⟨3891456,4150340⟩,
  ⟨3891370,4150258⟩,
  ⟨3891283,4150177⟩,
  ⟨3891196,4150095⟩,
  ⟨3891110,4150013⟩,
  ⟨3891023,4149932⟩,
  ⟨3890937,4149850⟩,
  ⟨3890850,4149768⟩,
  ⟨3890763,4149687⟩,
  ⟨3890677,4149605⟩,
  ⟨3890590,4149523⟩,
  ⟨3890504,4149442⟩,
  ⟨3890417,4149360⟩,
  ⟨3890331,4149279⟩,
  ⟨3890244,4149197⟩,
  ⟨3890158,4149115⟩,
  ⟨3890071,4149034⟩,
  ⟨3889985,4148952⟩,
  ⟨3889899,4148871⟩,
  ⟨3889812,4148789⟩,
  ⟨3889726,4148708⟩,
  ⟨3889639,4148626⟩,
  ⟨3889553,4148545⟩,
  ⟨3889467,4148463⟩,
  ⟨3889380,4148382⟩,
  ⟨3889294,4148301⟩,
  ⟨3889208,4148219⟩,
  ⟨3889121,4148138⟩,
  ⟨3889035,4148056⟩,
  ⟨3888949,4147975⟩,
  ⟨3888862,4147894⟩,
  ⟨3888776,4147812⟩
]

theorem screenA322300Block05600_05632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05600 screenA322300Boundary05632 screenA322300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5600 screenA322300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05120_05184 : List CellEndpoint := screenA322300Rows05120_05152++screenA322300Rows05152_05184
theorem screenA322300Block05120_05184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary05184 screenA322300Rows05120_05184 :=
  screenA322300Block05120_05152.append screenA322300Block05152_05184

def screenA322300Rows05184_05248 : List CellEndpoint := screenA322300Rows05184_05216++screenA322300Rows05216_05248
theorem screenA322300Block05184_05248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05184 screenA322300Boundary05248 screenA322300Rows05184_05248 :=
  screenA322300Block05184_05216.append screenA322300Block05216_05248

def screenA322300Rows05120_05248 : List CellEndpoint := screenA322300Rows05120_05184++screenA322300Rows05184_05248
theorem screenA322300Block05120_05248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary05248 screenA322300Rows05120_05248 :=
  screenA322300Block05120_05184.append screenA322300Block05184_05248

def screenA322300Rows05248_05312 : List CellEndpoint := screenA322300Rows05248_05280++screenA322300Rows05280_05312
theorem screenA322300Block05248_05312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05248 screenA322300Boundary05312 screenA322300Rows05248_05312 :=
  screenA322300Block05248_05280.append screenA322300Block05280_05312

def screenA322300Rows05312_05376 : List CellEndpoint := screenA322300Rows05312_05344++screenA322300Rows05344_05376
theorem screenA322300Block05312_05376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05312 screenA322300Boundary05376 screenA322300Rows05312_05376 :=
  screenA322300Block05312_05344.append screenA322300Block05344_05376

def screenA322300Rows05248_05376 : List CellEndpoint := screenA322300Rows05248_05312++screenA322300Rows05312_05376
theorem screenA322300Block05248_05376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05248 screenA322300Boundary05376 screenA322300Rows05248_05376 :=
  screenA322300Block05248_05312.append screenA322300Block05312_05376

def screenA322300Rows05120_05376 : List CellEndpoint := screenA322300Rows05120_05248++screenA322300Rows05248_05376
theorem screenA322300Block05120_05376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary05376 screenA322300Rows05120_05376 :=
  screenA322300Block05120_05248.append screenA322300Block05248_05376

def screenA322300Rows05376_05440 : List CellEndpoint := screenA322300Rows05376_05408++screenA322300Rows05408_05440
theorem screenA322300Block05376_05440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05376 screenA322300Boundary05440 screenA322300Rows05376_05440 :=
  screenA322300Block05376_05408.append screenA322300Block05408_05440

def screenA322300Rows05440_05504 : List CellEndpoint := screenA322300Rows05440_05472++screenA322300Rows05472_05504
theorem screenA322300Block05440_05504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05440 screenA322300Boundary05504 screenA322300Rows05440_05504 :=
  screenA322300Block05440_05472.append screenA322300Block05472_05504

def screenA322300Rows05376_05504 : List CellEndpoint := screenA322300Rows05376_05440++screenA322300Rows05440_05504
theorem screenA322300Block05376_05504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05376 screenA322300Boundary05504 screenA322300Rows05376_05504 :=
  screenA322300Block05376_05440.append screenA322300Block05440_05504

def screenA322300Rows05504_05568 : List CellEndpoint := screenA322300Rows05504_05536++screenA322300Rows05536_05568
theorem screenA322300Block05504_05568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05504 screenA322300Boundary05568 screenA322300Rows05504_05568 :=
  screenA322300Block05504_05536.append screenA322300Block05536_05568

def screenA322300Rows05568_05632 : List CellEndpoint := screenA322300Rows05568_05600++screenA322300Rows05600_05632
theorem screenA322300Block05568_05632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05568 screenA322300Boundary05632 screenA322300Rows05568_05632 :=
  screenA322300Block05568_05600.append screenA322300Block05600_05632

def screenA322300Rows05504_05632 : List CellEndpoint := screenA322300Rows05504_05568++screenA322300Rows05568_05632
theorem screenA322300Block05504_05632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05504 screenA322300Boundary05632 screenA322300Rows05504_05632 :=
  screenA322300Block05504_05568.append screenA322300Block05568_05632

def screenA322300Rows05376_05632 : List CellEndpoint := screenA322300Rows05376_05504++screenA322300Rows05504_05632
theorem screenA322300Block05376_05632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05376 screenA322300Boundary05632 screenA322300Rows05376_05632 :=
  screenA322300Block05376_05504.append screenA322300Block05504_05632

def screenA322300Rows05120_05632 : List CellEndpoint := screenA322300Rows05120_05376++screenA322300Rows05376_05632
theorem screenA322300Block05120_05632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary05632 screenA322300Rows05120_05632 :=
  screenA322300Block05120_05376.append screenA322300Block05376_05632

end V8.RealModel.ScreenGrid
