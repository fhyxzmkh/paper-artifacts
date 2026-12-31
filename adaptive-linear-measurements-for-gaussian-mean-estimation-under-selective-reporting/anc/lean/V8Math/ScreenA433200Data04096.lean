import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows04096_04128 : List CellEndpoint := [
  ⟨4114278,4361119⟩,
  ⟨4114165,4361013⟩,
  ⟨4114053,4360906⟩,
  ⟨4113940,4360799⟩,
  ⟨4113827,4360692⟩,
  ⟨4113715,4360586⟩,
  ⟨4113602,4360479⟩,
  ⟨4113490,4360372⟩,
  ⟨4113378,4360266⟩,
  ⟨4113265,4360159⟩,
  ⟨4113153,4360052⟩,
  ⟨4113040,4359946⟩,
  ⟨4112928,4359839⟩,
  ⟨4112816,4359733⟩,
  ⟨4112703,4359626⟩,
  ⟨4112591,4359520⟩,
  ⟨4112479,4359413⟩,
  ⟨4112367,4359307⟩,
  ⟨4112255,4359200⟩,
  ⟨4112142,4359094⟩,
  ⟨4112030,4358988⟩,
  ⟨4111918,4358881⟩,
  ⟨4111806,4358775⟩,
  ⟨4111694,4358669⟩,
  ⟨4111582,4358563⟩,
  ⟨4111470,4358456⟩,
  ⟨4111358,4358350⟩,
  ⟨4111246,4358244⟩,
  ⟨4111134,4358138⟩,
  ⟨4111022,4358032⟩,
  ⟨4110910,4357925⟩,
  ⟨4110798,4357819⟩
]

theorem screenA433200Block04096_04128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary04128 screenA433200Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4096 screenA433200Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04128_04160 : List CellEndpoint := [
  ⟨4110686,4357713⟩,
  ⟨4110575,4357607⟩,
  ⟨4110463,4357501⟩,
  ⟨4110351,4357395⟩,
  ⟨4110239,4357289⟩,
  ⟨4110128,4357183⟩,
  ⟨4110016,4357077⟩,
  ⟨4109904,4356971⟩,
  ⟨4109793,4356865⟩,
  ⟨4109681,4356760⟩,
  ⟨4109569,4356654⟩,
  ⟨4109458,4356548⟩,
  ⟨4109346,4356442⟩,
  ⟨4109235,4356336⟩,
  ⟨4109123,4356230⟩,
  ⟨4109012,4356125⟩,
  ⟨4108900,4356019⟩,
  ⟨4108789,4355913⟩,
  ⟨4108677,4355808⟩,
  ⟨4108566,4355702⟩,
  ⟨4108455,4355596⟩,
  ⟨4108343,4355491⟩,
  ⟨4108232,4355385⟩,
  ⟨4108121,4355280⟩,
  ⟨4108009,4355174⟩,
  ⟨4107898,4355069⟩,
  ⟨4107787,4354963⟩,
  ⟨4107676,4354858⟩,
  ⟨4107565,4354752⟩,
  ⟨4107453,4354647⟩,
  ⟨4107342,4354542⟩,
  ⟨4107231,4354436⟩
]

theorem screenA433200Block04128_04160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04128 screenA433200Boundary04160 screenA433200Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4128 screenA433200Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04160_04192 : List CellEndpoint := [
  ⟨4107120,4354331⟩,
  ⟨4107009,4354226⟩,
  ⟨4106898,4354120⟩,
  ⟨4106787,4354015⟩,
  ⟨4106676,4353910⟩,
  ⟨4106565,4353804⟩,
  ⟨4106454,4353699⟩,
  ⟨4106343,4353594⟩,
  ⟨4106232,4353489⟩,
  ⟨4106121,4353384⟩,
  ⟨4106011,4353279⟩,
  ⟨4105900,4353174⟩,
  ⟨4105789,4353069⟩,
  ⟨4105678,4352964⟩,
  ⟨4105568,4352858⟩,
  ⟨4105457,4352753⟩,
  ⟨4105346,4352649⟩,
  ⟨4105235,4352544⟩,
  ⟨4105125,4352439⟩,
  ⟨4105014,4352334⟩,
  ⟨4104904,4352229⟩,
  ⟨4104793,4352124⟩,
  ⟨4104682,4352019⟩,
  ⟨4104572,4351914⟩,
  ⟨4104461,4351810⟩,
  ⟨4104351,4351705⟩,
  ⟨4104240,4351600⟩,
  ⟨4104130,4351495⟩,
  ⟨4104020,4351391⟩,
  ⟨4103909,4351286⟩,
  ⟨4103799,4351181⟩,
  ⟨4103689,4351077⟩
]

theorem screenA433200Block04160_04192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04160 screenA433200Boundary04192 screenA433200Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4160 screenA433200Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04192_04224 : List CellEndpoint := [
  ⟨4103578,4350972⟩,
  ⟨4103468,4350867⟩,
  ⟨4103358,4350763⟩,
  ⟨4103247,4350658⟩,
  ⟨4103137,4350554⟩,
  ⟨4103027,4350449⟩,
  ⟨4102917,4350345⟩,
  ⟨4102807,4350240⟩,
  ⟨4102697,4350136⟩,
  ⟨4102586,4350032⟩,
  ⟨4102476,4349927⟩,
  ⟨4102366,4349823⟩,
  ⟨4102256,4349718⟩,
  ⟨4102146,4349614⟩,
  ⟨4102036,4349510⟩,
  ⟨4101926,4349406⟩,
  ⟨4101816,4349301⟩,
  ⟨4101707,4349197⟩,
  ⟨4101597,4349093⟩,
  ⟨4101487,4348989⟩,
  ⟨4101377,4348885⟩,
  ⟨4101267,4348780⟩,
  ⟨4101157,4348676⟩,
  ⟨4101048,4348572⟩,
  ⟨4100938,4348468⟩,
  ⟨4100828,4348364⟩,
  ⟨4100718,4348260⟩,
  ⟨4100609,4348156⟩,
  ⟨4100499,4348052⟩,
  ⟨4100389,4347948⟩,
  ⟨4100280,4347844⟩,
  ⟨4100170,4347740⟩
]

theorem screenA433200Block04192_04224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04192 screenA433200Boundary04224 screenA433200Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4192 screenA433200Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04224_04256 : List CellEndpoint := [
  ⟨4100061,4347636⟩,
  ⟨4099951,4347533⟩,
  ⟨4099842,4347429⟩,
  ⟨4099732,4347325⟩,
  ⟨4099623,4347221⟩,
  ⟨4099513,4347117⟩,
  ⟨4099404,4347014⟩,
  ⟨4099294,4346910⟩,
  ⟨4099185,4346806⟩,
  ⟨4099076,4346702⟩,
  ⟨4098966,4346599⟩,
  ⟨4098857,4346495⟩,
  ⟨4098748,4346391⟩,
  ⟨4098638,4346288⟩,
  ⟨4098529,4346184⟩,
  ⟨4098420,4346081⟩,
  ⟨4098311,4345977⟩,
  ⟨4098202,4345874⟩,
  ⟨4098092,4345770⟩,
  ⟨4097983,4345667⟩,
  ⟨4097874,4345563⟩,
  ⟨4097765,4345460⟩,
  ⟨4097656,4345356⟩,
  ⟨4097547,4345253⟩,
  ⟨4097438,4345150⟩,
  ⟨4097329,4345046⟩,
  ⟨4097220,4344943⟩,
  ⟨4097111,4344840⟩,
  ⟨4097002,4344737⟩,
  ⟨4096893,4344633⟩,
  ⟨4096784,4344530⟩,
  ⟨4096676,4344427⟩
]

theorem screenA433200Block04224_04256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04224 screenA433200Boundary04256 screenA433200Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4224 screenA433200Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04256_04288 : List CellEndpoint := [
  ⟨4096567,4344324⟩,
  ⟨4096458,4344220⟩,
  ⟨4096349,4344117⟩,
  ⟨4096240,4344014⟩,
  ⟨4096132,4343911⟩,
  ⟨4096023,4343808⟩,
  ⟨4095914,4343705⟩,
  ⟨4095806,4343602⟩,
  ⟨4095697,4343499⟩,
  ⟨4095588,4343396⟩,
  ⟨4095480,4343293⟩,
  ⟨4095371,4343190⟩,
  ⟨4095263,4343087⟩,
  ⟨4095154,4342984⟩,
  ⟨4095046,4342881⟩,
  ⟨4094937,4342779⟩,
  ⟨4094829,4342676⟩,
  ⟨4094720,4342573⟩,
  ⟨4094612,4342470⟩,
  ⟨4094503,4342367⟩,
  ⟨4094395,4342265⟩,
  ⟨4094287,4342162⟩,
  ⟨4094178,4342059⟩,
  ⟨4094070,4341957⟩,
  ⟨4093962,4341854⟩,
  ⟨4093854,4341751⟩,
  ⟨4093745,4341649⟩,
  ⟨4093637,4341546⟩,
  ⟨4093529,4341443⟩,
  ⟨4093421,4341341⟩,
  ⟨4093313,4341238⟩,
  ⟨4093205,4341136⟩
]

theorem screenA433200Block04256_04288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04256 screenA433200Boundary04288 screenA433200Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4256 screenA433200Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04288_04320 : List CellEndpoint := [
  ⟨4093096,4341033⟩,
  ⟨4092988,4340931⟩,
  ⟨4092880,4340829⟩,
  ⟨4092772,4340726⟩,
  ⟨4092664,4340624⟩,
  ⟨4092556,4340521⟩,
  ⟨4092448,4340419⟩,
  ⟨4092340,4340317⟩,
  ⟨4092233,4340214⟩,
  ⟨4092125,4340112⟩,
  ⟨4092017,4340010⟩,
  ⟨4091909,4339908⟩,
  ⟨4091801,4339805⟩,
  ⟨4091693,4339703⟩,
  ⟨4091586,4339601⟩,
  ⟨4091478,4339499⟩,
  ⟨4091370,4339397⟩,
  ⟨4091262,4339295⟩,
  ⟨4091155,4339192⟩,
  ⟨4091047,4339090⟩,
  ⟨4090939,4338988⟩,
  ⟨4090832,4338886⟩,
  ⟨4090724,4338784⟩,
  ⟨4090616,4338682⟩,
  ⟨4090509,4338580⟩,
  ⟨4090401,4338478⟩,
  ⟨4090294,4338376⟩,
  ⟨4090186,4338275⟩,
  ⟨4090079,4338173⟩,
  ⟨4089971,4338071⟩,
  ⟨4089864,4337969⟩,
  ⟨4089757,4337867⟩
]

theorem screenA433200Block04288_04320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04288 screenA433200Boundary04320 screenA433200Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4288 screenA433200Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04320_04352 : List CellEndpoint := [
  ⟨4089649,4337765⟩,
  ⟨4089542,4337664⟩,
  ⟨4089435,4337562⟩,
  ⟨4089327,4337460⟩,
  ⟨4089220,4337358⟩,
  ⟨4089113,4337257⟩,
  ⟨4089006,4337155⟩,
  ⟨4088898,4337053⟩,
  ⟨4088791,4336952⟩,
  ⟨4088684,4336850⟩,
  ⟨4088577,4336749⟩,
  ⟨4088470,4336647⟩,
  ⟨4088363,4336546⟩,
  ⟨4088255,4336444⟩,
  ⟨4088148,4336343⟩,
  ⟨4088041,4336241⟩,
  ⟨4087934,4336140⟩,
  ⟨4087827,4336038⟩,
  ⟨4087720,4335937⟩,
  ⟨4087613,4335835⟩,
  ⟨4087506,4335734⟩,
  ⟨4087400,4335633⟩,
  ⟨4087293,4335531⟩,
  ⟨4087186,4335430⟩,
  ⟨4087079,4335329⟩,
  ⟨4086972,4335227⟩,
  ⟨4086865,4335126⟩,
  ⟨4086759,4335025⟩,
  ⟨4086652,4334924⟩,
  ⟨4086545,4334823⟩,
  ⟨4086438,4334721⟩,
  ⟨4086332,4334620⟩
]

theorem screenA433200Block04320_04352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04320 screenA433200Boundary04352 screenA433200Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4320 screenA433200Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04352_04384 : List CellEndpoint := [
  ⟨4086225,4334519⟩,
  ⟨4086118,4334418⟩,
  ⟨4086012,4334317⟩,
  ⟨4085905,4334216⟩,
  ⟨4085798,4334115⟩,
  ⟨4085692,4334014⟩,
  ⟨4085585,4333913⟩,
  ⟨4085479,4333812⟩,
  ⟨4085372,4333711⟩,
  ⟨4085266,4333610⟩,
  ⟨4085159,4333509⟩,
  ⟨4085053,4333408⟩,
  ⟨4084947,4333308⟩,
  ⟨4084840,4333207⟩,
  ⟨4084734,4333106⟩,
  ⟨4084628,4333005⟩,
  ⟨4084521,4332904⟩,
  ⟨4084415,4332804⟩,
  ⟨4084309,4332703⟩,
  ⟨4084202,4332602⟩,
  ⟨4084096,4332501⟩,
  ⟨4083990,4332401⟩,
  ⟨4083884,4332300⟩,
  ⟨4083778,4332199⟩,
  ⟨4083671,4332099⟩,
  ⟨4083565,4331998⟩,
  ⟨4083459,4331898⟩,
  ⟨4083353,4331797⟩,
  ⟨4083247,4331697⟩,
  ⟨4083141,4331596⟩,
  ⟨4083035,4331496⟩,
  ⟨4082929,4331395⟩
]

theorem screenA433200Block04352_04384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04352 screenA433200Boundary04384 screenA433200Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4352 screenA433200Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04384_04416 : List CellEndpoint := [
  ⟨4082823,4331295⟩,
  ⟨4082717,4331194⟩,
  ⟨4082611,4331094⟩,
  ⟨4082505,4330993⟩,
  ⟨4082399,4330893⟩,
  ⟨4082294,4330793⟩,
  ⟨4082188,4330692⟩,
  ⟨4082082,4330592⟩,
  ⟨4081976,4330492⟩,
  ⟨4081870,4330392⟩,
  ⟨4081765,4330291⟩,
  ⟨4081659,4330191⟩,
  ⟨4081553,4330091⟩,
  ⟨4081447,4329991⟩,
  ⟨4081342,4329891⟩,
  ⟨4081236,4329791⟩,
  ⟨4081130,4329690⟩,
  ⟨4081025,4329590⟩,
  ⟨4080919,4329490⟩,
  ⟨4080814,4329390⟩,
  ⟨4080708,4329290⟩,
  ⟨4080603,4329190⟩,
  ⟨4080497,4329090⟩,
  ⟨4080392,4328990⟩,
  ⟨4080286,4328890⟩,
  ⟨4080181,4328790⟩,
  ⟨4080075,4328690⟩,
  ⟨4079970,4328591⟩,
  ⟨4079865,4328491⟩,
  ⟨4079759,4328391⟩,
  ⟨4079654,4328291⟩,
  ⟨4079549,4328191⟩
]

theorem screenA433200Block04384_04416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04384 screenA433200Boundary04416 screenA433200Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4384 screenA433200Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04416_04448 : List CellEndpoint := [
  ⟨4079443,4328091⟩,
  ⟨4079338,4327992⟩,
  ⟨4079233,4327892⟩,
  ⟨4079128,4327792⟩,
  ⟨4079022,4327692⟩,
  ⟨4078917,4327593⟩,
  ⟨4078812,4327493⟩,
  ⟨4078707,4327394⟩,
  ⟨4078602,4327294⟩,
  ⟨4078497,4327194⟩,
  ⟨4078392,4327095⟩,
  ⟨4078287,4326995⟩,
  ⟨4078182,4326896⟩,
  ⟨4078077,4326796⟩,
  ⟨4077972,4326697⟩,
  ⟨4077867,4326597⟩,
  ⟨4077762,4326498⟩,
  ⟨4077657,4326398⟩,
  ⟨4077552,4326299⟩,
  ⟨4077447,4326199⟩,
  ⟨4077342,4326100⟩,
  ⟨4077237,4326001⟩,
  ⟨4077133,4325901⟩,
  ⟨4077028,4325802⟩,
  ⟨4076923,4325703⟩,
  ⟨4076818,4325603⟩,
  ⟨4076714,4325504⟩,
  ⟨4076609,4325405⟩,
  ⟨4076504,4325306⟩,
  ⟨4076399,4325207⟩,
  ⟨4076295,4325107⟩,
  ⟨4076190,4325008⟩
]

theorem screenA433200Block04416_04448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04416 screenA433200Boundary04448 screenA433200Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4416 screenA433200Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04448_04480 : List CellEndpoint := [
  ⟨4076086,4324909⟩,
  ⟨4075981,4324810⟩,
  ⟨4075876,4324711⟩,
  ⟨4075772,4324612⟩,
  ⟨4075667,4324513⟩,
  ⟨4075563,4324414⟩,
  ⟨4075458,4324315⟩,
  ⟨4075354,4324216⟩,
  ⟨4075250,4324117⟩,
  ⟨4075145,4324018⟩,
  ⟨4075041,4323919⟩,
  ⟨4074936,4323820⟩,
  ⟨4074832,4323721⟩,
  ⟨4074728,4323622⟩,
  ⟨4074623,4323523⟩,
  ⟨4074519,4323425⟩,
  ⟨4074415,4323326⟩,
  ⟨4074311,4323227⟩,
  ⟨4074206,4323128⟩,
  ⟨4074102,4323029⟩,
  ⟨4073998,4322931⟩,
  ⟨4073894,4322832⟩,
  ⟨4073790,4322733⟩,
  ⟨4073686,4322635⟩,
  ⟨4073581,4322536⟩,
  ⟨4073477,4322437⟩,
  ⟨4073373,4322339⟩,
  ⟨4073269,4322240⟩,
  ⟨4073165,4322142⟩,
  ⟨4073061,4322043⟩,
  ⟨4072957,4321945⟩,
  ⟨4072853,4321846⟩
]

theorem screenA433200Block04448_04480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04448 screenA433200Boundary04480 screenA433200Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4448 screenA433200Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04480_04512 : List CellEndpoint := [
  ⟨4072749,4321748⟩,
  ⟨4072645,4321649⟩,
  ⟨4072542,4321551⟩,
  ⟨4072438,4321452⟩,
  ⟨4072334,4321354⟩,
  ⟨4072230,4321255⟩,
  ⟨4072126,4321157⟩,
  ⟨4072022,4321059⟩,
  ⟨4071919,4320960⟩,
  ⟨4071815,4320862⟩,
  ⟨4071711,4320764⟩,
  ⟨4071608,4320665⟩,
  ⟨4071504,4320567⟩,
  ⟨4071400,4320469⟩,
  ⟨4071297,4320371⟩,
  ⟨4071193,4320273⟩,
  ⟨4071089,4320174⟩,
  ⟨4070986,4320076⟩,
  ⟨4070882,4319978⟩,
  ⟨4070779,4319880⟩,
  ⟨4070675,4319782⟩,
  ⟨4070572,4319684⟩,
  ⟨4070468,4319586⟩,
  ⟨4070365,4319488⟩,
  ⟨4070261,4319390⟩,
  ⟨4070158,4319292⟩,
  ⟨4070054,4319194⟩,
  ⟨4069951,4319096⟩,
  ⟨4069848,4318998⟩,
  ⟨4069744,4318900⟩,
  ⟨4069641,4318802⟩,
  ⟨4069538,4318704⟩
]

theorem screenA433200Block04480_04512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04480 screenA433200Boundary04512 screenA433200Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4480 screenA433200Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04512_04544 : List CellEndpoint := [
  ⟨4069434,4318606⟩,
  ⟨4069331,4318509⟩,
  ⟨4069228,4318411⟩,
  ⟨4069125,4318313⟩,
  ⟨4069022,4318215⟩,
  ⟨4068918,4318117⟩,
  ⟨4068815,4318020⟩,
  ⟨4068712,4317922⟩,
  ⟨4068609,4317824⟩,
  ⟨4068506,4317727⟩,
  ⟨4068403,4317629⟩,
  ⟨4068300,4317531⟩,
  ⟨4068197,4317434⟩,
  ⟨4068094,4317336⟩,
  ⟨4067991,4317238⟩,
  ⟨4067888,4317141⟩,
  ⟨4067785,4317043⟩,
  ⟨4067682,4316946⟩,
  ⟨4067579,4316848⟩,
  ⟨4067476,4316751⟩,
  ⟨4067373,4316653⟩,
  ⟨4067270,4316556⟩,
  ⟨4067168,4316458⟩,
  ⟨4067065,4316361⟩,
  ⟨4066962,4316264⟩,
  ⟨4066859,4316166⟩,
  ⟨4066757,4316069⟩,
  ⟨4066654,4315972⟩,
  ⟨4066551,4315874⟩,
  ⟨4066448,4315777⟩,
  ⟨4066346,4315680⟩,
  ⟨4066243,4315583⟩
]

theorem screenA433200Block04512_04544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04512 screenA433200Boundary04544 screenA433200Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4512 screenA433200Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04544_04576 : List CellEndpoint := [
  ⟨4066140,4315485⟩,
  ⟨4066038,4315388⟩,
  ⟨4065935,4315291⟩,
  ⟨4065833,4315194⟩,
  ⟨4065730,4315097⟩,
  ⟨4065628,4314999⟩,
  ⟨4065525,4314902⟩,
  ⟨4065423,4314805⟩,
  ⟨4065320,4314708⟩,
  ⟨4065218,4314611⟩,
  ⟨4065115,4314514⟩,
  ⟨4065013,4314417⟩,
  ⟨4064911,4314320⟩,
  ⟨4064808,4314223⟩,
  ⟨4064706,4314126⟩,
  ⟨4064604,4314029⟩,
  ⟨4064501,4313932⟩,
  ⟨4064399,4313835⟩,
  ⟨4064297,4313738⟩,
  ⟨4064195,4313642⟩,
  ⟨4064092,4313545⟩,
  ⟨4063990,4313448⟩,
  ⟨4063888,4313351⟩,
  ⟨4063786,4313254⟩,
  ⟨4063684,4313158⟩,
  ⟨4063582,4313061⟩,
  ⟨4063479,4312964⟩,
  ⟨4063377,4312867⟩,
  ⟨4063275,4312771⟩,
  ⟨4063173,4312674⟩,
  ⟨4063071,4312577⟩,
  ⟨4062969,4312481⟩
]

theorem screenA433200Block04544_04576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04544 screenA433200Boundary04576 screenA433200Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4544 screenA433200Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04576_04608 : List CellEndpoint := [
  ⟨4062867,4312384⟩,
  ⟨4062765,4312287⟩,
  ⟨4062663,4312191⟩,
  ⟨4062561,4312094⟩,
  ⟨4062460,4311998⟩,
  ⟨4062358,4311901⟩,
  ⟨4062256,4311805⟩,
  ⟨4062154,4311708⟩,
  ⟨4062052,4311612⟩,
  ⟨4061950,4311515⟩,
  ⟨4061849,4311419⟩,
  ⟨4061747,4311323⟩,
  ⟨4061645,4311226⟩,
  ⟨4061543,4311130⟩,
  ⟨4061442,4311033⟩,
  ⟨4061340,4310937⟩,
  ⟨4061238,4310841⟩,
  ⟨4061137,4310745⟩,
  ⟨4061035,4310648⟩,
  ⟨4060933,4310552⟩,
  ⟨4060832,4310456⟩,
  ⟨4060730,4310360⟩,
  ⟨4060629,4310263⟩,
  ⟨4060527,4310167⟩,
  ⟨4060426,4310071⟩,
  ⟨4060324,4309975⟩,
  ⟨4060223,4309879⟩,
  ⟨4060121,4309783⟩,
  ⟨4060020,4309687⟩,
  ⟨4059919,4309591⟩,
  ⟨4059817,4309495⟩,
  ⟨4059716,4309398⟩
]

theorem screenA433200Block04576_04608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04576 screenA433200Boundary04608 screenA433200Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4576 screenA433200Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04096_04160 : List CellEndpoint := screenA433200Rows04096_04128++screenA433200Rows04128_04160
theorem screenA433200Block04096_04160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary04160 screenA433200Rows04096_04160 :=
  screenA433200Block04096_04128.append screenA433200Block04128_04160

def screenA433200Rows04160_04224 : List CellEndpoint := screenA433200Rows04160_04192++screenA433200Rows04192_04224
theorem screenA433200Block04160_04224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04160 screenA433200Boundary04224 screenA433200Rows04160_04224 :=
  screenA433200Block04160_04192.append screenA433200Block04192_04224

def screenA433200Rows04096_04224 : List CellEndpoint := screenA433200Rows04096_04160++screenA433200Rows04160_04224
theorem screenA433200Block04096_04224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary04224 screenA433200Rows04096_04224 :=
  screenA433200Block04096_04160.append screenA433200Block04160_04224

def screenA433200Rows04224_04288 : List CellEndpoint := screenA433200Rows04224_04256++screenA433200Rows04256_04288
theorem screenA433200Block04224_04288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04224 screenA433200Boundary04288 screenA433200Rows04224_04288 :=
  screenA433200Block04224_04256.append screenA433200Block04256_04288

def screenA433200Rows04288_04352 : List CellEndpoint := screenA433200Rows04288_04320++screenA433200Rows04320_04352
theorem screenA433200Block04288_04352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04288 screenA433200Boundary04352 screenA433200Rows04288_04352 :=
  screenA433200Block04288_04320.append screenA433200Block04320_04352

def screenA433200Rows04224_04352 : List CellEndpoint := screenA433200Rows04224_04288++screenA433200Rows04288_04352
theorem screenA433200Block04224_04352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04224 screenA433200Boundary04352 screenA433200Rows04224_04352 :=
  screenA433200Block04224_04288.append screenA433200Block04288_04352

def screenA433200Rows04096_04352 : List CellEndpoint := screenA433200Rows04096_04224++screenA433200Rows04224_04352
theorem screenA433200Block04096_04352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary04352 screenA433200Rows04096_04352 :=
  screenA433200Block04096_04224.append screenA433200Block04224_04352

def screenA433200Rows04352_04416 : List CellEndpoint := screenA433200Rows04352_04384++screenA433200Rows04384_04416
theorem screenA433200Block04352_04416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04352 screenA433200Boundary04416 screenA433200Rows04352_04416 :=
  screenA433200Block04352_04384.append screenA433200Block04384_04416

def screenA433200Rows04416_04480 : List CellEndpoint := screenA433200Rows04416_04448++screenA433200Rows04448_04480
theorem screenA433200Block04416_04480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04416 screenA433200Boundary04480 screenA433200Rows04416_04480 :=
  screenA433200Block04416_04448.append screenA433200Block04448_04480

def screenA433200Rows04352_04480 : List CellEndpoint := screenA433200Rows04352_04416++screenA433200Rows04416_04480
theorem screenA433200Block04352_04480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04352 screenA433200Boundary04480 screenA433200Rows04352_04480 :=
  screenA433200Block04352_04416.append screenA433200Block04416_04480

def screenA433200Rows04480_04544 : List CellEndpoint := screenA433200Rows04480_04512++screenA433200Rows04512_04544
theorem screenA433200Block04480_04544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04480 screenA433200Boundary04544 screenA433200Rows04480_04544 :=
  screenA433200Block04480_04512.append screenA433200Block04512_04544

def screenA433200Rows04544_04608 : List CellEndpoint := screenA433200Rows04544_04576++screenA433200Rows04576_04608
theorem screenA433200Block04544_04608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04544 screenA433200Boundary04608 screenA433200Rows04544_04608 :=
  screenA433200Block04544_04576.append screenA433200Block04576_04608

def screenA433200Rows04480_04608 : List CellEndpoint := screenA433200Rows04480_04544++screenA433200Rows04544_04608
theorem screenA433200Block04480_04608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04480 screenA433200Boundary04608 screenA433200Rows04480_04608 :=
  screenA433200Block04480_04544.append screenA433200Block04544_04608

def screenA433200Rows04352_04608 : List CellEndpoint := screenA433200Rows04352_04480++screenA433200Rows04480_04608
theorem screenA433200Block04352_04608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04352 screenA433200Boundary04608 screenA433200Rows04352_04608 :=
  screenA433200Block04352_04480.append screenA433200Block04480_04608

def screenA433200Rows04096_04608 : List CellEndpoint := screenA433200Rows04096_04352++screenA433200Rows04352_04608
theorem screenA433200Block04096_04608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary04608 screenA433200Rows04096_04608 :=
  screenA433200Block04096_04352.append screenA433200Block04352_04608

end V8.RealModel.ScreenGrid
