import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows04096_04128 : List CellEndpoint := [
  ⟨4086192,4334495⟩,
  ⟨4086079,4334387⟩,
  ⟨4085965,4334280⟩,
  ⟨4085852,4334173⟩,
  ⟨4085739,4334065⟩,
  ⟨4085626,4333958⟩,
  ⟨4085513,4333851⟩,
  ⟨4085399,4333743⟩,
  ⟨4085286,4333636⟩,
  ⟨4085173,4333529⟩,
  ⟨4085060,4333422⟩,
  ⟨4084947,4333314⟩,
  ⟨4084834,4333207⟩,
  ⟨4084721,4333100⟩,
  ⟨4084608,4332993⟩,
  ⟨4084495,4332886⟩,
  ⟨4084382,4332779⟩,
  ⟨4084269,4332672⟩,
  ⟨4084156,4332565⟩,
  ⟨4084043,4332458⟩,
  ⟨4083930,4332351⟩,
  ⟨4083818,4332244⟩,
  ⟨4083705,4332137⟩,
  ⟨4083592,4332030⟩,
  ⟨4083479,4331923⟩,
  ⟨4083367,4331817⟩,
  ⟨4083254,4331710⟩,
  ⟨4083141,4331603⟩,
  ⟨4083029,4331496⟩,
  ⟨4082916,4331389⟩,
  ⟨4082803,4331283⟩,
  ⟨4082691,4331176⟩
]

theorem screenA387000Block04096_04128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary04128 screenA387000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4096 screenA387000Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04128_04160 : List CellEndpoint := [
  ⟨4082578,4331069⟩,
  ⟨4082466,4330963⟩,
  ⟨4082353,4330856⟩,
  ⟨4082241,4330749⟩,
  ⟨4082128,4330643⟩,
  ⟨4082016,4330536⟩,
  ⟨4081903,4330430⟩,
  ⟨4081791,4330323⟩,
  ⟨4081679,4330217⟩,
  ⟨4081566,4330110⟩,
  ⟨4081454,4330004⟩,
  ⟨4081342,4329897⟩,
  ⟨4081230,4329791⟩,
  ⟨4081117,4329685⟩,
  ⟨4081005,4329578⟩,
  ⟨4080893,4329472⟩,
  ⟨4080781,4329366⟩,
  ⟨4080669,4329259⟩,
  ⟨4080557,4329153⟩,
  ⟨4080444,4329047⟩,
  ⟨4080332,4328941⟩,
  ⟨4080220,4328834⟩,
  ⟨4080108,4328728⟩,
  ⟨4079996,4328622⟩,
  ⟨4079884,4328516⟩,
  ⟨4079772,4328410⟩,
  ⟨4079661,4328304⟩,
  ⟨4079549,4328198⟩,
  ⟨4079437,4328092⟩,
  ⟨4079325,4327986⟩,
  ⟨4079213,4327880⟩,
  ⟨4079101,4327774⟩
]

theorem screenA387000Block04128_04160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04128 screenA387000Boundary04160 screenA387000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4128 screenA387000Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04160_04192 : List CellEndpoint := [
  ⟨4078990,4327668⟩,
  ⟨4078878,4327562⟩,
  ⟨4078766,4327456⟩,
  ⟨4078654,4327350⟩,
  ⟨4078543,4327244⟩,
  ⟨4078431,4327139⟩,
  ⟨4078319,4327033⟩,
  ⟨4078208,4326927⟩,
  ⟨4078096,4326821⟩,
  ⟨4077985,4326716⟩,
  ⟨4077873,4326610⟩,
  ⟨4077762,4326504⟩,
  ⟨4077650,4326398⟩,
  ⟨4077539,4326293⟩,
  ⟨4077427,4326187⟩,
  ⟨4077316,4326082⟩,
  ⟨4077205,4325976⟩,
  ⟨4077093,4325871⟩,
  ⟨4076982,4325765⟩,
  ⟨4076870,4325660⟩,
  ⟨4076759,4325554⟩,
  ⟨4076648,4325449⟩,
  ⟨4076537,4325343⟩,
  ⟨4076425,4325238⟩,
  ⟨4076314,4325132⟩,
  ⟨4076203,4325027⟩,
  ⟨4076092,4324922⟩,
  ⟨4075981,4324816⟩,
  ⟨4075870,4324711⟩,
  ⟨4075759,4324606⟩,
  ⟨4075648,4324501⟩,
  ⟨4075537,4324395⟩
]

theorem screenA387000Block04160_04192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04160 screenA387000Boundary04192 screenA387000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4160 screenA387000Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04192_04224 : List CellEndpoint := [
  ⟨4075426,4324290⟩,
  ⟨4075315,4324185⟩,
  ⟨4075204,4324080⟩,
  ⟨4075093,4323975⟩,
  ⟨4074982,4323870⟩,
  ⟨4074871,4323764⟩,
  ⟨4074760,4323659⟩,
  ⟨4074649,4323554⟩,
  ⟨4074538,4323449⟩,
  ⟨4074428,4323344⟩,
  ⟨4074317,4323239⟩,
  ⟨4074206,4323134⟩,
  ⟨4074095,4323030⟩,
  ⟨4073985,4322925⟩,
  ⟨4073874,4322820⟩,
  ⟨4073763,4322715⟩,
  ⟨4073653,4322610⟩,
  ⟨4073542,4322505⟩,
  ⟨4073431,4322400⟩,
  ⟨4073321,4322296⟩,
  ⟨4073210,4322191⟩,
  ⟨4073100,4322086⟩,
  ⟨4072989,4321981⟩,
  ⟨4072879,4321877⟩,
  ⟨4072768,4321772⟩,
  ⟨4072658,4321668⟩,
  ⟨4072548,4321563⟩,
  ⟨4072437,4321458⟩,
  ⟨4072327,4321354⟩,
  ⟨4072217,4321249⟩,
  ⟨4072106,4321145⟩,
  ⟨4071996,4321040⟩
]

theorem screenA387000Block04192_04224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04192 screenA387000Boundary04224 screenA387000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4192 screenA387000Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04224_04256 : List CellEndpoint := [
  ⟨4071886,4320936⟩,
  ⟨4071776,4320831⟩,
  ⟨4071665,4320727⟩,
  ⟨4071555,4320622⟩,
  ⟨4071445,4320518⟩,
  ⟨4071335,4320414⟩,
  ⟨4071225,4320309⟩,
  ⟨4071115,4320205⟩,
  ⟨4071005,4320101⟩,
  ⟨4070895,4319996⟩,
  ⟨4070785,4319892⟩,
  ⟨4070675,4319788⟩,
  ⟨4070565,4319684⟩,
  ⟨4070455,4319580⟩,
  ⟨4070345,4319475⟩,
  ⟨4070235,4319371⟩,
  ⟨4070125,4319267⟩,
  ⟨4070015,4319163⟩,
  ⟨4069905,4319059⟩,
  ⟨4069795,4318955⟩,
  ⟨4069686,4318851⟩,
  ⟨4069576,4318747⟩,
  ⟨4069466,4318643⟩,
  ⟨4069356,4318539⟩,
  ⟨4069247,4318435⟩,
  ⟨4069137,4318331⟩,
  ⟨4069027,4318227⟩,
  ⟨4068918,4318123⟩,
  ⟨4068808,4318019⟩,
  ⟨4068699,4317916⟩,
  ⟨4068589,4317812⟩,
  ⟨4068479,4317708⟩
]

theorem screenA387000Block04224_04256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04224 screenA387000Boundary04256 screenA387000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4224 screenA387000Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04256_04288 : List CellEndpoint := [
  ⟨4068370,4317604⟩,
  ⟨4068260,4317500⟩,
  ⟨4068151,4317397⟩,
  ⟨4068042,4317293⟩,
  ⟨4067932,4317189⟩,
  ⟨4067823,4317086⟩,
  ⟨4067713,4316982⟩,
  ⟨4067604,4316878⟩,
  ⟨4067495,4316775⟩,
  ⟨4067385,4316671⟩,
  ⟨4067276,4316568⟩,
  ⟨4067167,4316464⟩,
  ⟨4067058,4316361⟩,
  ⟨4066948,4316257⟩,
  ⟨4066839,4316154⟩,
  ⟨4066730,4316050⟩,
  ⟨4066621,4315947⟩,
  ⟨4066512,4315844⟩,
  ⟨4066403,4315740⟩,
  ⟨4066294,4315637⟩,
  ⟨4066185,4315534⟩,
  ⟨4066076,4315430⟩,
  ⟨4065967,4315327⟩,
  ⟨4065858,4315224⟩,
  ⟨4065749,4315120⟩,
  ⟨4065640,4315017⟩,
  ⟨4065531,4314914⟩,
  ⟨4065422,4314811⟩,
  ⟨4065313,4314708⟩,
  ⟨4065204,4314605⟩,
  ⟨4065095,4314502⟩,
  ⟨4064987,4314398⟩
]

theorem screenA387000Block04256_04288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04256 screenA387000Boundary04288 screenA387000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4256 screenA387000Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04288_04320 : List CellEndpoint := [
  ⟨4064878,4314295⟩,
  ⟨4064769,4314192⟩,
  ⟨4064660,4314089⟩,
  ⟨4064552,4313986⟩,
  ⟨4064443,4313883⟩,
  ⟨4064334,4313780⟩,
  ⟨4064226,4313677⟩,
  ⟨4064117,4313575⟩,
  ⟨4064008,4313472⟩,
  ⟨4063900,4313369⟩,
  ⟨4063791,4313266⟩,
  ⟨4063683,4313163⟩,
  ⟨4063574,4313060⟩,
  ⟨4063466,4312958⟩,
  ⟨4063357,4312855⟩,
  ⟨4063249,4312752⟩,
  ⟨4063140,4312649⟩,
  ⟨4063032,4312547⟩,
  ⟨4062924,4312444⟩,
  ⟨4062815,4312341⟩,
  ⟨4062707,4312239⟩,
  ⟨4062599,4312136⟩,
  ⟨4062490,4312033⟩,
  ⟨4062382,4311931⟩,
  ⟨4062274,4311828⟩,
  ⟨4062166,4311726⟩,
  ⟨4062057,4311623⟩,
  ⟨4061949,4311521⟩,
  ⟨4061841,4311418⟩,
  ⟨4061733,4311316⟩,
  ⟨4061625,4311214⟩,
  ⟨4061517,4311111⟩
]

theorem screenA387000Block04288_04320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04288 screenA387000Boundary04320 screenA387000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4288 screenA387000Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04320_04352 : List CellEndpoint := [
  ⟨4061409,4311009⟩,
  ⟨4061301,4310906⟩,
  ⟨4061193,4310804⟩,
  ⟨4061085,4310702⟩,
  ⟨4060977,4310600⟩,
  ⟨4060869,4310497⟩,
  ⟨4060761,4310395⟩,
  ⟨4060653,4310293⟩,
  ⟨4060545,4310191⟩,
  ⟨4060437,4310088⟩,
  ⟨4060329,4309986⟩,
  ⟨4060222,4309884⟩,
  ⟨4060114,4309782⟩,
  ⟨4060006,4309680⟩,
  ⟨4059898,4309578⟩,
  ⟨4059791,4309476⟩,
  ⟨4059683,4309374⟩,
  ⟨4059575,4309272⟩,
  ⟨4059468,4309170⟩,
  ⟨4059360,4309068⟩,
  ⟨4059252,4308966⟩,
  ⟨4059145,4308864⟩,
  ⟨4059037,4308762⟩,
  ⟨4058930,4308660⟩,
  ⟨4058822,4308558⟩,
  ⟨4058715,4308457⟩,
  ⟨4058607,4308355⟩,
  ⟨4058500,4308253⟩,
  ⟨4058392,4308151⟩,
  ⟨4058285,4308049⟩,
  ⟨4058177,4307948⟩,
  ⟨4058070,4307846⟩
]

theorem screenA387000Block04320_04352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04320 screenA387000Boundary04352 screenA387000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4320 screenA387000Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04352_04384 : List CellEndpoint := [
  ⟨4057963,4307744⟩,
  ⟨4057855,4307643⟩,
  ⟨4057748,4307541⟩,
  ⟨4057641,4307439⟩,
  ⟨4057534,4307338⟩,
  ⟨4057426,4307236⟩,
  ⟨4057319,4307135⟩,
  ⟨4057212,4307033⟩,
  ⟨4057105,4306932⟩,
  ⟨4056998,4306830⟩,
  ⟨4056891,4306729⟩,
  ⟨4056783,4306627⟩,
  ⟨4056676,4306526⟩,
  ⟨4056569,4306424⟩,
  ⟨4056462,4306323⟩,
  ⟨4056355,4306221⟩,
  ⟨4056248,4306120⟩,
  ⟨4056141,4306019⟩,
  ⟨4056034,4305917⟩,
  ⟨4055927,4305816⟩,
  ⟨4055821,4305715⟩,
  ⟨4055714,4305614⟩,
  ⟨4055607,4305512⟩,
  ⟨4055500,4305411⟩,
  ⟨4055393,4305310⟩,
  ⟨4055286,4305209⟩,
  ⟨4055180,4305108⟩,
  ⟨4055073,4305007⟩,
  ⟨4054966,4304906⟩,
  ⟨4054859,4304804⟩,
  ⟨4054753,4304703⟩,
  ⟨4054646,4304602⟩
]

theorem screenA387000Block04352_04384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04352 screenA387000Boundary04384 screenA387000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4352 screenA387000Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04384_04416 : List CellEndpoint := [
  ⟨4054539,4304501⟩,
  ⟨4054433,4304400⟩,
  ⟨4054326,4304299⟩,
  ⟨4054220,4304198⟩,
  ⟨4054113,4304098⟩,
  ⟨4054006,4303997⟩,
  ⟨4053900,4303896⟩,
  ⟨4053793,4303795⟩,
  ⟨4053687,4303694⟩,
  ⟨4053581,4303593⟩,
  ⟨4053474,4303492⟩,
  ⟨4053368,4303392⟩,
  ⟨4053261,4303291⟩,
  ⟨4053155,4303190⟩,
  ⟨4053049,4303089⟩,
  ⟨4052942,4302989⟩,
  ⟨4052836,4302888⟩,
  ⟨4052730,4302787⟩,
  ⟨4052624,4302687⟩,
  ⟨4052517,4302586⟩,
  ⟨4052411,4302485⟩,
  ⟨4052305,4302385⟩,
  ⟨4052199,4302284⟩,
  ⟨4052093,4302184⟩,
  ⟨4051986,4302083⟩,
  ⟨4051880,4301983⟩,
  ⟨4051774,4301882⟩,
  ⟨4051668,4301782⟩,
  ⟨4051562,4301681⟩,
  ⟨4051456,4301581⟩,
  ⟨4051350,4301481⟩,
  ⟨4051244,4301380⟩
]

theorem screenA387000Block04384_04416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04384 screenA387000Boundary04416 screenA387000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4384 screenA387000Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04416_04448 : List CellEndpoint := [
  ⟨4051138,4301280⟩,
  ⟨4051032,4301180⟩,
  ⟨4050926,4301079⟩,
  ⟨4050821,4300979⟩,
  ⟨4050715,4300879⟩,
  ⟨4050609,4300778⟩,
  ⟨4050503,4300678⟩,
  ⟨4050397,4300578⟩,
  ⟨4050291,4300478⟩,
  ⟨4050186,4300378⟩,
  ⟨4050080,4300278⟩,
  ⟨4049974,4300177⟩,
  ⟨4049868,4300077⟩,
  ⟨4049763,4299977⟩,
  ⟨4049657,4299877⟩,
  ⟨4049552,4299777⟩,
  ⟨4049446,4299677⟩,
  ⟨4049340,4299577⟩,
  ⟨4049235,4299477⟩,
  ⟨4049129,4299377⟩,
  ⟨4049024,4299277⟩,
  ⟨4048918,4299177⟩,
  ⟨4048813,4299077⟩,
  ⟨4048707,4298977⟩,
  ⟨4048602,4298878⟩,
  ⟨4048496,4298778⟩,
  ⟨4048391,4298678⟩,
  ⟨4048286,4298578⟩,
  ⟨4048180,4298478⟩,
  ⟨4048075,4298379⟩,
  ⟨4047970,4298279⟩,
  ⟨4047864,4298179⟩
]

theorem screenA387000Block04416_04448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04416 screenA387000Boundary04448 screenA387000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4416 screenA387000Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04448_04480 : List CellEndpoint := [
  ⟨4047759,4298079⟩,
  ⟨4047654,4297980⟩,
  ⟨4047549,4297880⟩,
  ⟨4047443,4297780⟩,
  ⟨4047338,4297681⟩,
  ⟨4047233,4297581⟩,
  ⟨4047128,4297482⟩,
  ⟨4047023,4297382⟩,
  ⟨4046918,4297283⟩,
  ⟨4046813,4297183⟩,
  ⟨4046708,4297084⟩,
  ⟨4046603,4296984⟩,
  ⟨4046497,4296885⟩,
  ⟨4046392,4296785⟩,
  ⟨4046288,4296686⟩,
  ⟨4046183,4296586⟩,
  ⟨4046078,4296487⟩,
  ⟨4045973,4296388⟩,
  ⟨4045868,4296288⟩,
  ⟨4045763,4296189⟩,
  ⟨4045658,4296090⟩,
  ⟨4045553,4295991⟩,
  ⟨4045448,4295891⟩,
  ⟨4045344,4295792⟩,
  ⟨4045239,4295693⟩,
  ⟨4045134,4295594⟩,
  ⟨4045029,4295494⟩,
  ⟨4044925,4295395⟩,
  ⟨4044820,4295296⟩,
  ⟨4044715,4295197⟩,
  ⟨4044611,4295098⟩,
  ⟨4044506,4294999⟩
]

theorem screenA387000Block04448_04480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04448 screenA387000Boundary04480 screenA387000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4448 screenA387000Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04480_04512 : List CellEndpoint := [
  ⟨4044402,4294900⟩,
  ⟨4044297,4294801⟩,
  ⟨4044192,4294702⟩,
  ⟨4044088,4294603⟩,
  ⟨4043983,4294504⟩,
  ⟨4043879,4294405⟩,
  ⟨4043774,4294306⟩,
  ⟨4043670,4294207⟩,
  ⟨4043566,4294108⟩,
  ⟨4043461,4294009⟩,
  ⟨4043357,4293910⟩,
  ⟨4043252,4293812⟩,
  ⟨4043148,4293713⟩,
  ⟨4043044,4293614⟩,
  ⟨4042939,4293515⟩,
  ⟨4042835,4293416⟩,
  ⟨4042731,4293318⟩,
  ⟨4042627,4293219⟩,
  ⟨4042522,4293120⟩,
  ⟨4042418,4293022⟩,
  ⟨4042314,4292923⟩,
  ⟨4042210,4292824⟩,
  ⟨4042106,4292726⟩,
  ⟨4042002,4292627⟩,
  ⟨4041898,4292529⟩,
  ⟨4041793,4292430⟩,
  ⟨4041689,4292331⟩,
  ⟨4041585,4292233⟩,
  ⟨4041481,4292134⟩,
  ⟨4041377,4292036⟩,
  ⟨4041273,4291938⟩,
  ⟨4041169,4291839⟩
]

theorem screenA387000Block04480_04512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04480 screenA387000Boundary04512 screenA387000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4480 screenA387000Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04512_04544 : List CellEndpoint := [
  ⟨4041065,4291741⟩,
  ⟨4040962,4291642⟩,
  ⟨4040858,4291544⟩,
  ⟨4040754,4291446⟩,
  ⟨4040650,4291347⟩,
  ⟨4040546,4291249⟩,
  ⟨4040442,4291151⟩,
  ⟨4040339,4291052⟩,
  ⟨4040235,4290954⟩,
  ⟨4040131,4290856⟩,
  ⟨4040027,4290758⟩,
  ⟨4039924,4290659⟩,
  ⟨4039820,4290561⟩,
  ⟨4039716,4290463⟩,
  ⟨4039613,4290365⟩,
  ⟨4039509,4290267⟩,
  ⟨4039405,4290169⟩,
  ⟨4039302,4290071⟩,
  ⟨4039198,4289973⟩,
  ⟨4039095,4289875⟩,
  ⟨4038991,4289777⟩,
  ⟨4038888,4289679⟩,
  ⟨4038784,4289581⟩,
  ⟨4038681,4289483⟩,
  ⟨4038577,4289385⟩,
  ⟨4038474,4289287⟩,
  ⟨4038370,4289189⟩,
  ⟨4038267,4289091⟩,
  ⟨4038164,4288993⟩,
  ⟨4038060,4288895⟩,
  ⟨4037957,4288797⟩,
  ⟨4037854,4288700⟩
]

theorem screenA387000Block04512_04544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04512 screenA387000Boundary04544 screenA387000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4512 screenA387000Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04544_04576 : List CellEndpoint := [
  ⟨4037750,4288602⟩,
  ⟨4037647,4288504⟩,
  ⟨4037544,4288406⟩,
  ⟨4037441,4288309⟩,
  ⟨4037338,4288211⟩,
  ⟨4037234,4288113⟩,
  ⟨4037131,4288015⟩,
  ⟨4037028,4287918⟩,
  ⟨4036925,4287820⟩,
  ⟨4036822,4287723⟩,
  ⟨4036719,4287625⟩,
  ⟨4036616,4287527⟩,
  ⟨4036513,4287430⟩,
  ⟨4036410,4287332⟩,
  ⟨4036307,4287235⟩,
  ⟨4036204,4287137⟩,
  ⟨4036101,4287040⟩,
  ⟨4035998,4286942⟩,
  ⟨4035895,4286845⟩,
  ⟨4035792,4286748⟩,
  ⟨4035689,4286650⟩,
  ⟨4035586,4286553⟩,
  ⟨4035483,4286455⟩,
  ⟨4035381,4286358⟩,
  ⟨4035278,4286261⟩,
  ⟨4035175,4286163⟩,
  ⟨4035072,4286066⟩,
  ⟨4034970,4285969⟩,
  ⟨4034867,4285872⟩,
  ⟨4034764,4285774⟩,
  ⟨4034662,4285677⟩,
  ⟨4034559,4285580⟩
]

theorem screenA387000Block04544_04576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04544 screenA387000Boundary04576 screenA387000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4544 screenA387000Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04576_04608 : List CellEndpoint := [
  ⟨4034456,4285483⟩,
  ⟨4034354,4285386⟩,
  ⟨4034251,4285289⟩,
  ⟨4034148,4285191⟩,
  ⟨4034046,4285094⟩,
  ⟨4033943,4284997⟩,
  ⟨4033841,4284900⟩,
  ⟨4033738,4284803⟩,
  ⟨4033636,4284706⟩,
  ⟨4033533,4284609⟩,
  ⟨4033431,4284512⟩,
  ⟨4033329,4284415⟩,
  ⟨4033226,4284318⟩,
  ⟨4033124,4284221⟩,
  ⟨4033022,4284124⟩,
  ⟨4032919,4284028⟩,
  ⟨4032817,4283931⟩,
  ⟨4032715,4283834⟩,
  ⟨4032612,4283737⟩,
  ⟨4032510,4283640⟩,
  ⟨4032408,4283544⟩,
  ⟨4032306,4283447⟩,
  ⟨4032203,4283350⟩,
  ⟨4032101,4283253⟩,
  ⟨4031999,4283157⟩,
  ⟨4031897,4283060⟩,
  ⟨4031795,4282963⟩,
  ⟨4031693,4282867⟩,
  ⟨4031591,4282770⟩,
  ⟨4031489,4282673⟩,
  ⟨4031387,4282577⟩,
  ⟨4031285,4282480⟩
]

theorem screenA387000Block04576_04608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04576 screenA387000Boundary04608 screenA387000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4576 screenA387000Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04096_04160 : List CellEndpoint := screenA387000Rows04096_04128++screenA387000Rows04128_04160
theorem screenA387000Block04096_04160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary04160 screenA387000Rows04096_04160 :=
  screenA387000Block04096_04128.append screenA387000Block04128_04160

def screenA387000Rows04160_04224 : List CellEndpoint := screenA387000Rows04160_04192++screenA387000Rows04192_04224
theorem screenA387000Block04160_04224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04160 screenA387000Boundary04224 screenA387000Rows04160_04224 :=
  screenA387000Block04160_04192.append screenA387000Block04192_04224

def screenA387000Rows04096_04224 : List CellEndpoint := screenA387000Rows04096_04160++screenA387000Rows04160_04224
theorem screenA387000Block04096_04224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary04224 screenA387000Rows04096_04224 :=
  screenA387000Block04096_04160.append screenA387000Block04160_04224

def screenA387000Rows04224_04288 : List CellEndpoint := screenA387000Rows04224_04256++screenA387000Rows04256_04288
theorem screenA387000Block04224_04288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04224 screenA387000Boundary04288 screenA387000Rows04224_04288 :=
  screenA387000Block04224_04256.append screenA387000Block04256_04288

def screenA387000Rows04288_04352 : List CellEndpoint := screenA387000Rows04288_04320++screenA387000Rows04320_04352
theorem screenA387000Block04288_04352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04288 screenA387000Boundary04352 screenA387000Rows04288_04352 :=
  screenA387000Block04288_04320.append screenA387000Block04320_04352

def screenA387000Rows04224_04352 : List CellEndpoint := screenA387000Rows04224_04288++screenA387000Rows04288_04352
theorem screenA387000Block04224_04352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04224 screenA387000Boundary04352 screenA387000Rows04224_04352 :=
  screenA387000Block04224_04288.append screenA387000Block04288_04352

def screenA387000Rows04096_04352 : List CellEndpoint := screenA387000Rows04096_04224++screenA387000Rows04224_04352
theorem screenA387000Block04096_04352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary04352 screenA387000Rows04096_04352 :=
  screenA387000Block04096_04224.append screenA387000Block04224_04352

def screenA387000Rows04352_04416 : List CellEndpoint := screenA387000Rows04352_04384++screenA387000Rows04384_04416
theorem screenA387000Block04352_04416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04352 screenA387000Boundary04416 screenA387000Rows04352_04416 :=
  screenA387000Block04352_04384.append screenA387000Block04384_04416

def screenA387000Rows04416_04480 : List CellEndpoint := screenA387000Rows04416_04448++screenA387000Rows04448_04480
theorem screenA387000Block04416_04480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04416 screenA387000Boundary04480 screenA387000Rows04416_04480 :=
  screenA387000Block04416_04448.append screenA387000Block04448_04480

def screenA387000Rows04352_04480 : List CellEndpoint := screenA387000Rows04352_04416++screenA387000Rows04416_04480
theorem screenA387000Block04352_04480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04352 screenA387000Boundary04480 screenA387000Rows04352_04480 :=
  screenA387000Block04352_04416.append screenA387000Block04416_04480

def screenA387000Rows04480_04544 : List CellEndpoint := screenA387000Rows04480_04512++screenA387000Rows04512_04544
theorem screenA387000Block04480_04544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04480 screenA387000Boundary04544 screenA387000Rows04480_04544 :=
  screenA387000Block04480_04512.append screenA387000Block04512_04544

def screenA387000Rows04544_04608 : List CellEndpoint := screenA387000Rows04544_04576++screenA387000Rows04576_04608
theorem screenA387000Block04544_04608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04544 screenA387000Boundary04608 screenA387000Rows04544_04608 :=
  screenA387000Block04544_04576.append screenA387000Block04576_04608

def screenA387000Rows04480_04608 : List CellEndpoint := screenA387000Rows04480_04544++screenA387000Rows04544_04608
theorem screenA387000Block04480_04608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04480 screenA387000Boundary04608 screenA387000Rows04480_04608 :=
  screenA387000Block04480_04544.append screenA387000Block04544_04608

def screenA387000Rows04352_04608 : List CellEndpoint := screenA387000Rows04352_04480++screenA387000Rows04480_04608
theorem screenA387000Block04352_04608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04352 screenA387000Boundary04608 screenA387000Rows04352_04608 :=
  screenA387000Block04352_04480.append screenA387000Block04480_04608

def screenA387000Rows04096_04608 : List CellEndpoint := screenA387000Rows04096_04352++screenA387000Rows04352_04608
theorem screenA387000Block04096_04608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary04608 screenA387000Rows04096_04608 :=
  screenA387000Block04096_04352.append screenA387000Block04352_04608

end V8.RealModel.ScreenGrid
