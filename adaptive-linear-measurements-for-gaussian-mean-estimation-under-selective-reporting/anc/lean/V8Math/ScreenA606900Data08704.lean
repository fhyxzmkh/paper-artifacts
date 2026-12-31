import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows08704_08736 : List CellEndpoint := [
  ⟨3838648,4100932⟩,
  ⟨3838591,4100878⟩,
  ⟨3838535,4100825⟩,
  ⟨3838478,4100772⟩,
  ⟨3838421,4100719⟩,
  ⟨3838364,4100666⟩,
  ⟨3838308,4100613⟩,
  ⟨3838251,4100560⟩,
  ⟨3838194,4100506⟩,
  ⟨3838137,4100453⟩,
  ⟨3838081,4100400⟩,
  ⟨3838024,4100347⟩,
  ⟨3837967,4100294⟩,
  ⟨3837911,4100241⟩,
  ⟨3837854,4100188⟩,
  ⟨3837797,4100135⟩,
  ⟨3837740,4100082⟩,
  ⟨3837684,4100029⟩,
  ⟨3837627,4099975⟩,
  ⟨3837570,4099922⟩,
  ⟨3837514,4099869⟩,
  ⟨3837457,4099816⟩,
  ⟨3837400,4099763⟩,
  ⟨3837344,4099710⟩,
  ⟨3837287,4099657⟩,
  ⟨3837230,4099604⟩,
  ⟨3837174,4099551⟩,
  ⟨3837117,4099498⟩,
  ⟨3837060,4099445⟩,
  ⟨3837004,4099392⟩,
  ⟨3836947,4099339⟩,
  ⟨3836890,4099286⟩
]

theorem screenA606900Block08704_08736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08704 screenA606900Boundary08736 screenA606900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8704 screenA606900Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08736_08768 : List CellEndpoint := [
  ⟨3836834,4099233⟩,
  ⟨3836777,4099180⟩,
  ⟨3836721,4099127⟩,
  ⟨3836664,4099074⟩,
  ⟨3836607,4099021⟩,
  ⟨3836551,4098968⟩,
  ⟨3836494,4098915⟩,
  ⟨3836438,4098862⟩,
  ⟨3836381,4098809⟩,
  ⟨3836324,4098756⟩,
  ⟨3836268,4098703⟩,
  ⟨3836211,4098650⟩,
  ⟨3836155,4098598⟩,
  ⟨3836098,4098545⟩,
  ⟨3836042,4098492⟩,
  ⟨3835985,4098439⟩,
  ⟨3835929,4098386⟩,
  ⟨3835872,4098333⟩,
  ⟨3835816,4098280⟩,
  ⟨3835759,4098227⟩,
  ⟨3835703,4098174⟩,
  ⟨3835646,4098121⟩,
  ⟨3835590,4098069⟩,
  ⟨3835533,4098016⟩,
  ⟨3835477,4097963⟩,
  ⟨3835420,4097910⟩,
  ⟨3835364,4097857⟩,
  ⟨3835307,4097804⟩,
  ⟨3835251,4097751⟩,
  ⟨3835194,4097699⟩,
  ⟨3835138,4097646⟩,
  ⟨3835081,4097593⟩
]

theorem screenA606900Block08736_08768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08736 screenA606900Boundary08768 screenA606900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8736 screenA606900Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08768_08800 : List CellEndpoint := [
  ⟨3835025,4097540⟩,
  ⟨3834969,4097487⟩,
  ⟨3834912,4097434⟩,
  ⟨3834856,4097382⟩,
  ⟨3834799,4097329⟩,
  ⟨3834743,4097276⟩,
  ⟨3834687,4097223⟩,
  ⟨3834630,4097170⟩,
  ⟨3834574,4097118⟩,
  ⟨3834517,4097065⟩,
  ⟨3834461,4097012⟩,
  ⟨3834405,4096959⟩,
  ⟨3834348,4096907⟩,
  ⟨3834292,4096854⟩,
  ⟨3834236,4096801⟩,
  ⟨3834179,4096748⟩,
  ⟨3834123,4096696⟩,
  ⟨3834066,4096643⟩,
  ⟨3834010,4096590⟩,
  ⟨3833954,4096538⟩,
  ⟨3833898,4096485⟩,
  ⟨3833841,4096432⟩,
  ⟨3833785,4096379⟩,
  ⟨3833729,4096327⟩,
  ⟨3833672,4096274⟩,
  ⟨3833616,4096221⟩,
  ⟨3833560,4096169⟩,
  ⟨3833503,4096116⟩,
  ⟨3833447,4096063⟩,
  ⟨3833391,4096011⟩,
  ⟨3833335,4095958⟩,
  ⟨3833278,4095905⟩
]

theorem screenA606900Block08768_08800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08768 screenA606900Boundary08800 screenA606900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8768 screenA606900Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08800_08832 : List CellEndpoint := [
  ⟨3833222,4095853⟩,
  ⟨3833166,4095800⟩,
  ⟨3833110,4095747⟩,
  ⟨3833053,4095695⟩,
  ⟨3832997,4095642⟩,
  ⟨3832941,4095590⟩,
  ⟨3832885,4095537⟩,
  ⟨3832828,4095484⟩,
  ⟨3832772,4095432⟩,
  ⟨3832716,4095379⟩,
  ⟨3832660,4095327⟩,
  ⟨3832604,4095274⟩,
  ⟨3832547,4095221⟩,
  ⟨3832491,4095169⟩,
  ⟨3832435,4095116⟩,
  ⟨3832379,4095064⟩,
  ⟨3832323,4095011⟩,
  ⟨3832267,4094958⟩,
  ⟨3832210,4094906⟩,
  ⟨3832154,4094853⟩,
  ⟨3832098,4094801⟩,
  ⟨3832042,4094748⟩,
  ⟨3831986,4094696⟩,
  ⟨3831930,4094643⟩,
  ⟨3831874,4094591⟩,
  ⟨3831817,4094538⟩,
  ⟨3831761,4094486⟩,
  ⟨3831705,4094433⟩,
  ⟨3831649,4094381⟩,
  ⟨3831593,4094328⟩,
  ⟨3831537,4094276⟩,
  ⟨3831481,4094223⟩
]

theorem screenA606900Block08800_08832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08800 screenA606900Boundary08832 screenA606900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8800 screenA606900Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08832_08864 : List CellEndpoint := [
  ⟨3831425,4094171⟩,
  ⟨3831369,4094118⟩,
  ⟨3831313,4094066⟩,
  ⟨3831257,4094013⟩,
  ⟨3831200,4093961⟩,
  ⟨3831144,4093908⟩,
  ⟨3831088,4093856⟩,
  ⟨3831032,4093804⟩,
  ⟨3830976,4093751⟩,
  ⟨3830920,4093699⟩,
  ⟨3830864,4093646⟩,
  ⟨3830808,4093594⟩,
  ⟨3830752,4093541⟩,
  ⟨3830696,4093489⟩,
  ⟨3830640,4093437⟩,
  ⟨3830584,4093384⟩,
  ⟨3830528,4093332⟩,
  ⟨3830472,4093279⟩,
  ⟨3830416,4093227⟩,
  ⟨3830360,4093175⟩,
  ⟨3830304,4093122⟩,
  ⟨3830248,4093070⟩,
  ⟨3830192,4093018⟩,
  ⟨3830136,4092965⟩,
  ⟨3830080,4092913⟩,
  ⟨3830024,4092861⟩,
  ⟨3829968,4092808⟩,
  ⟨3829912,4092756⟩,
  ⟨3829856,4092704⟩,
  ⟨3829800,4092651⟩,
  ⟨3829744,4092599⟩,
  ⟨3829689,4092547⟩
]

theorem screenA606900Block08832_08864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08832 screenA606900Boundary08864 screenA606900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8832 screenA606900Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08864_08896 : List CellEndpoint := [
  ⟨3829633,4092494⟩,
  ⟨3829577,4092442⟩,
  ⟨3829521,4092390⟩,
  ⟨3829465,4092337⟩,
  ⟨3829409,4092285⟩,
  ⟨3829353,4092233⟩,
  ⟨3829297,4092181⟩,
  ⟨3829241,4092128⟩,
  ⟨3829185,4092076⟩,
  ⟨3829130,4092024⟩,
  ⟨3829074,4091972⟩,
  ⟨3829018,4091919⟩,
  ⟨3828962,4091867⟩,
  ⟨3828906,4091815⟩,
  ⟨3828850,4091763⟩,
  ⟨3828794,4091710⟩,
  ⟨3828739,4091658⟩,
  ⟨3828683,4091606⟩,
  ⟨3828627,4091554⟩,
  ⟨3828571,4091502⟩,
  ⟨3828515,4091449⟩,
  ⟨3828460,4091397⟩,
  ⟨3828404,4091345⟩,
  ⟨3828348,4091293⟩,
  ⟨3828292,4091241⟩,
  ⟨3828236,4091188⟩,
  ⟨3828181,4091136⟩,
  ⟨3828125,4091084⟩,
  ⟨3828069,4091032⟩,
  ⟨3828013,4090980⟩,
  ⟨3827957,4090928⟩,
  ⟨3827902,4090875⟩
]

theorem screenA606900Block08864_08896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08864 screenA606900Boundary08896 screenA606900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8864 screenA606900Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08896_08928 : List CellEndpoint := [
  ⟨3827846,4090823⟩,
  ⟨3827790,4090771⟩,
  ⟨3827735,4090719⟩,
  ⟨3827679,4090667⟩,
  ⟨3827623,4090615⟩,
  ⟨3827567,4090563⟩,
  ⟨3827512,4090511⟩,
  ⟨3827456,4090459⟩,
  ⟨3827400,4090406⟩,
  ⟨3827345,4090354⟩,
  ⟨3827289,4090302⟩,
  ⟨3827233,4090250⟩,
  ⟨3827177,4090198⟩,
  ⟨3827122,4090146⟩,
  ⟨3827066,4090094⟩,
  ⟨3827010,4090042⟩,
  ⟨3826955,4089990⟩,
  ⟨3826899,4089938⟩,
  ⟨3826843,4089886⟩,
  ⟨3826788,4089834⟩,
  ⟨3826732,4089782⟩,
  ⟨3826677,4089730⟩,
  ⟨3826621,4089678⟩,
  ⟨3826565,4089626⟩,
  ⟨3826510,4089574⟩,
  ⟨3826454,4089522⟩,
  ⟨3826399,4089470⟩,
  ⟨3826343,4089418⟩,
  ⟨3826287,4089366⟩,
  ⟨3826232,4089314⟩,
  ⟨3826176,4089262⟩,
  ⟨3826121,4089210⟩
]

theorem screenA606900Block08896_08928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08896 screenA606900Boundary08928 screenA606900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8896 screenA606900Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08928_08960 : List CellEndpoint := [
  ⟨3826065,4089158⟩,
  ⟨3826009,4089106⟩,
  ⟨3825954,4089054⟩,
  ⟨3825898,4089002⟩,
  ⟨3825843,4088950⟩,
  ⟨3825787,4088898⟩,
  ⟨3825732,4088846⟩,
  ⟨3825676,4088794⟩,
  ⟨3825621,4088742⟩,
  ⟨3825565,4088690⟩,
  ⟨3825510,4088638⟩,
  ⟨3825454,4088586⟩,
  ⟨3825399,4088534⟩,
  ⟨3825343,4088483⟩,
  ⟨3825288,4088431⟩,
  ⟨3825232,4088379⟩,
  ⟨3825177,4088327⟩,
  ⟨3825121,4088275⟩,
  ⟨3825066,4088223⟩,
  ⟨3825010,4088171⟩,
  ⟨3824955,4088119⟩,
  ⟨3824899,4088068⟩,
  ⟨3824844,4088016⟩,
  ⟨3824788,4087964⟩,
  ⟨3824733,4087912⟩,
  ⟨3824677,4087860⟩,
  ⟨3824622,4087808⟩,
  ⟨3824566,4087756⟩,
  ⟨3824511,4087705⟩,
  ⟨3824456,4087653⟩,
  ⟨3824400,4087601⟩,
  ⟨3824345,4087549⟩
]

theorem screenA606900Block08928_08960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08928 screenA606900Boundary08960 screenA606900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8928 screenA606900Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08960_08992 : List CellEndpoint := [
  ⟨3824289,4087497⟩,
  ⟨3824234,4087446⟩,
  ⟨3824179,4087394⟩,
  ⟨3824123,4087342⟩,
  ⟨3824068,4087290⟩,
  ⟨3824012,4087238⟩,
  ⟨3823957,4087187⟩,
  ⟨3823902,4087135⟩,
  ⟨3823846,4087083⟩,
  ⟨3823791,4087031⟩,
  ⟨3823736,4086980⟩,
  ⟨3823680,4086928⟩,
  ⟨3823625,4086876⟩,
  ⟨3823569,4086824⟩,
  ⟨3823514,4086773⟩,
  ⟨3823459,4086721⟩,
  ⟨3823403,4086669⟩,
  ⟨3823348,4086618⟩,
  ⟨3823293,4086566⟩,
  ⟨3823238,4086514⟩,
  ⟨3823182,4086462⟩,
  ⟨3823127,4086411⟩,
  ⟨3823072,4086359⟩,
  ⟨3823016,4086307⟩,
  ⟨3822961,4086256⟩,
  ⟨3822906,4086204⟩,
  ⟨3822850,4086152⟩,
  ⟨3822795,4086101⟩,
  ⟨3822740,4086049⟩,
  ⟨3822685,4085997⟩,
  ⟨3822629,4085946⟩,
  ⟨3822574,4085894⟩
]

theorem screenA606900Block08960_08992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08960 screenA606900Boundary08992 screenA606900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8960 screenA606900Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08992_09024 : List CellEndpoint := [
  ⟨3822519,4085842⟩,
  ⟨3822464,4085791⟩,
  ⟨3822408,4085739⟩,
  ⟨3822353,4085688⟩,
  ⟨3822298,4085636⟩,
  ⟨3822243,4085584⟩,
  ⟨3822188,4085533⟩,
  ⟨3822132,4085481⟩,
  ⟨3822077,4085429⟩,
  ⟨3822022,4085378⟩,
  ⟨3821967,4085326⟩,
  ⟨3821912,4085275⟩,
  ⟨3821856,4085223⟩,
  ⟨3821801,4085172⟩,
  ⟨3821746,4085120⟩,
  ⟨3821691,4085068⟩,
  ⟨3821636,4085017⟩,
  ⟨3821581,4084965⟩,
  ⟨3821525,4084914⟩,
  ⟨3821470,4084862⟩,
  ⟨3821415,4084811⟩,
  ⟨3821360,4084759⟩,
  ⟨3821305,4084708⟩,
  ⟨3821250,4084656⟩,
  ⟨3821195,4084605⟩,
  ⟨3821139,4084553⟩,
  ⟨3821084,4084502⟩,
  ⟨3821029,4084450⟩,
  ⟨3820974,4084399⟩,
  ⟨3820919,4084347⟩,
  ⟨3820864,4084296⟩,
  ⟨3820809,4084244⟩
]

theorem screenA606900Block08992_09024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08992 screenA606900Boundary09024 screenA606900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8992 screenA606900Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09024_09056 : List CellEndpoint := [
  ⟨3820754,4084193⟩,
  ⟨3820699,4084141⟩,
  ⟨3820644,4084090⟩,
  ⟨3820589,4084038⟩,
  ⟨3820534,4083987⟩,
  ⟨3820479,4083935⟩,
  ⟨3820423,4083884⟩,
  ⟨3820368,4083833⟩,
  ⟨3820313,4083781⟩,
  ⟨3820258,4083730⟩,
  ⟨3820203,4083678⟩,
  ⟨3820148,4083627⟩,
  ⟨3820093,4083575⟩,
  ⟨3820038,4083524⟩,
  ⟨3819983,4083473⟩,
  ⟨3819928,4083421⟩,
  ⟨3819873,4083370⟩,
  ⟨3819818,4083318⟩,
  ⟨3819763,4083267⟩,
  ⟨3819708,4083216⟩,
  ⟨3819653,4083164⟩,
  ⟨3819598,4083113⟩,
  ⟨3819543,4083062⟩,
  ⟨3819488,4083010⟩,
  ⟨3819434,4082959⟩,
  ⟨3819379,4082908⟩,
  ⟨3819324,4082856⟩,
  ⟨3819269,4082805⟩,
  ⟨3819214,4082754⟩,
  ⟨3819159,4082702⟩,
  ⟨3819104,4082651⟩,
  ⟨3819049,4082600⟩
]

theorem screenA606900Block09024_09056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09024 screenA606900Boundary09056 screenA606900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9024 screenA606900Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09056_09088 : List CellEndpoint := [
  ⟨3818994,4082548⟩,
  ⟨3818939,4082497⟩,
  ⟨3818884,4082446⟩,
  ⟨3818829,4082394⟩,
  ⟨3818774,4082343⟩,
  ⟨3818720,4082292⟩,
  ⟨3818665,4082240⟩,
  ⟨3818610,4082189⟩,
  ⟨3818555,4082138⟩,
  ⟨3818500,4082087⟩,
  ⟨3818445,4082035⟩,
  ⟨3818390,4081984⟩,
  ⟨3818335,4081933⟩,
  ⟨3818281,4081882⟩,
  ⟨3818226,4081830⟩,
  ⟨3818171,4081779⟩,
  ⟨3818116,4081728⟩,
  ⟨3818061,4081677⟩,
  ⟨3818007,4081626⟩,
  ⟨3817952,4081574⟩,
  ⟨3817897,4081523⟩,
  ⟨3817842,4081472⟩,
  ⟨3817787,4081421⟩,
  ⟨3817732,4081370⟩,
  ⟨3817678,4081318⟩,
  ⟨3817623,4081267⟩,
  ⟨3817568,4081216⟩,
  ⟨3817513,4081165⟩,
  ⟨3817459,4081114⟩,
  ⟨3817404,4081062⟩,
  ⟨3817349,4081011⟩,
  ⟨3817294,4080960⟩
]

theorem screenA606900Block09056_09088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09056 screenA606900Boundary09088 screenA606900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9056 screenA606900Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09088_09120 : List CellEndpoint := [
  ⟨3817239,4080909⟩,
  ⟨3817185,4080858⟩,
  ⟨3817130,4080807⟩,
  ⟨3817075,4080756⟩,
  ⟨3817021,4080704⟩,
  ⟨3816966,4080653⟩,
  ⟨3816911,4080602⟩,
  ⟨3816856,4080551⟩,
  ⟨3816802,4080500⟩,
  ⟨3816747,4080449⟩,
  ⟨3816692,4080398⟩,
  ⟨3816638,4080347⟩,
  ⟨3816583,4080296⟩,
  ⟨3816528,4080245⟩,
  ⟨3816474,4080193⟩,
  ⟨3816419,4080142⟩,
  ⟨3816364,4080091⟩,
  ⟨3816310,4080040⟩,
  ⟨3816255,4079989⟩,
  ⟨3816200,4079938⟩,
  ⟨3816146,4079887⟩,
  ⟨3816091,4079836⟩,
  ⟨3816036,4079785⟩,
  ⟨3815982,4079734⟩,
  ⟨3815927,4079683⟩,
  ⟨3815872,4079632⟩,
  ⟨3815818,4079581⟩,
  ⟨3815763,4079530⟩,
  ⟨3815709,4079479⟩,
  ⟨3815654,4079428⟩,
  ⟨3815599,4079377⟩,
  ⟨3815545,4079326⟩
]

theorem screenA606900Block09088_09120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09088 screenA606900Boundary09120 screenA606900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9088 screenA606900Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09120_09152 : List CellEndpoint := [
  ⟨3815490,4079275⟩,
  ⟨3815436,4079224⟩,
  ⟨3815381,4079173⟩,
  ⟨3815326,4079122⟩,
  ⟨3815272,4079071⟩,
  ⟨3815217,4079020⟩,
  ⟨3815163,4078969⟩,
  ⟨3815108,4078918⟩,
  ⟨3815054,4078867⟩,
  ⟨3814999,4078816⟩,
  ⟨3814945,4078765⟩,
  ⟨3814890,4078714⟩,
  ⟨3814835,4078663⟩,
  ⟨3814781,4078613⟩,
  ⟨3814726,4078562⟩,
  ⟨3814672,4078511⟩,
  ⟨3814617,4078460⟩,
  ⟨3814563,4078409⟩,
  ⟨3814508,4078358⟩,
  ⟨3814454,4078307⟩,
  ⟨3814399,4078256⟩,
  ⟨3814345,4078205⟩,
  ⟨3814290,4078154⟩,
  ⟨3814236,4078104⟩,
  ⟨3814182,4078053⟩,
  ⟨3814127,4078002⟩,
  ⟨3814073,4077951⟩,
  ⟨3814018,4077900⟩,
  ⟨3813964,4077849⟩,
  ⟨3813909,4077798⟩,
  ⟨3813855,4077748⟩,
  ⟨3813800,4077697⟩
]

theorem screenA606900Block09120_09152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09120 screenA606900Boundary09152 screenA606900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9120 screenA606900Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09152_09184 : List CellEndpoint := [
  ⟨3813746,4077646⟩,
  ⟨3813692,4077595⟩,
  ⟨3813637,4077544⟩,
  ⟨3813583,4077493⟩,
  ⟨3813528,4077443⟩,
  ⟨3813474,4077392⟩,
  ⟨3813419,4077341⟩,
  ⟨3813365,4077290⟩,
  ⟨3813311,4077240⟩,
  ⟨3813256,4077189⟩,
  ⟨3813202,4077138⟩,
  ⟨3813148,4077087⟩,
  ⟨3813093,4077036⟩,
  ⟨3813039,4076986⟩,
  ⟨3812984,4076935⟩,
  ⟨3812930,4076884⟩,
  ⟨3812876,4076833⟩,
  ⟨3812821,4076783⟩,
  ⟨3812767,4076732⟩,
  ⟨3812713,4076681⟩,
  ⟨3812658,4076630⟩,
  ⟨3812604,4076580⟩,
  ⟨3812550,4076529⟩,
  ⟨3812495,4076478⟩,
  ⟨3812441,4076428⟩,
  ⟨3812387,4076377⟩,
  ⟨3812333,4076326⟩,
  ⟨3812278,4076275⟩,
  ⟨3812224,4076225⟩,
  ⟨3812170,4076174⟩,
  ⟨3812115,4076123⟩,
  ⟨3812061,4076073⟩
]

theorem screenA606900Block09152_09184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09152 screenA606900Boundary09184 screenA606900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9152 screenA606900Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09184_09216 : List CellEndpoint := [
  ⟨3812007,4076022⟩,
  ⟨3811953,4075971⟩,
  ⟨3811898,4075921⟩,
  ⟨3811844,4075870⟩,
  ⟨3811790,4075819⟩,
  ⟨3811736,4075769⟩,
  ⟨3811681,4075718⟩,
  ⟨3811627,4075668⟩,
  ⟨3811573,4075617⟩,
  ⟨3811519,4075566⟩,
  ⟨3811464,4075516⟩,
  ⟨3811410,4075465⟩,
  ⟨3811356,4075414⟩,
  ⟨3811302,4075364⟩,
  ⟨3811248,4075313⟩,
  ⟨3811193,4075263⟩,
  ⟨3811139,4075212⟩,
  ⟨3811085,4075161⟩,
  ⟨3811031,4075111⟩,
  ⟨3810977,4075060⟩,
  ⟨3810922,4075010⟩,
  ⟨3810868,4074959⟩,
  ⟨3810814,4074909⟩,
  ⟨3810760,4074858⟩,
  ⟨3810706,4074808⟩,
  ⟨3810652,4074757⟩,
  ⟨3810598,4074706⟩,
  ⟨3810543,4074656⟩,
  ⟨3810489,4074605⟩,
  ⟨3810435,4074555⟩,
  ⟨3810381,4074504⟩,
  ⟨3810327,4074454⟩
]

theorem screenA606900Block09184_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09184 screenA606900Boundary09216 screenA606900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9184 screenA606900Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08704_08768 : List CellEndpoint := screenA606900Rows08704_08736++screenA606900Rows08736_08768
theorem screenA606900Block08704_08768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08704 screenA606900Boundary08768 screenA606900Rows08704_08768 :=
  screenA606900Block08704_08736.append screenA606900Block08736_08768

def screenA606900Rows08768_08832 : List CellEndpoint := screenA606900Rows08768_08800++screenA606900Rows08800_08832
theorem screenA606900Block08768_08832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08768 screenA606900Boundary08832 screenA606900Rows08768_08832 :=
  screenA606900Block08768_08800.append screenA606900Block08800_08832

def screenA606900Rows08704_08832 : List CellEndpoint := screenA606900Rows08704_08768++screenA606900Rows08768_08832
theorem screenA606900Block08704_08832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08704 screenA606900Boundary08832 screenA606900Rows08704_08832 :=
  screenA606900Block08704_08768.append screenA606900Block08768_08832

def screenA606900Rows08832_08896 : List CellEndpoint := screenA606900Rows08832_08864++screenA606900Rows08864_08896
theorem screenA606900Block08832_08896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08832 screenA606900Boundary08896 screenA606900Rows08832_08896 :=
  screenA606900Block08832_08864.append screenA606900Block08864_08896

def screenA606900Rows08896_08960 : List CellEndpoint := screenA606900Rows08896_08928++screenA606900Rows08928_08960
theorem screenA606900Block08896_08960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08896 screenA606900Boundary08960 screenA606900Rows08896_08960 :=
  screenA606900Block08896_08928.append screenA606900Block08928_08960

def screenA606900Rows08832_08960 : List CellEndpoint := screenA606900Rows08832_08896++screenA606900Rows08896_08960
theorem screenA606900Block08832_08960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08832 screenA606900Boundary08960 screenA606900Rows08832_08960 :=
  screenA606900Block08832_08896.append screenA606900Block08896_08960

def screenA606900Rows08704_08960 : List CellEndpoint := screenA606900Rows08704_08832++screenA606900Rows08832_08960
theorem screenA606900Block08704_08960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08704 screenA606900Boundary08960 screenA606900Rows08704_08960 :=
  screenA606900Block08704_08832.append screenA606900Block08832_08960

def screenA606900Rows08960_09024 : List CellEndpoint := screenA606900Rows08960_08992++screenA606900Rows08992_09024
theorem screenA606900Block08960_09024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08960 screenA606900Boundary09024 screenA606900Rows08960_09024 :=
  screenA606900Block08960_08992.append screenA606900Block08992_09024

def screenA606900Rows09024_09088 : List CellEndpoint := screenA606900Rows09024_09056++screenA606900Rows09056_09088
theorem screenA606900Block09024_09088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09024 screenA606900Boundary09088 screenA606900Rows09024_09088 :=
  screenA606900Block09024_09056.append screenA606900Block09056_09088

def screenA606900Rows08960_09088 : List CellEndpoint := screenA606900Rows08960_09024++screenA606900Rows09024_09088
theorem screenA606900Block08960_09088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08960 screenA606900Boundary09088 screenA606900Rows08960_09088 :=
  screenA606900Block08960_09024.append screenA606900Block09024_09088

def screenA606900Rows09088_09152 : List CellEndpoint := screenA606900Rows09088_09120++screenA606900Rows09120_09152
theorem screenA606900Block09088_09152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09088 screenA606900Boundary09152 screenA606900Rows09088_09152 :=
  screenA606900Block09088_09120.append screenA606900Block09120_09152

def screenA606900Rows09152_09216 : List CellEndpoint := screenA606900Rows09152_09184++screenA606900Rows09184_09216
theorem screenA606900Block09152_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09152 screenA606900Boundary09216 screenA606900Rows09152_09216 :=
  screenA606900Block09152_09184.append screenA606900Block09184_09216

def screenA606900Rows09088_09216 : List CellEndpoint := screenA606900Rows09088_09152++screenA606900Rows09152_09216
theorem screenA606900Block09088_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09088 screenA606900Boundary09216 screenA606900Rows09088_09216 :=
  screenA606900Block09088_09152.append screenA606900Block09152_09216

def screenA606900Rows08960_09216 : List CellEndpoint := screenA606900Rows08960_09088++screenA606900Rows09088_09216
theorem screenA606900Block08960_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08960 screenA606900Boundary09216 screenA606900Rows08960_09216 :=
  screenA606900Block08960_09088.append screenA606900Block09088_09216

def screenA606900Rows08704_09216 : List CellEndpoint := screenA606900Rows08704_08960++screenA606900Rows08960_09216
theorem screenA606900Block08704_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08704 screenA606900Boundary09216 screenA606900Rows08704_09216 :=
  screenA606900Block08704_08960.append screenA606900Block08960_09216

end V8.RealModel.ScreenGrid
