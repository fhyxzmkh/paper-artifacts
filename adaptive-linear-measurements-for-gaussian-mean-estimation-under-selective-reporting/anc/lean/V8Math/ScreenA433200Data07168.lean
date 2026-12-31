import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows07168_07200 : List CellEndpoint := [
  ⟨3848148,4109636⟩,
  ⟨3848079,4109571⟩,
  ⟨3848011,4109507⟩,
  ⟨3847942,4109443⟩,
  ⟨3847874,4109378⟩,
  ⟨3847805,4109314⟩,
  ⟨3847737,4109249⟩,
  ⟨3847668,4109185⟩,
  ⟨3847600,4109121⟩,
  ⟨3847531,4109056⟩,
  ⟨3847463,4108992⟩,
  ⟨3847394,4108927⟩,
  ⟨3847326,4108863⟩,
  ⟨3847257,4108799⟩,
  ⟨3847189,4108734⟩,
  ⟨3847120,4108670⟩,
  ⟨3847052,4108606⟩,
  ⟨3846983,4108542⟩,
  ⟨3846915,4108477⟩,
  ⟨3846847,4108413⟩,
  ⟨3846778,4108349⟩,
  ⟨3846710,4108284⟩,
  ⟨3846641,4108220⟩,
  ⟨3846573,4108156⟩,
  ⟨3846505,4108092⟩,
  ⟨3846436,4108027⟩,
  ⟨3846368,4107963⟩,
  ⟨3846300,4107899⟩,
  ⟨3846231,4107835⟩,
  ⟨3846163,4107771⟩,
  ⟨3846095,4107706⟩,
  ⟨3846026,4107642⟩
]

theorem screenA433200Block07168_07200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary07200 screenA433200Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7168 screenA433200Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07200_07232 : List CellEndpoint := [
  ⟨3845958,4107578⟩,
  ⟨3845890,4107514⟩,
  ⟨3845821,4107450⟩,
  ⟨3845753,4107385⟩,
  ⟨3845685,4107321⟩,
  ⟨3845617,4107257⟩,
  ⟨3845548,4107193⟩,
  ⟨3845480,4107129⟩,
  ⟨3845412,4107065⟩,
  ⟨3845344,4107001⟩,
  ⟨3845275,4106937⟩,
  ⟨3845207,4106873⟩,
  ⟨3845139,4106808⟩,
  ⟨3845071,4106744⟩,
  ⟨3845002,4106680⟩,
  ⟨3844934,4106616⟩,
  ⟨3844866,4106552⟩,
  ⟨3844798,4106488⟩,
  ⟨3844730,4106424⟩,
  ⟨3844662,4106360⟩,
  ⟨3844593,4106296⟩,
  ⟨3844525,4106232⟩,
  ⟨3844457,4106168⟩,
  ⟨3844389,4106104⟩,
  ⟨3844321,4106040⟩,
  ⟨3844253,4105976⟩,
  ⟨3844185,4105912⟩,
  ⟨3844117,4105848⟩,
  ⟨3844049,4105784⟩,
  ⟨3843981,4105720⟩,
  ⟨3843912,4105656⟩,
  ⟨3843844,4105592⟩
]

theorem screenA433200Block07200_07232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07200 screenA433200Boundary07232 screenA433200Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7200 screenA433200Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07232_07264 : List CellEndpoint := [
  ⟨3843776,4105528⟩,
  ⟨3843708,4105464⟩,
  ⟨3843640,4105401⟩,
  ⟨3843572,4105337⟩,
  ⟨3843504,4105273⟩,
  ⟨3843436,4105209⟩,
  ⟨3843368,4105145⟩,
  ⟨3843300,4105081⟩,
  ⟨3843232,4105017⟩,
  ⟨3843164,4104953⟩,
  ⟨3843096,4104890⟩,
  ⟨3843028,4104826⟩,
  ⟨3842960,4104762⟩,
  ⟨3842892,4104698⟩,
  ⟨3842825,4104634⟩,
  ⟨3842757,4104570⟩,
  ⟨3842689,4104507⟩,
  ⟨3842621,4104443⟩,
  ⟨3842553,4104379⟩,
  ⟨3842485,4104315⟩,
  ⟨3842417,4104252⟩,
  ⟨3842349,4104188⟩,
  ⟨3842281,4104124⟩,
  ⟨3842214,4104060⟩,
  ⟨3842146,4103997⟩,
  ⟨3842078,4103933⟩,
  ⟨3842010,4103869⟩,
  ⟨3841942,4103805⟩,
  ⟨3841874,4103742⟩,
  ⟨3841807,4103678⟩,
  ⟨3841739,4103614⟩,
  ⟨3841671,4103551⟩
]

theorem screenA433200Block07232_07264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07232 screenA433200Boundary07264 screenA433200Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7232 screenA433200Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07264_07296 : List CellEndpoint := [
  ⟨3841603,4103487⟩,
  ⟨3841535,4103423⟩,
  ⟨3841468,4103360⟩,
  ⟨3841400,4103296⟩,
  ⟨3841332,4103232⟩,
  ⟨3841264,4103169⟩,
  ⟨3841196,4103105⟩,
  ⟨3841129,4103041⟩,
  ⟨3841061,4102978⟩,
  ⟨3840993,4102914⟩,
  ⟨3840926,4102851⟩,
  ⟨3840858,4102787⟩,
  ⟨3840790,4102723⟩,
  ⟨3840722,4102660⟩,
  ⟨3840655,4102596⟩,
  ⟨3840587,4102533⟩,
  ⟨3840519,4102469⟩,
  ⟨3840452,4102406⟩,
  ⟨3840384,4102342⟩,
  ⟨3840317,4102279⟩,
  ⟨3840249,4102215⟩,
  ⟨3840181,4102152⟩,
  ⟨3840114,4102088⟩,
  ⟨3840046,4102025⟩,
  ⟨3839978,4101961⟩,
  ⟨3839911,4101898⟩,
  ⟨3839843,4101834⟩,
  ⟨3839776,4101771⟩,
  ⟨3839708,4101707⟩,
  ⟨3839641,4101644⟩,
  ⟨3839573,4101580⟩,
  ⟨3839505,4101517⟩
]

theorem screenA433200Block07264_07296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07264 screenA433200Boundary07296 screenA433200Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7264 screenA433200Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07296_07328 : List CellEndpoint := [
  ⟨3839438,4101454⟩,
  ⟨3839370,4101390⟩,
  ⟨3839303,4101327⟩,
  ⟨3839235,4101263⟩,
  ⟨3839168,4101200⟩,
  ⟨3839100,4101137⟩,
  ⟨3839033,4101073⟩,
  ⟨3838965,4101010⟩,
  ⟨3838898,4100946⟩,
  ⟨3838831,4100883⟩,
  ⟨3838763,4100820⟩,
  ⟨3838696,4100756⟩,
  ⟨3838628,4100693⟩,
  ⟨3838561,4100630⟩,
  ⟨3838493,4100566⟩,
  ⟨3838426,4100503⟩,
  ⟨3838359,4100440⟩,
  ⟨3838291,4100377⟩,
  ⟨3838224,4100313⟩,
  ⟨3838156,4100250⟩,
  ⟨3838089,4100187⟩,
  ⟨3838022,4100123⟩,
  ⟨3837954,4100060⟩,
  ⟨3837887,4099997⟩,
  ⟨3837820,4099934⟩,
  ⟨3837752,4099870⟩,
  ⟨3837685,4099807⟩,
  ⟨3837618,4099744⟩,
  ⟨3837550,4099681⟩,
  ⟨3837483,4099618⟩,
  ⟨3837416,4099554⟩,
  ⟨3837348,4099491⟩
]

theorem screenA433200Block07296_07328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07296 screenA433200Boundary07328 screenA433200Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7296 screenA433200Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07328_07360 : List CellEndpoint := [
  ⟨3837281,4099428⟩,
  ⟨3837214,4099365⟩,
  ⟨3837147,4099302⟩,
  ⟨3837079,4099239⟩,
  ⟨3837012,4099175⟩,
  ⟨3836945,4099112⟩,
  ⟨3836878,4099049⟩,
  ⟨3836810,4098986⟩,
  ⟨3836743,4098923⟩,
  ⟨3836676,4098860⟩,
  ⟨3836609,4098797⟩,
  ⟨3836542,4098734⟩,
  ⟨3836474,4098671⟩,
  ⟨3836407,4098608⟩,
  ⟨3836340,4098544⟩,
  ⟨3836273,4098481⟩,
  ⟨3836206,4098418⟩,
  ⟨3836139,4098355⟩,
  ⟨3836071,4098292⟩,
  ⟨3836004,4098229⟩,
  ⟨3835937,4098166⟩,
  ⟨3835870,4098103⟩,
  ⟨3835803,4098040⟩,
  ⟨3835736,4097977⟩,
  ⟨3835669,4097914⟩,
  ⟨3835602,4097851⟩,
  ⟨3835535,4097788⟩,
  ⟨3835468,4097725⟩,
  ⟨3835401,4097662⟩,
  ⟨3835334,4097599⟩,
  ⟨3835266,4097536⟩,
  ⟨3835199,4097474⟩
]

theorem screenA433200Block07328_07360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07328 screenA433200Boundary07360 screenA433200Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7328 screenA433200Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07360_07392 : List CellEndpoint := [
  ⟨3835132,4097411⟩,
  ⟨3835065,4097348⟩,
  ⟨3834998,4097285⟩,
  ⟨3834931,4097222⟩,
  ⟨3834864,4097159⟩,
  ⟨3834797,4097096⟩,
  ⟨3834730,4097033⟩,
  ⟨3834663,4096970⟩,
  ⟨3834596,4096907⟩,
  ⟨3834530,4096845⟩,
  ⟨3834463,4096782⟩,
  ⟨3834396,4096719⟩,
  ⟨3834329,4096656⟩,
  ⟨3834262,4096593⟩,
  ⟨3834195,4096530⟩,
  ⟨3834128,4096468⟩,
  ⟨3834061,4096405⟩,
  ⟨3833994,4096342⟩,
  ⟨3833927,4096279⟩,
  ⟨3833860,4096216⟩,
  ⟨3833793,4096154⟩,
  ⟨3833727,4096091⟩,
  ⟨3833660,4096028⟩,
  ⟨3833593,4095965⟩,
  ⟨3833526,4095903⟩,
  ⟨3833459,4095840⟩,
  ⟨3833392,4095777⟩,
  ⟨3833326,4095714⟩,
  ⟨3833259,4095652⟩,
  ⟨3833192,4095589⟩,
  ⟨3833125,4095526⟩,
  ⟨3833058,4095464⟩
]

theorem screenA433200Block07360_07392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07360 screenA433200Boundary07392 screenA433200Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7360 screenA433200Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07392_07424 : List CellEndpoint := [
  ⟨3832992,4095401⟩,
  ⟨3832925,4095338⟩,
  ⟨3832858,4095276⟩,
  ⟨3832791,4095213⟩,
  ⟨3832725,4095150⟩,
  ⟨3832658,4095088⟩,
  ⟨3832591,4095025⟩,
  ⟨3832524,4094962⟩,
  ⟨3832458,4094900⟩,
  ⟨3832391,4094837⟩,
  ⟨3832324,4094775⟩,
  ⟨3832258,4094712⟩,
  ⟨3832191,4094649⟩,
  ⟨3832124,4094587⟩,
  ⟨3832058,4094524⟩,
  ⟨3831991,4094462⟩,
  ⟨3831924,4094399⟩,
  ⟨3831858,4094336⟩,
  ⟨3831791,4094274⟩,
  ⟨3831724,4094211⟩,
  ⟨3831658,4094149⟩,
  ⟨3831591,4094086⟩,
  ⟨3831524,4094024⟩,
  ⟨3831458,4093961⟩,
  ⟨3831391,4093899⟩,
  ⟨3831325,4093836⟩,
  ⟨3831258,4093774⟩,
  ⟨3831192,4093711⟩,
  ⟨3831125,4093649⟩,
  ⟨3831058,4093586⟩,
  ⟨3830992,4093524⟩,
  ⟨3830925,4093462⟩
]

theorem screenA433200Block07392_07424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07392 screenA433200Boundary07424 screenA433200Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7392 screenA433200Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07424_07456 : List CellEndpoint := [
  ⟨3830859,4093399⟩,
  ⟨3830792,4093337⟩,
  ⟨3830726,4093274⟩,
  ⟨3830659,4093212⟩,
  ⟨3830593,4093149⟩,
  ⟨3830526,4093087⟩,
  ⟨3830460,4093025⟩,
  ⟨3830393,4092962⟩,
  ⟨3830327,4092900⟩,
  ⟨3830260,4092837⟩,
  ⟨3830194,4092775⟩,
  ⟨3830128,4092713⟩,
  ⟨3830061,4092650⟩,
  ⟨3829995,4092588⟩,
  ⟨3829928,4092526⟩,
  ⟨3829862,4092463⟩,
  ⟨3829795,4092401⟩,
  ⟨3829729,4092339⟩,
  ⟨3829663,4092276⟩,
  ⟨3829596,4092214⟩,
  ⟨3829530,4092152⟩,
  ⟨3829463,4092090⟩,
  ⟨3829397,4092027⟩,
  ⟨3829331,4091965⟩,
  ⟨3829264,4091903⟩,
  ⟨3829198,4091841⟩,
  ⟨3829132,4091778⟩,
  ⟨3829065,4091716⟩,
  ⟨3828999,4091654⟩,
  ⟨3828933,4091592⟩,
  ⟨3828867,4091529⟩,
  ⟨3828800,4091467⟩
]

theorem screenA433200Block07424_07456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07424 screenA433200Boundary07456 screenA433200Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7424 screenA433200Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07456_07488 : List CellEndpoint := [
  ⟨3828734,4091405⟩,
  ⟨3828668,4091343⟩,
  ⟨3828601,4091281⟩,
  ⟨3828535,4091218⟩,
  ⟨3828469,4091156⟩,
  ⟨3828403,4091094⟩,
  ⟨3828336,4091032⟩,
  ⟨3828270,4090970⟩,
  ⟨3828204,4090908⟩,
  ⟨3828138,4090846⟩,
  ⟨3828072,4090783⟩,
  ⟨3828005,4090721⟩,
  ⟨3827939,4090659⟩,
  ⟨3827873,4090597⟩,
  ⟨3827807,4090535⟩,
  ⟨3827741,4090473⟩,
  ⟨3827674,4090411⟩,
  ⟨3827608,4090349⟩,
  ⟨3827542,4090287⟩,
  ⟨3827476,4090225⟩,
  ⟨3827410,4090163⟩,
  ⟨3827344,4090101⟩,
  ⟨3827278,4090038⟩,
  ⟨3827212,4089976⟩,
  ⟨3827145,4089914⟩,
  ⟨3827079,4089852⟩,
  ⟨3827013,4089790⟩,
  ⟨3826947,4089728⟩,
  ⟨3826881,4089666⟩,
  ⟨3826815,4089604⟩,
  ⟨3826749,4089542⟩,
  ⟨3826683,4089480⟩
]

theorem screenA433200Block07456_07488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07456 screenA433200Boundary07488 screenA433200Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7456 screenA433200Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07488_07520 : List CellEndpoint := [
  ⟨3826617,4089419⟩,
  ⟨3826551,4089357⟩,
  ⟨3826485,4089295⟩,
  ⟨3826419,4089233⟩,
  ⟨3826353,4089171⟩,
  ⟨3826287,4089109⟩,
  ⟨3826221,4089047⟩,
  ⟨3826155,4088985⟩,
  ⟨3826089,4088923⟩,
  ⟨3826023,4088861⟩,
  ⟨3825957,4088799⟩,
  ⟨3825891,4088737⟩,
  ⟨3825825,4088676⟩,
  ⟨3825759,4088614⟩,
  ⟨3825693,4088552⟩,
  ⟨3825627,4088490⟩,
  ⟨3825561,4088428⟩,
  ⟨3825495,4088366⟩,
  ⟨3825429,4088304⟩,
  ⟨3825364,4088243⟩,
  ⟨3825298,4088181⟩,
  ⟨3825232,4088119⟩,
  ⟨3825166,4088057⟩,
  ⟨3825100,4087995⟩,
  ⟨3825034,4087934⟩,
  ⟨3824968,4087872⟩,
  ⟨3824902,4087810⟩,
  ⟨3824837,4087748⟩,
  ⟨3824771,4087687⟩,
  ⟨3824705,4087625⟩,
  ⟨3824639,4087563⟩,
  ⟨3824573,4087501⟩
]

theorem screenA433200Block07488_07520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07488 screenA433200Boundary07520 screenA433200Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7488 screenA433200Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07520_07552 : List CellEndpoint := [
  ⟨3824508,4087440⟩,
  ⟨3824442,4087378⟩,
  ⟨3824376,4087316⟩,
  ⟨3824310,4087255⟩,
  ⟨3824244,4087193⟩,
  ⟨3824179,4087131⟩,
  ⟨3824113,4087069⟩,
  ⟨3824047,4087008⟩,
  ⟨3823981,4086946⟩,
  ⟨3823916,4086884⟩,
  ⟨3823850,4086823⟩,
  ⟨3823784,4086761⟩,
  ⟨3823719,4086700⟩,
  ⟨3823653,4086638⟩,
  ⟨3823587,4086576⟩,
  ⟨3823522,4086515⟩,
  ⟨3823456,4086453⟩,
  ⟨3823390,4086391⟩,
  ⟨3823325,4086330⟩,
  ⟨3823259,4086268⟩,
  ⟨3823193,4086207⟩,
  ⟨3823128,4086145⟩,
  ⟨3823062,4086084⟩,
  ⟨3822996,4086022⟩,
  ⟨3822931,4085960⟩,
  ⟨3822865,4085899⟩,
  ⟨3822799,4085837⟩,
  ⟨3822734,4085776⟩,
  ⟨3822668,4085714⟩,
  ⟨3822603,4085653⟩,
  ⟨3822537,4085591⟩,
  ⟨3822472,4085530⟩
]

theorem screenA433200Block07520_07552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07520 screenA433200Boundary07552 screenA433200Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7520 screenA433200Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07552_07584 : List CellEndpoint := [
  ⟨3822406,4085468⟩,
  ⟨3822340,4085407⟩,
  ⟨3822275,4085345⟩,
  ⟨3822209,4085284⟩,
  ⟨3822144,4085222⟩,
  ⟨3822078,4085161⟩,
  ⟨3822013,4085100⟩,
  ⟨3821947,4085038⟩,
  ⟨3821882,4084977⟩,
  ⟨3821816,4084915⟩,
  ⟨3821751,4084854⟩,
  ⟨3821685,4084792⟩,
  ⟨3821620,4084731⟩,
  ⟨3821554,4084670⟩,
  ⟨3821489,4084608⟩,
  ⟨3821423,4084547⟩,
  ⟨3821358,4084486⟩,
  ⟨3821293,4084424⟩,
  ⟨3821227,4084363⟩,
  ⟨3821162,4084301⟩,
  ⟨3821096,4084240⟩,
  ⟨3821031,4084179⟩,
  ⟨3820966,4084117⟩,
  ⟨3820900,4084056⟩,
  ⟨3820835,4083995⟩,
  ⟨3820769,4083933⟩,
  ⟨3820704,4083872⟩,
  ⟨3820639,4083811⟩,
  ⟨3820573,4083750⟩,
  ⟨3820508,4083688⟩,
  ⟨3820443,4083627⟩,
  ⟨3820377,4083566⟩
]

theorem screenA433200Block07552_07584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07552 screenA433200Boundary07584 screenA433200Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7552 screenA433200Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07584_07616 : List CellEndpoint := [
  ⟨3820312,4083505⟩,
  ⟨3820247,4083443⟩,
  ⟨3820181,4083382⟩,
  ⟨3820116,4083321⟩,
  ⟨3820051,4083260⟩,
  ⟨3819985,4083198⟩,
  ⟨3819920,4083137⟩,
  ⟨3819855,4083076⟩,
  ⟨3819790,4083015⟩,
  ⟨3819724,4082954⟩,
  ⟨3819659,4082892⟩,
  ⟨3819594,4082831⟩,
  ⟨3819529,4082770⟩,
  ⟨3819463,4082709⟩,
  ⟨3819398,4082648⟩,
  ⟨3819333,4082587⟩,
  ⟨3819268,4082525⟩,
  ⟨3819203,4082464⟩,
  ⟨3819137,4082403⟩,
  ⟨3819072,4082342⟩,
  ⟨3819007,4082281⟩,
  ⟨3818942,4082220⟩,
  ⟨3818877,4082159⟩,
  ⟨3818812,4082098⟩,
  ⟨3818746,4082037⟩,
  ⟨3818681,4081975⟩,
  ⟨3818616,4081914⟩,
  ⟨3818551,4081853⟩,
  ⟨3818486,4081792⟩,
  ⟨3818421,4081731⟩,
  ⟨3818356,4081670⟩,
  ⟨3818291,4081609⟩
]

theorem screenA433200Block07584_07616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07584 screenA433200Boundary07616 screenA433200Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7584 screenA433200Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07616_07648 : List CellEndpoint := [
  ⟨3818225,4081548⟩,
  ⟨3818160,4081487⟩,
  ⟨3818095,4081426⟩,
  ⟨3818030,4081365⟩,
  ⟨3817965,4081304⟩,
  ⟨3817900,4081243⟩,
  ⟨3817835,4081182⟩,
  ⟨3817770,4081121⟩,
  ⟨3817705,4081060⟩,
  ⟨3817640,4080999⟩,
  ⟨3817575,4080938⟩,
  ⟨3817510,4080877⟩,
  ⟨3817445,4080816⟩,
  ⟨3817380,4080755⟩,
  ⟨3817315,4080695⟩,
  ⟨3817250,4080634⟩,
  ⟨3817185,4080573⟩,
  ⟨3817120,4080512⟩,
  ⟨3817055,4080451⟩,
  ⟨3816990,4080390⟩,
  ⟨3816925,4080329⟩,
  ⟨3816860,4080268⟩,
  ⟨3816795,4080207⟩,
  ⟨3816730,4080147⟩,
  ⟨3816666,4080086⟩,
  ⟨3816601,4080025⟩,
  ⟨3816536,4079964⟩,
  ⟨3816471,4079903⟩,
  ⟨3816406,4079842⟩,
  ⟨3816341,4079781⟩,
  ⟨3816276,4079721⟩,
  ⟨3816211,4079660⟩
]

theorem screenA433200Block07616_07648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07616 screenA433200Boundary07648 screenA433200Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7616 screenA433200Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07648_07680 : List CellEndpoint := [
  ⟨3816147,4079599⟩,
  ⟨3816082,4079538⟩,
  ⟨3816017,4079477⟩,
  ⟨3815952,4079417⟩,
  ⟨3815887,4079356⟩,
  ⟨3815822,4079295⟩,
  ⟨3815758,4079234⟩,
  ⟨3815693,4079174⟩,
  ⟨3815628,4079113⟩,
  ⟨3815563,4079052⟩,
  ⟨3815498,4078991⟩,
  ⟨3815434,4078931⟩,
  ⟨3815369,4078870⟩,
  ⟨3815304,4078809⟩,
  ⟨3815239,4078749⟩,
  ⟨3815175,4078688⟩,
  ⟨3815110,4078627⟩,
  ⟨3815045,4078567⟩,
  ⟨3814980,4078506⟩,
  ⟨3814916,4078445⟩,
  ⟨3814851,4078385⟩,
  ⟨3814786,4078324⟩,
  ⟨3814722,4078263⟩,
  ⟨3814657,4078203⟩,
  ⟨3814592,4078142⟩,
  ⟨3814528,4078081⟩,
  ⟨3814463,4078021⟩,
  ⟨3814398,4077960⟩,
  ⟨3814334,4077900⟩,
  ⟨3814269,4077839⟩,
  ⟨3814204,4077778⟩,
  ⟨3814140,4077718⟩
]

theorem screenA433200Block07648_07680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07648 screenA433200Boundary07680 screenA433200Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 7648 screenA433200Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows07168_07232 : List CellEndpoint := screenA433200Rows07168_07200++screenA433200Rows07200_07232
theorem screenA433200Block07168_07232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary07232 screenA433200Rows07168_07232 :=
  screenA433200Block07168_07200.append screenA433200Block07200_07232

def screenA433200Rows07232_07296 : List CellEndpoint := screenA433200Rows07232_07264++screenA433200Rows07264_07296
theorem screenA433200Block07232_07296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07232 screenA433200Boundary07296 screenA433200Rows07232_07296 :=
  screenA433200Block07232_07264.append screenA433200Block07264_07296

def screenA433200Rows07168_07296 : List CellEndpoint := screenA433200Rows07168_07232++screenA433200Rows07232_07296
theorem screenA433200Block07168_07296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary07296 screenA433200Rows07168_07296 :=
  screenA433200Block07168_07232.append screenA433200Block07232_07296

def screenA433200Rows07296_07360 : List CellEndpoint := screenA433200Rows07296_07328++screenA433200Rows07328_07360
theorem screenA433200Block07296_07360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07296 screenA433200Boundary07360 screenA433200Rows07296_07360 :=
  screenA433200Block07296_07328.append screenA433200Block07328_07360

def screenA433200Rows07360_07424 : List CellEndpoint := screenA433200Rows07360_07392++screenA433200Rows07392_07424
theorem screenA433200Block07360_07424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07360 screenA433200Boundary07424 screenA433200Rows07360_07424 :=
  screenA433200Block07360_07392.append screenA433200Block07392_07424

def screenA433200Rows07296_07424 : List CellEndpoint := screenA433200Rows07296_07360++screenA433200Rows07360_07424
theorem screenA433200Block07296_07424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07296 screenA433200Boundary07424 screenA433200Rows07296_07424 :=
  screenA433200Block07296_07360.append screenA433200Block07360_07424

def screenA433200Rows07168_07424 : List CellEndpoint := screenA433200Rows07168_07296++screenA433200Rows07296_07424
theorem screenA433200Block07168_07424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary07424 screenA433200Rows07168_07424 :=
  screenA433200Block07168_07296.append screenA433200Block07296_07424

def screenA433200Rows07424_07488 : List CellEndpoint := screenA433200Rows07424_07456++screenA433200Rows07456_07488
theorem screenA433200Block07424_07488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07424 screenA433200Boundary07488 screenA433200Rows07424_07488 :=
  screenA433200Block07424_07456.append screenA433200Block07456_07488

def screenA433200Rows07488_07552 : List CellEndpoint := screenA433200Rows07488_07520++screenA433200Rows07520_07552
theorem screenA433200Block07488_07552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07488 screenA433200Boundary07552 screenA433200Rows07488_07552 :=
  screenA433200Block07488_07520.append screenA433200Block07520_07552

def screenA433200Rows07424_07552 : List CellEndpoint := screenA433200Rows07424_07488++screenA433200Rows07488_07552
theorem screenA433200Block07424_07552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07424 screenA433200Boundary07552 screenA433200Rows07424_07552 :=
  screenA433200Block07424_07488.append screenA433200Block07488_07552

def screenA433200Rows07552_07616 : List CellEndpoint := screenA433200Rows07552_07584++screenA433200Rows07584_07616
theorem screenA433200Block07552_07616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07552 screenA433200Boundary07616 screenA433200Rows07552_07616 :=
  screenA433200Block07552_07584.append screenA433200Block07584_07616

def screenA433200Rows07616_07680 : List CellEndpoint := screenA433200Rows07616_07648++screenA433200Rows07648_07680
theorem screenA433200Block07616_07680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07616 screenA433200Boundary07680 screenA433200Rows07616_07680 :=
  screenA433200Block07616_07648.append screenA433200Block07648_07680

def screenA433200Rows07552_07680 : List CellEndpoint := screenA433200Rows07552_07616++screenA433200Rows07616_07680
theorem screenA433200Block07552_07680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07552 screenA433200Boundary07680 screenA433200Rows07552_07680 :=
  screenA433200Block07552_07616.append screenA433200Block07616_07680

def screenA433200Rows07424_07680 : List CellEndpoint := screenA433200Rows07424_07552++screenA433200Rows07552_07680
theorem screenA433200Block07424_07680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07424 screenA433200Boundary07680 screenA433200Rows07424_07680 :=
  screenA433200Block07424_07552.append screenA433200Block07552_07680

def screenA433200Rows07168_07680 : List CellEndpoint := screenA433200Rows07168_07424++screenA433200Rows07424_07680
theorem screenA433200Block07168_07680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary07680 screenA433200Rows07168_07680 :=
  screenA433200Block07168_07424.append screenA433200Block07424_07680

end V8.RealModel.ScreenGrid
