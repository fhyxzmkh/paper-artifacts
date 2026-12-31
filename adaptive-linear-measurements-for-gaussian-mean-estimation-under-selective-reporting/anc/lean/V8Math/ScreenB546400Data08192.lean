import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows08192_08224 : List CellEndpoint := [
  ⟨3842403,4104451⟩,
  ⟨3842343,4104395⟩,
  ⟨3842283,4104338⟩,
  ⟨3842223,4104282⟩,
  ⟨3842162,4104226⟩,
  ⟨3842102,4104169⟩,
  ⟨3842042,4104113⟩,
  ⟨3841982,4104056⟩,
  ⟨3841921,4104000⟩,
  ⟨3841861,4103943⟩,
  ⟨3841801,4103887⟩,
  ⟨3841741,4103831⟩,
  ⟨3841681,4103774⟩,
  ⟨3841620,4103718⟩,
  ⟨3841560,4103662⟩,
  ⟨3841500,4103605⟩,
  ⟨3841440,4103549⟩,
  ⟨3841380,4103493⟩,
  ⟨3841320,4103436⟩,
  ⟨3841260,4103380⟩,
  ⟨3841199,4103324⟩,
  ⟨3841139,4103267⟩,
  ⟨3841079,4103211⟩,
  ⟨3841019,4103155⟩,
  ⟨3840959,4103098⟩,
  ⟨3840899,4103042⟩,
  ⟨3840839,4102986⟩,
  ⟨3840779,4102929⟩,
  ⟨3840718,4102873⟩,
  ⟨3840658,4102817⟩,
  ⟨3840598,4102761⟩,
  ⟨3840538,4102704⟩
]

theorem screenB546400Block08192_08224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary08224 screenB546400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8192 screenB546400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08224_08256 : List CellEndpoint := [
  ⟨3840478,4102648⟩,
  ⟨3840418,4102592⟩,
  ⟨3840358,4102536⟩,
  ⟨3840298,4102479⟩,
  ⟨3840238,4102423⟩,
  ⟨3840178,4102367⟩,
  ⟨3840118,4102311⟩,
  ⟨3840058,4102255⟩,
  ⟨3839998,4102198⟩,
  ⟨3839938,4102142⟩,
  ⟨3839878,4102086⟩,
  ⟨3839818,4102030⟩,
  ⟨3839758,4101974⟩,
  ⟨3839698,4101917⟩,
  ⟨3839638,4101861⟩,
  ⟨3839578,4101805⟩,
  ⟨3839518,4101749⟩,
  ⟨3839458,4101693⟩,
  ⟨3839398,4101637⟩,
  ⟨3839338,4101581⟩,
  ⟨3839278,4101524⟩,
  ⟨3839218,4101468⟩,
  ⟨3839158,4101412⟩,
  ⟨3839099,4101356⟩,
  ⟨3839039,4101300⟩,
  ⟨3838979,4101244⟩,
  ⟨3838919,4101188⟩,
  ⟨3838859,4101132⟩,
  ⟨3838799,4101076⟩,
  ⟨3838739,4101020⟩,
  ⟨3838679,4100963⟩,
  ⟨3838619,4100907⟩
]

theorem screenB546400Block08224_08256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08224 screenB546400Boundary08256 screenB546400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8224 screenB546400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08256_08288 : List CellEndpoint := [
  ⟨3838560,4100851⟩,
  ⟨3838500,4100795⟩,
  ⟨3838440,4100739⟩,
  ⟨3838380,4100683⟩,
  ⟨3838320,4100627⟩,
  ⟨3838260,4100571⟩,
  ⟨3838200,4100515⟩,
  ⟨3838141,4100459⟩,
  ⟨3838081,4100403⟩,
  ⟨3838021,4100347⟩,
  ⟨3837961,4100291⟩,
  ⟨3837901,4100235⟩,
  ⟨3837842,4100179⟩,
  ⟨3837782,4100123⟩,
  ⟨3837722,4100067⟩,
  ⟨3837662,4100011⟩,
  ⟨3837602,4099955⟩,
  ⟨3837543,4099899⟩,
  ⟨3837483,4099843⟩,
  ⟨3837423,4099787⟩,
  ⟨3837363,4099732⟩,
  ⟨3837304,4099676⟩,
  ⟨3837244,4099620⟩,
  ⟨3837184,4099564⟩,
  ⟨3837124,4099508⟩,
  ⟨3837065,4099452⟩,
  ⟨3837005,4099396⟩,
  ⟨3836945,4099340⟩,
  ⟨3836885,4099284⟩,
  ⟨3836826,4099228⟩,
  ⟨3836766,4099173⟩,
  ⟨3836706,4099117⟩
]

theorem screenB546400Block08256_08288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08256 screenB546400Boundary08288 screenB546400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8256 screenB546400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08288_08320 : List CellEndpoint := [
  ⟨3836647,4099061⟩,
  ⟨3836587,4099005⟩,
  ⟨3836527,4098949⟩,
  ⟨3836468,4098893⟩,
  ⟨3836408,4098837⟩,
  ⟨3836348,4098782⟩,
  ⟨3836289,4098726⟩,
  ⟨3836229,4098670⟩,
  ⟨3836170,4098614⟩,
  ⟨3836110,4098558⟩,
  ⟨3836050,4098503⟩,
  ⟨3835991,4098447⟩,
  ⟨3835931,4098391⟩,
  ⟨3835871,4098335⟩,
  ⟨3835812,4098279⟩,
  ⟨3835752,4098224⟩,
  ⟨3835693,4098168⟩,
  ⟨3835633,4098112⟩,
  ⟨3835574,4098056⟩,
  ⟨3835514,4098001⟩,
  ⟨3835454,4097945⟩,
  ⟨3835395,4097889⟩,
  ⟨3835335,4097833⟩,
  ⟨3835276,4097778⟩,
  ⟨3835216,4097722⟩,
  ⟨3835157,4097666⟩,
  ⟨3835097,4097611⟩,
  ⟨3835038,4097555⟩,
  ⟨3834978,4097499⟩,
  ⟨3834919,4097443⟩,
  ⟨3834859,4097388⟩,
  ⟨3834800,4097332⟩
]

theorem screenB546400Block08288_08320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08288 screenB546400Boundary08320 screenB546400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8288 screenB546400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08320_08352 : List CellEndpoint := [
  ⟨3834740,4097276⟩,
  ⟨3834681,4097221⟩,
  ⟨3834621,4097165⟩,
  ⟨3834562,4097109⟩,
  ⟨3834502,4097054⟩,
  ⟨3834443,4096998⟩,
  ⟨3834384,4096943⟩,
  ⟨3834324,4096887⟩,
  ⟨3834265,4096831⟩,
  ⟨3834205,4096776⟩,
  ⟨3834146,4096720⟩,
  ⟨3834086,4096665⟩,
  ⟨3834027,4096609⟩,
  ⟨3833968,4096553⟩,
  ⟨3833908,4096498⟩,
  ⟨3833849,4096442⟩,
  ⟨3833789,4096387⟩,
  ⟨3833730,4096331⟩,
  ⟨3833671,4096275⟩,
  ⟨3833611,4096220⟩,
  ⟨3833552,4096164⟩,
  ⟨3833493,4096109⟩,
  ⟨3833433,4096053⟩,
  ⟨3833374,4095998⟩,
  ⟨3833315,4095942⟩,
  ⟨3833255,4095887⟩,
  ⟨3833196,4095831⟩,
  ⟨3833137,4095776⟩,
  ⟨3833077,4095720⟩,
  ⟨3833018,4095665⟩,
  ⟨3832959,4095609⟩,
  ⟨3832900,4095554⟩
]

theorem screenB546400Block08320_08352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08320 screenB546400Boundary08352 screenB546400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8320 screenB546400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08352_08384 : List CellEndpoint := [
  ⟨3832840,4095498⟩,
  ⟨3832781,4095443⟩,
  ⟨3832722,4095387⟩,
  ⟨3832662,4095332⟩,
  ⟨3832603,4095276⟩,
  ⟨3832544,4095221⟩,
  ⟨3832485,4095166⟩,
  ⟨3832426,4095110⟩,
  ⟨3832366,4095055⟩,
  ⟨3832307,4094999⟩,
  ⟨3832248,4094944⟩,
  ⟨3832189,4094888⟩,
  ⟨3832129,4094833⟩,
  ⟨3832070,4094778⟩,
  ⟨3832011,4094722⟩,
  ⟨3831952,4094667⟩,
  ⟨3831893,4094611⟩,
  ⟨3831833,4094556⟩,
  ⟨3831774,4094501⟩,
  ⟨3831715,4094445⟩,
  ⟨3831656,4094390⟩,
  ⟨3831597,4094335⟩,
  ⟨3831538,4094279⟩,
  ⟨3831479,4094224⟩,
  ⟨3831419,4094169⟩,
  ⟨3831360,4094113⟩,
  ⟨3831301,4094058⟩,
  ⟨3831242,4094003⟩,
  ⟨3831183,4093947⟩,
  ⟨3831124,4093892⟩,
  ⟨3831065,4093837⟩,
  ⟨3831006,4093781⟩
]

theorem screenB546400Block08352_08384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08352 screenB546400Boundary08384 screenB546400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8352 screenB546400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08384_08416 : List CellEndpoint := [
  ⟨3830946,4093726⟩,
  ⟨3830887,4093671⟩,
  ⟨3830828,4093616⟩,
  ⟨3830769,4093560⟩,
  ⟨3830710,4093505⟩,
  ⟨3830651,4093450⟩,
  ⟨3830592,4093395⟩,
  ⟨3830533,4093339⟩,
  ⟨3830474,4093284⟩,
  ⟨3830415,4093229⟩,
  ⟨3830356,4093174⟩,
  ⟨3830297,4093118⟩,
  ⟨3830238,4093063⟩,
  ⟨3830179,4093008⟩,
  ⟨3830120,4092953⟩,
  ⟨3830061,4092898⟩,
  ⟨3830002,4092842⟩,
  ⟨3829943,4092787⟩,
  ⟨3829884,4092732⟩,
  ⟨3829825,4092677⟩,
  ⟨3829766,4092622⟩,
  ⟨3829707,4092567⟩,
  ⟨3829648,4092511⟩,
  ⟨3829589,4092456⟩,
  ⟨3829530,4092401⟩,
  ⟨3829471,4092346⟩,
  ⟨3829412,4092291⟩,
  ⟨3829353,4092236⟩,
  ⟨3829294,4092181⟩,
  ⟨3829235,4092125⟩,
  ⟨3829176,4092070⟩,
  ⟨3829117,4092015⟩
]

theorem screenB546400Block08384_08416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08384 screenB546400Boundary08416 screenB546400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8384 screenB546400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08416_08448 : List CellEndpoint := [
  ⟨3829058,4091960⟩,
  ⟨3829000,4091905⟩,
  ⟨3828941,4091850⟩,
  ⟨3828882,4091795⟩,
  ⟨3828823,4091740⟩,
  ⟨3828764,4091685⟩,
  ⟨3828705,4091630⟩,
  ⟨3828646,4091575⟩,
  ⟨3828587,4091520⟩,
  ⟨3828529,4091464⟩,
  ⟨3828470,4091409⟩,
  ⟨3828411,4091354⟩,
  ⟨3828352,4091299⟩,
  ⟨3828293,4091244⟩,
  ⟨3828234,4091189⟩,
  ⟨3828176,4091134⟩,
  ⟨3828117,4091079⟩,
  ⟨3828058,4091024⟩,
  ⟨3827999,4090969⟩,
  ⟨3827940,4090914⟩,
  ⟨3827882,4090859⟩,
  ⟨3827823,4090804⟩,
  ⟨3827764,4090749⟩,
  ⟨3827705,4090694⟩,
  ⟨3827646,4090640⟩,
  ⟨3827588,4090585⟩,
  ⟨3827529,4090530⟩,
  ⟨3827470,4090475⟩,
  ⟨3827411,4090420⟩,
  ⟨3827353,4090365⟩,
  ⟨3827294,4090310⟩,
  ⟨3827235,4090255⟩
]

theorem screenB546400Block08416_08448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08416 screenB546400Boundary08448 screenB546400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8416 screenB546400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08448_08480 : List CellEndpoint := [
  ⟨3827177,4090200⟩,
  ⟨3827118,4090145⟩,
  ⟨3827059,4090090⟩,
  ⟨3827000,4090035⟩,
  ⟨3826942,4089980⟩,
  ⟨3826883,4089926⟩,
  ⟨3826824,4089871⟩,
  ⟨3826766,4089816⟩,
  ⟨3826707,4089761⟩,
  ⟨3826648,4089706⟩,
  ⟨3826590,4089651⟩,
  ⟨3826531,4089596⟩,
  ⟨3826472,4089542⟩,
  ⟨3826414,4089487⟩,
  ⟨3826355,4089432⟩,
  ⟨3826297,4089377⟩,
  ⟨3826238,4089322⟩,
  ⟨3826179,4089267⟩,
  ⟨3826121,4089213⟩,
  ⟨3826062,4089158⟩,
  ⟨3826004,4089103⟩,
  ⟨3825945,4089048⟩,
  ⟨3825886,4088994⟩,
  ⟨3825828,4088939⟩,
  ⟨3825769,4088884⟩,
  ⟨3825711,4088829⟩,
  ⟨3825652,4088774⟩,
  ⟨3825594,4088720⟩,
  ⟨3825535,4088665⟩,
  ⟨3825477,4088610⟩,
  ⟨3825418,4088555⟩,
  ⟨3825359,4088501⟩
]

theorem screenB546400Block08448_08480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08448 screenB546400Boundary08480 screenB546400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8448 screenB546400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08480_08512 : List CellEndpoint := [
  ⟨3825301,4088446⟩,
  ⟨3825242,4088391⟩,
  ⟨3825184,4088337⟩,
  ⟨3825125,4088282⟩,
  ⟨3825067,4088227⟩,
  ⟨3825008,4088172⟩,
  ⟨3824950,4088118⟩,
  ⟨3824891,4088063⟩,
  ⟨3824833,4088008⟩,
  ⟨3824774,4087954⟩,
  ⟨3824716,4087899⟩,
  ⟨3824658,4087844⟩,
  ⟨3824599,4087790⟩,
  ⟨3824541,4087735⟩,
  ⟨3824482,4087680⟩,
  ⟨3824424,4087626⟩,
  ⟨3824365,4087571⟩,
  ⟨3824307,4087517⟩,
  ⟨3824248,4087462⟩,
  ⟨3824190,4087407⟩,
  ⟨3824132,4087353⟩,
  ⟨3824073,4087298⟩,
  ⟨3824015,4087244⟩,
  ⟨3823956,4087189⟩,
  ⟨3823898,4087134⟩,
  ⟨3823840,4087080⟩,
  ⟨3823781,4087025⟩,
  ⟨3823723,4086971⟩,
  ⟨3823665,4086916⟩,
  ⟨3823606,4086862⟩,
  ⟨3823548,4086807⟩,
  ⟨3823489,4086752⟩
]

theorem screenB546400Block08480_08512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08480 screenB546400Boundary08512 screenB546400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8480 screenB546400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08512_08544 : List CellEndpoint := [
  ⟨3823431,4086698⟩,
  ⟨3823373,4086643⟩,
  ⟨3823314,4086589⟩,
  ⟨3823256,4086534⟩,
  ⟨3823198,4086480⟩,
  ⟨3823139,4086425⟩,
  ⟨3823081,4086371⟩,
  ⟨3823023,4086316⟩,
  ⟨3822965,4086262⟩,
  ⟨3822906,4086207⟩,
  ⟨3822848,4086153⟩,
  ⟨3822790,4086098⟩,
  ⟨3822731,4086044⟩,
  ⟨3822673,4085989⟩,
  ⟨3822615,4085935⟩,
  ⟨3822557,4085880⟩,
  ⟨3822498,4085826⟩,
  ⟨3822440,4085772⟩,
  ⟨3822382,4085717⟩,
  ⟨3822324,4085663⟩,
  ⟨3822265,4085608⟩,
  ⟨3822207,4085554⟩,
  ⟨3822149,4085499⟩,
  ⟨3822091,4085445⟩,
  ⟨3822033,4085391⟩,
  ⟨3821974,4085336⟩,
  ⟨3821916,4085282⟩,
  ⟨3821858,4085227⟩,
  ⟨3821800,4085173⟩,
  ⟨3821742,4085119⟩,
  ⟨3821683,4085064⟩,
  ⟨3821625,4085010⟩
]

theorem screenB546400Block08512_08544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08512 screenB546400Boundary08544 screenB546400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8512 screenB546400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08544_08576 : List CellEndpoint := [
  ⟨3821567,4084956⟩,
  ⟨3821509,4084901⟩,
  ⟨3821451,4084847⟩,
  ⟨3821393,4084793⟩,
  ⟨3821335,4084738⟩,
  ⟨3821276,4084684⟩,
  ⟨3821218,4084630⟩,
  ⟨3821160,4084575⟩,
  ⟨3821102,4084521⟩,
  ⟨3821044,4084467⟩,
  ⟨3820986,4084412⟩,
  ⟨3820928,4084358⟩,
  ⟨3820870,4084304⟩,
  ⟨3820812,4084250⟩,
  ⟨3820754,4084195⟩,
  ⟨3820695,4084141⟩,
  ⟨3820637,4084087⟩,
  ⟨3820579,4084032⟩,
  ⟨3820521,4083978⟩,
  ⟨3820463,4083924⟩,
  ⟨3820405,4083870⟩,
  ⟨3820347,4083815⟩,
  ⟨3820289,4083761⟩,
  ⟨3820231,4083707⟩,
  ⟨3820173,4083653⟩,
  ⟨3820115,4083599⟩,
  ⟨3820057,4083544⟩,
  ⟨3819999,4083490⟩,
  ⟨3819941,4083436⟩,
  ⟨3819883,4083382⟩,
  ⟨3819825,4083328⟩,
  ⟨3819767,4083273⟩
]

theorem screenB546400Block08544_08576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08544 screenB546400Boundary08576 screenB546400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8544 screenB546400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08576_08608 : List CellEndpoint := [
  ⟨3819709,4083219⟩,
  ⟨3819651,4083165⟩,
  ⟨3819593,4083111⟩,
  ⟨3819535,4083057⟩,
  ⟨3819477,4083003⟩,
  ⟨3819419,4082948⟩,
  ⟨3819361,4082894⟩,
  ⟨3819304,4082840⟩,
  ⟨3819246,4082786⟩,
  ⟨3819188,4082732⟩,
  ⟨3819130,4082678⟩,
  ⟨3819072,4082624⟩,
  ⟨3819014,4082570⟩,
  ⟨3818956,4082515⟩,
  ⟨3818898,4082461⟩,
  ⟨3818840,4082407⟩,
  ⟨3818782,4082353⟩,
  ⟨3818724,4082299⟩,
  ⟨3818667,4082245⟩,
  ⟨3818609,4082191⟩,
  ⟨3818551,4082137⟩,
  ⟨3818493,4082083⟩,
  ⟨3818435,4082029⟩,
  ⟨3818377,4081975⟩,
  ⟨3818319,4081921⟩,
  ⟨3818262,4081867⟩,
  ⟨3818204,4081813⟩,
  ⟨3818146,4081759⟩,
  ⟨3818088,4081705⟩,
  ⟨3818030,4081651⟩,
  ⟨3817973,4081597⟩,
  ⟨3817915,4081543⟩
]

theorem screenB546400Block08576_08608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08576 screenB546400Boundary08608 screenB546400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8576 screenB546400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08608_08640 : List CellEndpoint := [
  ⟨3817857,4081489⟩,
  ⟨3817799,4081435⟩,
  ⟨3817741,4081381⟩,
  ⟨3817684,4081327⟩,
  ⟨3817626,4081273⟩,
  ⟨3817568,4081219⟩,
  ⟨3817510,4081165⟩,
  ⟨3817453,4081111⟩,
  ⟨3817395,4081057⟩,
  ⟨3817337,4081003⟩,
  ⟨3817279,4080949⟩,
  ⟨3817222,4080895⟩,
  ⟨3817164,4080841⟩,
  ⟨3817106,4080787⟩,
  ⟨3817048,4080733⟩,
  ⟨3816991,4080679⟩,
  ⟨3816933,4080626⟩,
  ⟨3816875,4080572⟩,
  ⟨3816818,4080518⟩,
  ⟨3816760,4080464⟩,
  ⟨3816702,4080410⟩,
  ⟨3816645,4080356⟩,
  ⟨3816587,4080302⟩,
  ⟨3816529,4080248⟩,
  ⟨3816472,4080194⟩,
  ⟨3816414,4080141⟩,
  ⟨3816356,4080087⟩,
  ⟨3816299,4080033⟩,
  ⟨3816241,4079979⟩,
  ⟨3816183,4079925⟩,
  ⟨3816126,4079871⟩,
  ⟨3816068,4079818⟩
]

theorem screenB546400Block08608_08640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08608 screenB546400Boundary08640 screenB546400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8608 screenB546400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08640_08672 : List CellEndpoint := [
  ⟨3816011,4079764⟩,
  ⟨3815953,4079710⟩,
  ⟨3815895,4079656⟩,
  ⟨3815838,4079602⟩,
  ⟨3815780,4079549⟩,
  ⟨3815723,4079495⟩,
  ⟨3815665,4079441⟩,
  ⟨3815607,4079387⟩,
  ⟨3815550,4079333⟩,
  ⟨3815492,4079280⟩,
  ⟨3815435,4079226⟩,
  ⟨3815377,4079172⟩,
  ⟨3815320,4079118⟩,
  ⟨3815262,4079065⟩,
  ⟨3815205,4079011⟩,
  ⟨3815147,4078957⟩,
  ⟨3815090,4078904⟩,
  ⟨3815032,4078850⟩,
  ⟨3814975,4078796⟩,
  ⟨3814917,4078742⟩,
  ⟨3814860,4078689⟩,
  ⟨3814802,4078635⟩,
  ⟨3814745,4078581⟩,
  ⟨3814687,4078528⟩,
  ⟨3814630,4078474⟩,
  ⟨3814572,4078420⟩,
  ⟨3814515,4078367⟩,
  ⟨3814457,4078313⟩,
  ⟨3814400,4078259⟩,
  ⟨3814342,4078206⟩,
  ⟨3814285,4078152⟩,
  ⟨3814227,4078098⟩
]

theorem screenB546400Block08640_08672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08640 screenB546400Boundary08672 screenB546400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8640 screenB546400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08672_08704 : List CellEndpoint := [
  ⟨3814170,4078045⟩,
  ⟨3814113,4077991⟩,
  ⟨3814055,4077937⟩,
  ⟨3813998,4077884⟩,
  ⟨3813940,4077830⟩,
  ⟨3813883,4077777⟩,
  ⟨3813825,4077723⟩,
  ⟨3813768,4077669⟩,
  ⟨3813711,4077616⟩,
  ⟨3813653,4077562⟩,
  ⟨3813596,4077509⟩,
  ⟨3813539,4077455⟩,
  ⟨3813481,4077401⟩,
  ⟨3813424,4077348⟩,
  ⟨3813366,4077294⟩,
  ⟨3813309,4077241⟩,
  ⟨3813252,4077187⟩,
  ⟨3813194,4077134⟩,
  ⟨3813137,4077080⟩,
  ⟨3813080,4077027⟩,
  ⟨3813022,4076973⟩,
  ⟨3812965,4076920⟩,
  ⟨3812908,4076866⟩,
  ⟨3812851,4076813⟩,
  ⟨3812793,4076759⟩,
  ⟨3812736,4076706⟩,
  ⟨3812679,4076652⟩,
  ⟨3812621,4076599⟩,
  ⟨3812564,4076545⟩,
  ⟨3812507,4076492⟩,
  ⟨3812450,4076438⟩,
  ⟨3812392,4076385⟩
]

theorem screenB546400Block08672_08704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08672 screenB546400Boundary08704 screenB546400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8672 screenB546400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08704_08736 : List CellEndpoint := [
  ⟨3812335,4076331⟩,
  ⟨3812278,4076278⟩,
  ⟨3812221,4076224⟩,
  ⟨3812163,4076171⟩,
  ⟨3812106,4076117⟩,
  ⟨3812049,4076064⟩,
  ⟨3811992,4076011⟩,
  ⟨3811934,4075957⟩,
  ⟨3811877,4075904⟩,
  ⟨3811820,4075850⟩,
  ⟨3811763,4075797⟩,
  ⟨3811706,4075744⟩,
  ⟨3811648,4075690⟩,
  ⟨3811591,4075637⟩,
  ⟨3811534,4075583⟩,
  ⟨3811477,4075530⟩,
  ⟨3811420,4075477⟩,
  ⟨3811363,4075423⟩,
  ⟨3811305,4075370⟩,
  ⟨3811248,4075317⟩,
  ⟨3811191,4075263⟩,
  ⟨3811134,4075210⟩,
  ⟨3811077,4075157⟩,
  ⟨3811020,4075103⟩,
  ⟨3810963,4075050⟩,
  ⟨3810905,4074997⟩,
  ⟨3810848,4074943⟩,
  ⟨3810791,4074890⟩,
  ⟨3810734,4074837⟩,
  ⟨3810677,4074783⟩,
  ⟨3810620,4074730⟩,
  ⟨3810563,4074677⟩
]

theorem screenB546400Block08704_08736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08704 screenB546400Boundary08736 screenB546400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8704 screenB546400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08736_08768 : List CellEndpoint := [
  ⟨3810506,4074623⟩,
  ⟨3810449,4074570⟩,
  ⟨3810392,4074517⟩,
  ⟨3810334,4074464⟩,
  ⟨3810277,4074410⟩,
  ⟨3810220,4074357⟩,
  ⟨3810163,4074304⟩,
  ⟨3810106,4074251⟩,
  ⟨3810049,4074197⟩,
  ⟨3809992,4074144⟩,
  ⟨3809935,4074091⟩,
  ⟨3809878,4074038⟩,
  ⟨3809821,4073984⟩,
  ⟨3809764,4073931⟩,
  ⟨3809707,4073878⟩,
  ⟨3809650,4073825⟩,
  ⟨3809593,4073772⟩,
  ⟨3809536,4073718⟩,
  ⟨3809479,4073665⟩,
  ⟨3809422,4073612⟩,
  ⟨3809365,4073559⟩,
  ⟨3809308,4073506⟩,
  ⟨3809251,4073453⟩,
  ⟨3809194,4073399⟩,
  ⟨3809137,4073346⟩,
  ⟨3809081,4073293⟩,
  ⟨3809024,4073240⟩,
  ⟨3808967,4073187⟩,
  ⟨3808910,4073134⟩,
  ⟨3808853,4073081⟩,
  ⟨3808796,4073027⟩,
  ⟨3808739,4072974⟩
]

theorem screenB546400Block08736_08768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08736 screenB546400Boundary08768 screenB546400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8736 screenB546400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08768_08800 : List CellEndpoint := [
  ⟨3808682,4072921⟩,
  ⟨3808625,4072868⟩,
  ⟨3808568,4072815⟩,
  ⟨3808511,4072762⟩,
  ⟨3808454,4072709⟩,
  ⟨3808398,4072656⟩,
  ⟨3808341,4072603⟩,
  ⟨3808284,4072550⟩,
  ⟨3808227,4072497⟩,
  ⟨3808170,4072444⟩,
  ⟨3808113,4072390⟩,
  ⟨3808056,4072337⟩,
  ⟨3808000,4072284⟩,
  ⟨3807943,4072231⟩,
  ⟨3807886,4072178⟩,
  ⟨3807829,4072125⟩,
  ⟨3807772,4072072⟩,
  ⟨3807716,4072019⟩,
  ⟨3807659,4071966⟩,
  ⟨3807602,4071913⟩,
  ⟨3807545,4071860⟩,
  ⟨3807488,4071807⟩,
  ⟨3807432,4071754⟩,
  ⟨3807375,4071701⟩,
  ⟨3807318,4071648⟩,
  ⟨3807261,4071595⟩,
  ⟨3807204,4071542⟩,
  ⟨3807148,4071489⟩,
  ⟨3807091,4071436⟩,
  ⟨3807034,4071383⟩,
  ⟨3806977,4071330⟩,
  ⟨3806921,4071278⟩
]

theorem screenB546400Block08768_08800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08768 screenB546400Boundary08800 screenB546400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8768 screenB546400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08800_08832 : List CellEndpoint := [
  ⟨3806864,4071225⟩,
  ⟨3806807,4071172⟩,
  ⟨3806751,4071119⟩,
  ⟨3806694,4071066⟩,
  ⟨3806637,4071013⟩,
  ⟨3806580,4070960⟩,
  ⟨3806524,4070907⟩,
  ⟨3806467,4070854⟩,
  ⟨3806410,4070801⟩,
  ⟨3806354,4070748⟩,
  ⟨3806297,4070696⟩,
  ⟨3806240,4070643⟩,
  ⟨3806184,4070590⟩,
  ⟨3806127,4070537⟩,
  ⟨3806070,4070484⟩,
  ⟨3806014,4070431⟩,
  ⟨3805957,4070378⟩,
  ⟨3805900,4070326⟩,
  ⟨3805844,4070273⟩,
  ⟨3805787,4070220⟩,
  ⟨3805730,4070167⟩,
  ⟨3805674,4070114⟩,
  ⟨3805617,4070061⟩,
  ⟨3805561,4070009⟩,
  ⟨3805504,4069956⟩,
  ⟨3805447,4069903⟩,
  ⟨3805391,4069850⟩,
  ⟨3805334,4069797⟩,
  ⟨3805278,4069745⟩,
  ⟨3805221,4069692⟩,
  ⟨3805165,4069639⟩,
  ⟨3805108,4069586⟩
]

theorem screenB546400Block08800_08832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08800 screenB546400Boundary08832 screenB546400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8800 screenB546400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08832_08864 : List CellEndpoint := [
  ⟨3805051,4069533⟩,
  ⟨3804995,4069481⟩,
  ⟨3804938,4069428⟩,
  ⟨3804882,4069375⟩,
  ⟨3804825,4069322⟩,
  ⟨3804769,4069270⟩,
  ⟨3804712,4069217⟩,
  ⟨3804656,4069164⟩,
  ⟨3804599,4069112⟩,
  ⟨3804543,4069059⟩,
  ⟨3804486,4069006⟩,
  ⟨3804430,4068953⟩,
  ⟨3804373,4068901⟩,
  ⟨3804317,4068848⟩,
  ⟨3804260,4068795⟩,
  ⟨3804204,4068743⟩,
  ⟨3804147,4068690⟩,
  ⟨3804091,4068637⟩,
  ⟨3804034,4068585⟩,
  ⟨3803978,4068532⟩,
  ⟨3803921,4068479⟩,
  ⟨3803865,4068427⟩,
  ⟨3803808,4068374⟩,
  ⟨3803752,4068321⟩,
  ⟨3803696,4068269⟩,
  ⟨3803639,4068216⟩,
  ⟨3803583,4068163⟩,
  ⟨3803526,4068111⟩,
  ⟨3803470,4068058⟩,
  ⟨3803413,4068006⟩,
  ⟨3803357,4067953⟩,
  ⟨3803301,4067900⟩
]

theorem screenB546400Block08832_08864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08832 screenB546400Boundary08864 screenB546400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8832 screenB546400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08864_08896 : List CellEndpoint := [
  ⟨3803244,4067848⟩,
  ⟨3803188,4067795⟩,
  ⟨3803132,4067743⟩,
  ⟨3803075,4067690⟩,
  ⟨3803019,4067638⟩,
  ⟨3802962,4067585⟩,
  ⟨3802906,4067532⟩,
  ⟨3802850,4067480⟩,
  ⟨3802793,4067427⟩,
  ⟨3802737,4067375⟩,
  ⟨3802681,4067322⟩,
  ⟨3802624,4067270⟩,
  ⟨3802568,4067217⟩,
  ⟨3802512,4067165⟩,
  ⟨3802455,4067112⟩,
  ⟨3802399,4067060⟩,
  ⟨3802343,4067007⟩,
  ⟨3802287,4066955⟩,
  ⟨3802230,4066902⟩,
  ⟨3802174,4066850⟩,
  ⟨3802118,4066797⟩,
  ⟨3802061,4066745⟩,
  ⟨3802005,4066692⟩,
  ⟨3801949,4066640⟩,
  ⟨3801893,4066587⟩,
  ⟨3801836,4066535⟩,
  ⟨3801780,4066482⟩,
  ⟨3801724,4066430⟩,
  ⟨3801668,4066377⟩,
  ⟨3801611,4066325⟩,
  ⟨3801555,4066273⟩,
  ⟨3801499,4066220⟩
]

theorem screenB546400Block08864_08896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08864 screenB546400Boundary08896 screenB546400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8864 screenB546400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08896_08928 : List CellEndpoint := [
  ⟨3801443,4066168⟩,
  ⟨3801387,4066115⟩,
  ⟨3801330,4066063⟩,
  ⟨3801274,4066010⟩,
  ⟨3801218,4065958⟩,
  ⟨3801162,4065906⟩,
  ⟨3801106,4065853⟩,
  ⟨3801049,4065801⟩,
  ⟨3800993,4065748⟩,
  ⟨3800937,4065696⟩,
  ⟨3800881,4065644⟩,
  ⟨3800825,4065591⟩,
  ⟨3800769,4065539⟩,
  ⟨3800712,4065487⟩,
  ⟨3800656,4065434⟩,
  ⟨3800600,4065382⟩,
  ⟨3800544,4065330⟩,
  ⟨3800488,4065277⟩,
  ⟨3800432,4065225⟩,
  ⟨3800376,4065173⟩,
  ⟨3800319,4065120⟩,
  ⟨3800263,4065068⟩,
  ⟨3800207,4065016⟩,
  ⟨3800151,4064963⟩,
  ⟨3800095,4064911⟩,
  ⟨3800039,4064859⟩,
  ⟨3799983,4064806⟩,
  ⟨3799927,4064754⟩,
  ⟨3799871,4064702⟩,
  ⟨3799815,4064650⟩,
  ⟨3799759,4064597⟩,
  ⟨3799703,4064545⟩
]

theorem screenB546400Block08896_08928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08896 screenB546400Boundary08928 screenB546400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8896 screenB546400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08928_08960 : List CellEndpoint := [
  ⟨3799647,4064493⟩,
  ⟨3799590,4064441⟩,
  ⟨3799534,4064388⟩,
  ⟨3799478,4064336⟩,
  ⟨3799422,4064284⟩,
  ⟨3799366,4064232⟩,
  ⟨3799310,4064179⟩,
  ⟨3799254,4064127⟩,
  ⟨3799198,4064075⟩,
  ⟨3799142,4064023⟩,
  ⟨3799086,4063971⟩,
  ⟨3799030,4063918⟩,
  ⟨3798974,4063866⟩,
  ⟨3798918,4063814⟩,
  ⟨3798862,4063762⟩,
  ⟨3798806,4063710⟩,
  ⟨3798750,4063658⟩,
  ⟨3798695,4063605⟩,
  ⟨3798639,4063553⟩,
  ⟨3798583,4063501⟩,
  ⟨3798527,4063449⟩,
  ⟨3798471,4063397⟩,
  ⟨3798415,4063345⟩,
  ⟨3798359,4063292⟩,
  ⟨3798303,4063240⟩,
  ⟨3798247,4063188⟩,
  ⟨3798191,4063136⟩,
  ⟨3798135,4063084⟩,
  ⟨3798079,4063032⟩,
  ⟨3798023,4062980⟩,
  ⟨3797967,4062928⟩,
  ⟨3797912,4062876⟩
]

theorem screenB546400Block08928_08960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08928 screenB546400Boundary08960 screenB546400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8928 screenB546400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08960_08992 : List CellEndpoint := [
  ⟨3797856,4062823⟩,
  ⟨3797800,4062771⟩,
  ⟨3797744,4062719⟩,
  ⟨3797688,4062667⟩,
  ⟨3797632,4062615⟩,
  ⟨3797576,4062563⟩,
  ⟨3797520,4062511⟩,
  ⟨3797465,4062459⟩,
  ⟨3797409,4062407⟩,
  ⟨3797353,4062355⟩,
  ⟨3797297,4062303⟩,
  ⟨3797241,4062251⟩,
  ⟨3797185,4062199⟩,
  ⟨3797130,4062147⟩,
  ⟨3797074,4062095⟩,
  ⟨3797018,4062043⟩,
  ⟨3796962,4061991⟩,
  ⟨3796906,4061939⟩,
  ⟨3796851,4061887⟩,
  ⟨3796795,4061835⟩,
  ⟨3796739,4061783⟩,
  ⟨3796683,4061731⟩,
  ⟨3796628,4061679⟩,
  ⟨3796572,4061627⟩,
  ⟨3796516,4061575⟩,
  ⟨3796460,4061523⟩,
  ⟨3796405,4061471⟩,
  ⟨3796349,4061419⟩,
  ⟨3796293,4061367⟩,
  ⟨3796237,4061315⟩,
  ⟨3796182,4061263⟩,
  ⟨3796126,4061211⟩
]

theorem screenB546400Block08960_08992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08960 screenB546400Boundary08992 screenB546400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8960 screenB546400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08992_09024 : List CellEndpoint := [
  ⟨3796070,4061159⟩,
  ⟨3796014,4061107⟩,
  ⟨3795959,4061056⟩,
  ⟨3795903,4061004⟩,
  ⟨3795847,4060952⟩,
  ⟨3795792,4060900⟩,
  ⟨3795736,4060848⟩,
  ⟨3795680,4060796⟩,
  ⟨3795625,4060744⟩,
  ⟨3795569,4060692⟩,
  ⟨3795513,4060640⟩,
  ⟨3795458,4060589⟩,
  ⟨3795402,4060537⟩,
  ⟨3795346,4060485⟩,
  ⟨3795291,4060433⟩,
  ⟨3795235,4060381⟩,
  ⟨3795180,4060329⟩,
  ⟨3795124,4060278⟩,
  ⟨3795068,4060226⟩,
  ⟨3795013,4060174⟩,
  ⟨3794957,4060122⟩,
  ⟨3794901,4060070⟩,
  ⟨3794846,4060018⟩,
  ⟨3794790,4059967⟩,
  ⟨3794735,4059915⟩,
  ⟨3794679,4059863⟩,
  ⟨3794623,4059811⟩,
  ⟨3794568,4059759⟩,
  ⟨3794512,4059708⟩,
  ⟨3794457,4059656⟩,
  ⟨3794401,4059604⟩,
  ⟨3794346,4059552⟩
]

theorem screenB546400Block08992_09024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08992 screenB546400Boundary09024 screenB546400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8992 screenB546400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09024_09056 : List CellEndpoint := [
  ⟨3794290,4059501⟩,
  ⟨3794234,4059449⟩,
  ⟨3794179,4059397⟩,
  ⟨3794123,4059345⟩,
  ⟨3794068,4059294⟩,
  ⟨3794012,4059242⟩,
  ⟨3793957,4059190⟩,
  ⟨3793901,4059138⟩,
  ⟨3793846,4059087⟩,
  ⟨3793790,4059035⟩,
  ⟨3793735,4058983⟩,
  ⟨3793679,4058932⟩,
  ⟨3793624,4058880⟩,
  ⟨3793568,4058828⟩,
  ⟨3793513,4058777⟩,
  ⟨3793457,4058725⟩,
  ⟨3793402,4058673⟩,
  ⟨3793346,4058622⟩,
  ⟨3793291,4058570⟩,
  ⟨3793235,4058518⟩,
  ⟨3793180,4058467⟩,
  ⟨3793125,4058415⟩,
  ⟨3793069,4058363⟩,
  ⟨3793014,4058312⟩,
  ⟨3792958,4058260⟩,
  ⟨3792903,4058208⟩,
  ⟨3792847,4058157⟩,
  ⟨3792792,4058105⟩,
  ⟨3792737,4058054⟩,
  ⟨3792681,4058002⟩,
  ⟨3792626,4057950⟩,
  ⟨3792570,4057899⟩
]

theorem screenB546400Block09024_09056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09024 screenB546400Boundary09056 screenB546400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9024 screenB546400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09056_09088 : List CellEndpoint := [
  ⟨3792515,4057847⟩,
  ⟨3792460,4057796⟩,
  ⟨3792404,4057744⟩,
  ⟨3792349,4057692⟩,
  ⟨3792294,4057641⟩,
  ⟨3792238,4057589⟩,
  ⟨3792183,4057538⟩,
  ⟨3792128,4057486⟩,
  ⟨3792072,4057435⟩,
  ⟨3792017,4057383⟩,
  ⟨3791961,4057331⟩,
  ⟨3791906,4057280⟩,
  ⟨3791851,4057228⟩,
  ⟨3791795,4057177⟩,
  ⟨3791740,4057125⟩,
  ⟨3791685,4057074⟩,
  ⟨3791630,4057022⟩,
  ⟨3791574,4056971⟩,
  ⟨3791519,4056919⟩,
  ⟨3791464,4056868⟩,
  ⟨3791408,4056816⟩,
  ⟨3791353,4056765⟩,
  ⟨3791298,4056713⟩,
  ⟨3791243,4056662⟩,
  ⟨3791187,4056610⟩,
  ⟨3791132,4056559⟩,
  ⟨3791077,4056507⟩,
  ⟨3791022,4056456⟩,
  ⟨3790966,4056405⟩,
  ⟨3790911,4056353⟩,
  ⟨3790856,4056302⟩,
  ⟨3790801,4056250⟩
]

theorem screenB546400Block09056_09088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09056 screenB546400Boundary09088 screenB546400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9056 screenB546400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09088_09120 : List CellEndpoint := [
  ⟨3790745,4056199⟩,
  ⟨3790690,4056147⟩,
  ⟨3790635,4056096⟩,
  ⟨3790580,4056045⟩,
  ⟨3790524,4055993⟩,
  ⟨3790469,4055942⟩,
  ⟨3790414,4055890⟩,
  ⟨3790359,4055839⟩,
  ⟨3790304,4055788⟩,
  ⟨3790249,4055736⟩,
  ⟨3790193,4055685⟩,
  ⟨3790138,4055633⟩,
  ⟨3790083,4055582⟩,
  ⟨3790028,4055531⟩,
  ⟨3789973,4055479⟩,
  ⟨3789918,4055428⟩,
  ⟨3789862,4055377⟩,
  ⟨3789807,4055325⟩,
  ⟨3789752,4055274⟩,
  ⟨3789697,4055223⟩,
  ⟨3789642,4055171⟩,
  ⟨3789587,4055120⟩,
  ⟨3789532,4055069⟩,
  ⟨3789477,4055017⟩,
  ⟨3789421,4054966⟩,
  ⟨3789366,4054915⟩,
  ⟨3789311,4054863⟩,
  ⟨3789256,4054812⟩,
  ⟨3789201,4054761⟩,
  ⟨3789146,4054710⟩,
  ⟨3789091,4054658⟩,
  ⟨3789036,4054607⟩
]

theorem screenB546400Block09088_09120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09088 screenB546400Boundary09120 screenB546400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9088 screenB546400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09120_09152 : List CellEndpoint := [
  ⟨3788981,4054556⟩,
  ⟨3788926,4054504⟩,
  ⟨3788871,4054453⟩,
  ⟨3788816,4054402⟩,
  ⟨3788761,4054351⟩,
  ⟨3788706,4054299⟩,
  ⟨3788651,4054248⟩,
  ⟨3788595,4054197⟩,
  ⟨3788540,4054146⟩,
  ⟨3788485,4054095⟩,
  ⟨3788430,4054043⟩,
  ⟨3788375,4053992⟩,
  ⟨3788320,4053941⟩,
  ⟨3788265,4053890⟩,
  ⟨3788210,4053838⟩,
  ⟨3788155,4053787⟩,
  ⟨3788100,4053736⟩,
  ⟨3788045,4053685⟩,
  ⟨3787991,4053634⟩,
  ⟨3787936,4053583⟩,
  ⟨3787881,4053531⟩,
  ⟨3787826,4053480⟩,
  ⟨3787771,4053429⟩,
  ⟨3787716,4053378⟩,
  ⟨3787661,4053327⟩,
  ⟨3787606,4053276⟩,
  ⟨3787551,4053224⟩,
  ⟨3787496,4053173⟩,
  ⟨3787441,4053122⟩,
  ⟨3787386,4053071⟩,
  ⟨3787331,4053020⟩,
  ⟨3787276,4052969⟩
]

theorem screenB546400Block09120_09152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09120 screenB546400Boundary09152 screenB546400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9120 screenB546400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09152_09184 : List CellEndpoint := [
  ⟨3787221,4052918⟩,
  ⟨3787166,4052867⟩,
  ⟨3787112,4052816⟩,
  ⟨3787057,4052764⟩,
  ⟨3787002,4052713⟩,
  ⟨3786947,4052662⟩,
  ⟨3786892,4052611⟩,
  ⟨3786837,4052560⟩,
  ⟨3786782,4052509⟩,
  ⟨3786727,4052458⟩,
  ⟨3786673,4052407⟩,
  ⟨3786618,4052356⟩,
  ⟨3786563,4052305⟩,
  ⟨3786508,4052254⟩,
  ⟨3786453,4052203⟩,
  ⟨3786398,4052152⟩,
  ⟨3786344,4052101⟩,
  ⟨3786289,4052050⟩,
  ⟨3786234,4051999⟩,
  ⟨3786179,4051948⟩,
  ⟨3786124,4051897⟩,
  ⟨3786070,4051846⟩,
  ⟨3786015,4051795⟩,
  ⟨3785960,4051744⟩,
  ⟨3785905,4051693⟩,
  ⟨3785850,4051642⟩,
  ⟨3785796,4051591⟩,
  ⟨3785741,4051540⟩,
  ⟨3785686,4051489⟩,
  ⟨3785631,4051438⟩,
  ⟨3785577,4051387⟩,
  ⟨3785522,4051336⟩
]

theorem screenB546400Block09152_09184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09152 screenB546400Boundary09184 screenB546400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9152 screenB546400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows09184_09216 : List CellEndpoint := [
  ⟨3785467,4051285⟩,
  ⟨3785412,4051234⟩,
  ⟨3785358,4051183⟩,
  ⟨3785303,4051132⟩,
  ⟨3785248,4051081⟩,
  ⟨3785193,4051030⟩,
  ⟨3785139,4050979⟩,
  ⟨3785084,4050928⟩,
  ⟨3785029,4050878⟩,
  ⟨3784975,4050827⟩,
  ⟨3784920,4050776⟩,
  ⟨3784865,4050725⟩,
  ⟨3784811,4050674⟩,
  ⟨3784756,4050623⟩,
  ⟨3784701,4050572⟩,
  ⟨3784646,4050521⟩,
  ⟨3784592,4050470⟩,
  ⟨3784537,4050420⟩,
  ⟨3784483,4050369⟩,
  ⟨3784428,4050318⟩,
  ⟨3784373,4050267⟩,
  ⟨3784319,4050216⟩,
  ⟨3784264,4050165⟩,
  ⟨3784209,4050114⟩,
  ⟨3784155,4050064⟩,
  ⟨3784100,4050013⟩,
  ⟨3784045,4049962⟩,
  ⟨3783991,4049911⟩,
  ⟨3783936,4049860⟩,
  ⟨3783882,4049810⟩,
  ⟨3783827,4049759⟩,
  ⟨3783772,4049708⟩
]

theorem screenB546400Block09184_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09184 screenB546400Boundary09216 screenB546400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 9184 screenB546400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08192_08256 : List CellEndpoint := screenB546400Rows08192_08224++screenB546400Rows08224_08256
theorem screenB546400Block08192_08256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary08256 screenB546400Rows08192_08256 :=
  screenB546400Block08192_08224.append screenB546400Block08224_08256

def screenB546400Rows08256_08320 : List CellEndpoint := screenB546400Rows08256_08288++screenB546400Rows08288_08320
theorem screenB546400Block08256_08320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08256 screenB546400Boundary08320 screenB546400Rows08256_08320 :=
  screenB546400Block08256_08288.append screenB546400Block08288_08320

def screenB546400Rows08192_08320 : List CellEndpoint := screenB546400Rows08192_08256++screenB546400Rows08256_08320
theorem screenB546400Block08192_08320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary08320 screenB546400Rows08192_08320 :=
  screenB546400Block08192_08256.append screenB546400Block08256_08320

def screenB546400Rows08320_08384 : List CellEndpoint := screenB546400Rows08320_08352++screenB546400Rows08352_08384
theorem screenB546400Block08320_08384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08320 screenB546400Boundary08384 screenB546400Rows08320_08384 :=
  screenB546400Block08320_08352.append screenB546400Block08352_08384

def screenB546400Rows08384_08448 : List CellEndpoint := screenB546400Rows08384_08416++screenB546400Rows08416_08448
theorem screenB546400Block08384_08448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08384 screenB546400Boundary08448 screenB546400Rows08384_08448 :=
  screenB546400Block08384_08416.append screenB546400Block08416_08448

def screenB546400Rows08320_08448 : List CellEndpoint := screenB546400Rows08320_08384++screenB546400Rows08384_08448
theorem screenB546400Block08320_08448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08320 screenB546400Boundary08448 screenB546400Rows08320_08448 :=
  screenB546400Block08320_08384.append screenB546400Block08384_08448

def screenB546400Rows08192_08448 : List CellEndpoint := screenB546400Rows08192_08320++screenB546400Rows08320_08448
theorem screenB546400Block08192_08448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary08448 screenB546400Rows08192_08448 :=
  screenB546400Block08192_08320.append screenB546400Block08320_08448

def screenB546400Rows08448_08512 : List CellEndpoint := screenB546400Rows08448_08480++screenB546400Rows08480_08512
theorem screenB546400Block08448_08512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08448 screenB546400Boundary08512 screenB546400Rows08448_08512 :=
  screenB546400Block08448_08480.append screenB546400Block08480_08512

def screenB546400Rows08512_08576 : List CellEndpoint := screenB546400Rows08512_08544++screenB546400Rows08544_08576
theorem screenB546400Block08512_08576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08512 screenB546400Boundary08576 screenB546400Rows08512_08576 :=
  screenB546400Block08512_08544.append screenB546400Block08544_08576

def screenB546400Rows08448_08576 : List CellEndpoint := screenB546400Rows08448_08512++screenB546400Rows08512_08576
theorem screenB546400Block08448_08576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08448 screenB546400Boundary08576 screenB546400Rows08448_08576 :=
  screenB546400Block08448_08512.append screenB546400Block08512_08576

def screenB546400Rows08576_08640 : List CellEndpoint := screenB546400Rows08576_08608++screenB546400Rows08608_08640
theorem screenB546400Block08576_08640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08576 screenB546400Boundary08640 screenB546400Rows08576_08640 :=
  screenB546400Block08576_08608.append screenB546400Block08608_08640

def screenB546400Rows08640_08704 : List CellEndpoint := screenB546400Rows08640_08672++screenB546400Rows08672_08704
theorem screenB546400Block08640_08704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08640 screenB546400Boundary08704 screenB546400Rows08640_08704 :=
  screenB546400Block08640_08672.append screenB546400Block08672_08704

def screenB546400Rows08576_08704 : List CellEndpoint := screenB546400Rows08576_08640++screenB546400Rows08640_08704
theorem screenB546400Block08576_08704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08576 screenB546400Boundary08704 screenB546400Rows08576_08704 :=
  screenB546400Block08576_08640.append screenB546400Block08640_08704

def screenB546400Rows08448_08704 : List CellEndpoint := screenB546400Rows08448_08576++screenB546400Rows08576_08704
theorem screenB546400Block08448_08704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08448 screenB546400Boundary08704 screenB546400Rows08448_08704 :=
  screenB546400Block08448_08576.append screenB546400Block08576_08704

def screenB546400Rows08192_08704 : List CellEndpoint := screenB546400Rows08192_08448++screenB546400Rows08448_08704
theorem screenB546400Block08192_08704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary08704 screenB546400Rows08192_08704 :=
  screenB546400Block08192_08448.append screenB546400Block08448_08704

def screenB546400Rows08704_08768 : List CellEndpoint := screenB546400Rows08704_08736++screenB546400Rows08736_08768
theorem screenB546400Block08704_08768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08704 screenB546400Boundary08768 screenB546400Rows08704_08768 :=
  screenB546400Block08704_08736.append screenB546400Block08736_08768

def screenB546400Rows08768_08832 : List CellEndpoint := screenB546400Rows08768_08800++screenB546400Rows08800_08832
theorem screenB546400Block08768_08832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08768 screenB546400Boundary08832 screenB546400Rows08768_08832 :=
  screenB546400Block08768_08800.append screenB546400Block08800_08832

def screenB546400Rows08704_08832 : List CellEndpoint := screenB546400Rows08704_08768++screenB546400Rows08768_08832
theorem screenB546400Block08704_08832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08704 screenB546400Boundary08832 screenB546400Rows08704_08832 :=
  screenB546400Block08704_08768.append screenB546400Block08768_08832

def screenB546400Rows08832_08896 : List CellEndpoint := screenB546400Rows08832_08864++screenB546400Rows08864_08896
theorem screenB546400Block08832_08896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08832 screenB546400Boundary08896 screenB546400Rows08832_08896 :=
  screenB546400Block08832_08864.append screenB546400Block08864_08896

def screenB546400Rows08896_08960 : List CellEndpoint := screenB546400Rows08896_08928++screenB546400Rows08928_08960
theorem screenB546400Block08896_08960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08896 screenB546400Boundary08960 screenB546400Rows08896_08960 :=
  screenB546400Block08896_08928.append screenB546400Block08928_08960

def screenB546400Rows08832_08960 : List CellEndpoint := screenB546400Rows08832_08896++screenB546400Rows08896_08960
theorem screenB546400Block08832_08960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08832 screenB546400Boundary08960 screenB546400Rows08832_08960 :=
  screenB546400Block08832_08896.append screenB546400Block08896_08960

def screenB546400Rows08704_08960 : List CellEndpoint := screenB546400Rows08704_08832++screenB546400Rows08832_08960
theorem screenB546400Block08704_08960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08704 screenB546400Boundary08960 screenB546400Rows08704_08960 :=
  screenB546400Block08704_08832.append screenB546400Block08832_08960

def screenB546400Rows08960_09024 : List CellEndpoint := screenB546400Rows08960_08992++screenB546400Rows08992_09024
theorem screenB546400Block08960_09024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08960 screenB546400Boundary09024 screenB546400Rows08960_09024 :=
  screenB546400Block08960_08992.append screenB546400Block08992_09024

def screenB546400Rows09024_09088 : List CellEndpoint := screenB546400Rows09024_09056++screenB546400Rows09056_09088
theorem screenB546400Block09024_09088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09024 screenB546400Boundary09088 screenB546400Rows09024_09088 :=
  screenB546400Block09024_09056.append screenB546400Block09056_09088

def screenB546400Rows08960_09088 : List CellEndpoint := screenB546400Rows08960_09024++screenB546400Rows09024_09088
theorem screenB546400Block08960_09088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08960 screenB546400Boundary09088 screenB546400Rows08960_09088 :=
  screenB546400Block08960_09024.append screenB546400Block09024_09088

def screenB546400Rows09088_09152 : List CellEndpoint := screenB546400Rows09088_09120++screenB546400Rows09120_09152
theorem screenB546400Block09088_09152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09088 screenB546400Boundary09152 screenB546400Rows09088_09152 :=
  screenB546400Block09088_09120.append screenB546400Block09120_09152

def screenB546400Rows09152_09216 : List CellEndpoint := screenB546400Rows09152_09184++screenB546400Rows09184_09216
theorem screenB546400Block09152_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09152 screenB546400Boundary09216 screenB546400Rows09152_09216 :=
  screenB546400Block09152_09184.append screenB546400Block09184_09216

def screenB546400Rows09088_09216 : List CellEndpoint := screenB546400Rows09088_09152++screenB546400Rows09152_09216
theorem screenB546400Block09088_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary09088 screenB546400Boundary09216 screenB546400Rows09088_09216 :=
  screenB546400Block09088_09152.append screenB546400Block09152_09216

def screenB546400Rows08960_09216 : List CellEndpoint := screenB546400Rows08960_09088++screenB546400Rows09088_09216
theorem screenB546400Block08960_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08960 screenB546400Boundary09216 screenB546400Rows08960_09216 :=
  screenB546400Block08960_09088.append screenB546400Block09088_09216

def screenB546400Rows08704_09216 : List CellEndpoint := screenB546400Rows08704_08960++screenB546400Rows08960_09216
theorem screenB546400Block08704_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08704 screenB546400Boundary09216 screenB546400Rows08704_09216 :=
  screenB546400Block08704_08960.append screenB546400Block08960_09216

def screenB546400Rows08192_09216 : List CellEndpoint := screenB546400Rows08192_08704++screenB546400Rows08704_09216
theorem screenB546400Block08192_09216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary09216 screenB546400Rows08192_09216 :=
  screenB546400Block08192_08704.append screenB546400Block08704_09216

end V8.RealModel.ScreenGrid
