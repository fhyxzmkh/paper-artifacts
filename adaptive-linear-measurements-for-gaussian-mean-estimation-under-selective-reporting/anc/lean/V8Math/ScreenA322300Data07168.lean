import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows07168_07200 : List CellEndpoint := [
  ⟨3769822,4035906⟩,
  ⟨3769753,4035841⟩,
  ⟨3769683,4035775⟩,
  ⟨3769613,4035710⟩,
  ⟨3769543,4035645⟩,
  ⟨3769473,4035579⟩,
  ⟨3769404,4035514⟩,
  ⟨3769334,4035448⟩,
  ⟨3769264,4035383⟩,
  ⟨3769194,4035317⟩,
  ⟨3769124,4035252⟩,
  ⟨3769055,4035186⟩,
  ⟨3768985,4035121⟩,
  ⟨3768915,4035056⟩,
  ⟨3768846,4034990⟩,
  ⟨3768776,4034925⟩,
  ⟨3768706,4034860⟩,
  ⟨3768636,4034794⟩,
  ⟨3768567,4034729⟩,
  ⟨3768497,4034663⟩,
  ⟨3768427,4034598⟩,
  ⟨3768358,4034533⟩,
  ⟨3768288,4034467⟩,
  ⟨3768218,4034402⟩,
  ⟨3768149,4034337⟩,
  ⟨3768079,4034272⟩,
  ⟨3768009,4034206⟩,
  ⟨3767940,4034141⟩,
  ⟨3767870,4034076⟩,
  ⟨3767801,4034010⟩,
  ⟨3767731,4033945⟩,
  ⟨3767661,4033880⟩
]

theorem screenA322300Block07168_07200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary07200 screenA322300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7168 screenA322300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07200_07232 : List CellEndpoint := [
  ⟨3767592,4033815⟩,
  ⟨3767522,4033749⟩,
  ⟨3767453,4033684⟩,
  ⟨3767383,4033619⟩,
  ⟨3767314,4033554⟩,
  ⟨3767244,4033489⟩,
  ⟨3767175,4033423⟩,
  ⟨3767105,4033358⟩,
  ⟨3767036,4033293⟩,
  ⟨3766966,4033228⟩,
  ⟨3766897,4033163⟩,
  ⟨3766827,4033098⟩,
  ⟨3766758,4033032⟩,
  ⟨3766688,4032967⟩,
  ⟨3766619,4032902⟩,
  ⟨3766549,4032837⟩,
  ⟨3766480,4032772⟩,
  ⟨3766410,4032707⟩,
  ⟨3766341,4032642⟩,
  ⟨3766271,4032577⟩,
  ⟨3766202,4032512⟩,
  ⟨3766133,4032446⟩,
  ⟨3766063,4032381⟩,
  ⟨3765994,4032316⟩,
  ⟨3765925,4032251⟩,
  ⟨3765855,4032186⟩,
  ⟨3765786,4032121⟩,
  ⟨3765716,4032056⟩,
  ⟨3765647,4031991⟩,
  ⟨3765578,4031926⟩,
  ⟨3765508,4031861⟩,
  ⟨3765439,4031796⟩
]

theorem screenA322300Block07200_07232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07200 screenA322300Boundary07232 screenA322300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7200 screenA322300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07232_07264 : List CellEndpoint := [
  ⟨3765370,4031731⟩,
  ⟨3765301,4031666⟩,
  ⟨3765231,4031601⟩,
  ⟨3765162,4031536⟩,
  ⟨3765093,4031471⟩,
  ⟨3765023,4031406⟩,
  ⟨3764954,4031341⟩,
  ⟨3764885,4031276⟩,
  ⟨3764816,4031212⟩,
  ⟨3764746,4031147⟩,
  ⟨3764677,4031082⟩,
  ⟨3764608,4031017⟩,
  ⟨3764539,4030952⟩,
  ⟨3764470,4030887⟩,
  ⟨3764400,4030822⟩,
  ⟨3764331,4030757⟩,
  ⟨3764262,4030693⟩,
  ⟨3764193,4030628⟩,
  ⟨3764124,4030563⟩,
  ⟨3764055,4030498⟩,
  ⟨3763985,4030433⟩,
  ⟨3763916,4030368⟩,
  ⟨3763847,4030304⟩,
  ⟨3763778,4030239⟩,
  ⟨3763709,4030174⟩,
  ⟨3763640,4030109⟩,
  ⟨3763571,4030044⟩,
  ⟨3763502,4029980⟩,
  ⟨3763433,4029915⟩,
  ⟨3763364,4029850⟩,
  ⟨3763294,4029785⟩,
  ⟨3763225,4029721⟩
]

theorem screenA322300Block07232_07264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07232 screenA322300Boundary07264 screenA322300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7232 screenA322300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07264_07296 : List CellEndpoint := [
  ⟨3763156,4029656⟩,
  ⟨3763087,4029591⟩,
  ⟨3763018,4029526⟩,
  ⟨3762949,4029462⟩,
  ⟨3762880,4029397⟩,
  ⟨3762811,4029332⟩,
  ⟨3762742,4029268⟩,
  ⟨3762673,4029203⟩,
  ⟨3762604,4029138⟩,
  ⟨3762535,4029074⟩,
  ⟨3762466,4029009⟩,
  ⟨3762397,4028944⟩,
  ⟨3762328,4028880⟩,
  ⟨3762260,4028815⟩,
  ⟨3762191,4028751⟩,
  ⟨3762122,4028686⟩,
  ⟨3762053,4028621⟩,
  ⟨3761984,4028557⟩,
  ⟨3761915,4028492⟩,
  ⟨3761846,4028428⟩,
  ⟨3761777,4028363⟩,
  ⟨3761708,4028298⟩,
  ⟨3761639,4028234⟩,
  ⟨3761571,4028169⟩,
  ⟨3761502,4028105⟩,
  ⟨3761433,4028040⟩,
  ⟨3761364,4027976⟩,
  ⟨3761295,4027911⟩,
  ⟨3761226,4027847⟩,
  ⟨3761158,4027782⟩,
  ⟨3761089,4027718⟩,
  ⟨3761020,4027653⟩
]

theorem screenA322300Block07264_07296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07264 screenA322300Boundary07296 screenA322300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7264 screenA322300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07296_07328 : List CellEndpoint := [
  ⟨3760951,4027589⟩,
  ⟨3760882,4027524⟩,
  ⟨3760814,4027460⟩,
  ⟨3760745,4027395⟩,
  ⟨3760676,4027331⟩,
  ⟨3760607,4027267⟩,
  ⟨3760539,4027202⟩,
  ⟨3760470,4027138⟩,
  ⟨3760401,4027073⟩,
  ⟨3760333,4027009⟩,
  ⟨3760264,4026944⟩,
  ⟨3760195,4026880⟩,
  ⟨3760126,4026816⟩,
  ⟨3760058,4026751⟩,
  ⟨3759989,4026687⟩,
  ⟨3759920,4026623⟩,
  ⟨3759852,4026558⟩,
  ⟨3759783,4026494⟩,
  ⟨3759715,4026430⟩,
  ⟨3759646,4026365⟩,
  ⟨3759577,4026301⟩,
  ⟨3759509,4026237⟩,
  ⟨3759440,4026172⟩,
  ⟨3759371,4026108⟩,
  ⟨3759303,4026044⟩,
  ⟨3759234,4025979⟩,
  ⟨3759166,4025915⟩,
  ⟨3759097,4025851⟩,
  ⟨3759029,4025787⟩,
  ⟨3758960,4025722⟩,
  ⟨3758891,4025658⟩,
  ⟨3758823,4025594⟩
]

theorem screenA322300Block07296_07328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07296 screenA322300Boundary07328 screenA322300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7296 screenA322300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07328_07360 : List CellEndpoint := [
  ⟨3758754,4025530⟩,
  ⟨3758686,4025466⟩,
  ⟨3758617,4025401⟩,
  ⟨3758549,4025337⟩,
  ⟨3758480,4025273⟩,
  ⟨3758412,4025209⟩,
  ⟨3758343,4025145⟩,
  ⟨3758275,4025080⟩,
  ⟨3758206,4025016⟩,
  ⟨3758138,4024952⟩,
  ⟨3758070,4024888⟩,
  ⟨3758001,4024824⟩,
  ⟨3757933,4024760⟩,
  ⟨3757864,4024696⟩,
  ⟨3757796,4024631⟩,
  ⟨3757727,4024567⟩,
  ⟨3757659,4024503⟩,
  ⟨3757591,4024439⟩,
  ⟨3757522,4024375⟩,
  ⟨3757454,4024311⟩,
  ⟨3757386,4024247⟩,
  ⟨3757317,4024183⟩,
  ⟨3757249,4024119⟩,
  ⟨3757180,4024055⟩,
  ⟨3757112,4023991⟩,
  ⟨3757044,4023927⟩,
  ⟨3756976,4023863⟩,
  ⟨3756907,4023799⟩,
  ⟨3756839,4023735⟩,
  ⟨3756771,4023671⟩,
  ⟨3756702,4023607⟩,
  ⟨3756634,4023543⟩
]

theorem screenA322300Block07328_07360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07328 screenA322300Boundary07360 screenA322300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7328 screenA322300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07360_07392 : List CellEndpoint := [
  ⟨3756566,4023479⟩,
  ⟨3756498,4023415⟩,
  ⟨3756429,4023351⟩,
  ⟨3756361,4023287⟩,
  ⟨3756293,4023223⟩,
  ⟨3756225,4023159⟩,
  ⟨3756156,4023095⟩,
  ⟨3756088,4023031⟩,
  ⟨3756020,4022967⟩,
  ⟨3755952,4022903⟩,
  ⟨3755884,4022839⟩,
  ⟨3755815,4022776⟩,
  ⟨3755747,4022712⟩,
  ⟨3755679,4022648⟩,
  ⟨3755611,4022584⟩,
  ⟨3755543,4022520⟩,
  ⟨3755475,4022456⟩,
  ⟨3755406,4022392⟩,
  ⟨3755338,4022329⟩,
  ⟨3755270,4022265⟩,
  ⟨3755202,4022201⟩,
  ⟨3755134,4022137⟩,
  ⟨3755066,4022073⟩,
  ⟨3754998,4022010⟩,
  ⟨3754930,4021946⟩,
  ⟨3754862,4021882⟩,
  ⟨3754794,4021818⟩,
  ⟨3754726,4021754⟩,
  ⟨3754657,4021691⟩,
  ⟨3754589,4021627⟩,
  ⟨3754521,4021563⟩,
  ⟨3754453,4021499⟩
]

theorem screenA322300Block07360_07392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07360 screenA322300Boundary07392 screenA322300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7360 screenA322300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07392_07424 : List CellEndpoint := [
  ⟨3754385,4021436⟩,
  ⟨3754317,4021372⟩,
  ⟨3754249,4021308⟩,
  ⟨3754181,4021245⟩,
  ⟨3754113,4021181⟩,
  ⟨3754045,4021117⟩,
  ⟨3753977,4021054⟩,
  ⟨3753909,4020990⟩,
  ⟨3753842,4020926⟩,
  ⟨3753774,4020863⟩,
  ⟨3753706,4020799⟩,
  ⟨3753638,4020735⟩,
  ⟨3753570,4020672⟩,
  ⟨3753502,4020608⟩,
  ⟨3753434,4020544⟩,
  ⟨3753366,4020481⟩,
  ⟨3753298,4020417⟩,
  ⟨3753230,4020354⟩,
  ⟨3753162,4020290⟩,
  ⟨3753095,4020226⟩,
  ⟨3753027,4020163⟩,
  ⟨3752959,4020099⟩,
  ⟨3752891,4020036⟩,
  ⟨3752823,4019972⟩,
  ⟨3752755,4019909⟩,
  ⟨3752688,4019845⟩,
  ⟨3752620,4019782⟩,
  ⟨3752552,4019718⟩,
  ⟨3752484,4019655⟩,
  ⟨3752416,4019591⟩,
  ⟨3752349,4019528⟩,
  ⟨3752281,4019464⟩
]

theorem screenA322300Block07392_07424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07392 screenA322300Boundary07424 screenA322300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7392 screenA322300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07424_07456 : List CellEndpoint := [
  ⟨3752213,4019401⟩,
  ⟨3752145,4019337⟩,
  ⟨3752078,4019274⟩,
  ⟨3752010,4019210⟩,
  ⟨3751942,4019147⟩,
  ⟨3751874,4019083⟩,
  ⟨3751807,4019020⟩,
  ⟨3751739,4018956⟩,
  ⟨3751671,4018893⟩,
  ⟨3751604,4018830⟩,
  ⟨3751536,4018766⟩,
  ⟨3751468,4018703⟩,
  ⟨3751401,4018639⟩,
  ⟨3751333,4018576⟩,
  ⟨3751265,4018513⟩,
  ⟨3751198,4018449⟩,
  ⟨3751130,4018386⟩,
  ⟨3751062,4018323⟩,
  ⟨3750995,4018259⟩,
  ⟨3750927,4018196⟩,
  ⟨3750859,4018133⟩,
  ⟨3750792,4018069⟩,
  ⟨3750724,4018006⟩,
  ⟨3750657,4017943⟩,
  ⟨3750589,4017879⟩,
  ⟨3750522,4017816⟩,
  ⟨3750454,4017753⟩,
  ⟨3750386,4017690⟩,
  ⟨3750319,4017626⟩,
  ⟨3750251,4017563⟩,
  ⟨3750184,4017500⟩,
  ⟨3750116,4017437⟩
]

theorem screenA322300Block07424_07456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07424 screenA322300Boundary07456 screenA322300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7424 screenA322300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07456_07488 : List CellEndpoint := [
  ⟨3750049,4017373⟩,
  ⟨3749981,4017310⟩,
  ⟨3749914,4017247⟩,
  ⟨3749846,4017184⟩,
  ⟨3749779,4017120⟩,
  ⟨3749711,4017057⟩,
  ⟨3749644,4016994⟩,
  ⟨3749576,4016931⟩,
  ⟨3749509,4016868⟩,
  ⟨3749441,4016804⟩,
  ⟨3749374,4016741⟩,
  ⟨3749307,4016678⟩,
  ⟨3749239,4016615⟩,
  ⟨3749172,4016552⟩,
  ⟨3749104,4016489⟩,
  ⟨3749037,4016426⟩,
  ⟨3748970,4016363⟩,
  ⟨3748902,4016299⟩,
  ⟨3748835,4016236⟩,
  ⟨3748767,4016173⟩,
  ⟨3748700,4016110⟩,
  ⟨3748633,4016047⟩,
  ⟨3748565,4015984⟩,
  ⟨3748498,4015921⟩,
  ⟨3748431,4015858⟩,
  ⟨3748363,4015795⟩,
  ⟨3748296,4015732⟩,
  ⟨3748229,4015669⟩,
  ⟨3748161,4015606⟩,
  ⟨3748094,4015543⟩,
  ⟨3748027,4015480⟩,
  ⟨3747960,4015417⟩
]

theorem screenA322300Block07456_07488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07456 screenA322300Boundary07488 screenA322300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7456 screenA322300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07488_07520 : List CellEndpoint := [
  ⟨3747892,4015354⟩,
  ⟨3747825,4015291⟩,
  ⟨3747758,4015228⟩,
  ⟨3747691,4015165⟩,
  ⟨3747623,4015102⟩,
  ⟨3747556,4015039⟩,
  ⟨3747489,4014976⟩,
  ⟨3747422,4014913⟩,
  ⟨3747354,4014850⟩,
  ⟨3747287,4014787⟩,
  ⟨3747220,4014724⟩,
  ⟨3747153,4014661⟩,
  ⟨3747086,4014598⟩,
  ⟨3747019,4014535⟩,
  ⟨3746951,4014473⟩,
  ⟨3746884,4014410⟩,
  ⟨3746817,4014347⟩,
  ⟨3746750,4014284⟩,
  ⟨3746683,4014221⟩,
  ⟨3746616,4014158⟩,
  ⟨3746549,4014095⟩,
  ⟨3746482,4014033⟩,
  ⟨3746414,4013970⟩,
  ⟨3746347,4013907⟩,
  ⟨3746280,4013844⟩,
  ⟨3746213,4013781⟩,
  ⟨3746146,4013719⟩,
  ⟨3746079,4013656⟩,
  ⟨3746012,4013593⟩,
  ⟨3745945,4013530⟩,
  ⟨3745878,4013467⟩,
  ⟨3745811,4013405⟩
]

theorem screenA322300Block07488_07520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07488 screenA322300Boundary07520 screenA322300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7488 screenA322300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07520_07552 : List CellEndpoint := [
  ⟨3745744,4013342⟩,
  ⟨3745677,4013279⟩,
  ⟨3745610,4013216⟩,
  ⟨3745543,4013154⟩,
  ⟨3745476,4013091⟩,
  ⟨3745409,4013028⟩,
  ⟨3745342,4012966⟩,
  ⟨3745275,4012903⟩,
  ⟨3745208,4012840⟩,
  ⟨3745141,4012777⟩,
  ⟨3745074,4012715⟩,
  ⟨3745007,4012652⟩,
  ⟨3744940,4012589⟩,
  ⟨3744873,4012527⟩,
  ⟨3744806,4012464⟩,
  ⟨3744740,4012401⟩,
  ⟨3744673,4012339⟩,
  ⟨3744606,4012276⟩,
  ⟨3744539,4012214⟩,
  ⟨3744472,4012151⟩,
  ⟨3744405,4012088⟩,
  ⟨3744338,4012026⟩,
  ⟨3744271,4011963⟩,
  ⟨3744205,4011901⟩,
  ⟨3744138,4011838⟩,
  ⟨3744071,4011775⟩,
  ⟨3744004,4011713⟩,
  ⟨3743937,4011650⟩,
  ⟨3743870,4011588⟩,
  ⟨3743804,4011525⟩,
  ⟨3743737,4011463⟩,
  ⟨3743670,4011400⟩
]

theorem screenA322300Block07520_07552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07520 screenA322300Boundary07552 screenA322300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7520 screenA322300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07552_07584 : List CellEndpoint := [
  ⟨3743603,4011338⟩,
  ⟨3743537,4011275⟩,
  ⟨3743470,4011213⟩,
  ⟨3743403,4011150⟩,
  ⟨3743336,4011088⟩,
  ⟨3743270,4011025⟩,
  ⟨3743203,4010963⟩,
  ⟨3743136,4010900⟩,
  ⟨3743069,4010838⟩,
  ⟨3743003,4010775⟩,
  ⟨3742936,4010713⟩,
  ⟨3742869,4010650⟩,
  ⟨3742803,4010588⟩,
  ⟨3742736,4010526⟩,
  ⟨3742669,4010463⟩,
  ⟨3742603,4010401⟩,
  ⟨3742536,4010338⟩,
  ⟨3742469,4010276⟩,
  ⟨3742403,4010214⟩,
  ⟨3742336,4010151⟩,
  ⟨3742269,4010089⟩,
  ⟨3742203,4010027⟩,
  ⟨3742136,4009964⟩,
  ⟨3742070,4009902⟩,
  ⟨3742003,4009839⟩,
  ⟨3741936,4009777⟩,
  ⟨3741870,4009715⟩,
  ⟨3741803,4009653⟩,
  ⟨3741737,4009590⟩,
  ⟨3741670,4009528⟩,
  ⟨3741604,4009466⟩,
  ⟨3741537,4009403⟩
]

theorem screenA322300Block07552_07584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07552 screenA322300Boundary07584 screenA322300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7552 screenA322300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07584_07616 : List CellEndpoint := [
  ⟨3741470,4009341⟩,
  ⟨3741404,4009279⟩,
  ⟨3741337,4009216⟩,
  ⟨3741271,4009154⟩,
  ⟨3741204,4009092⟩,
  ⟨3741138,4009030⟩,
  ⟨3741071,4008968⟩,
  ⟨3741005,4008905⟩,
  ⟨3740938,4008843⟩,
  ⟨3740872,4008781⟩,
  ⟨3740805,4008719⟩,
  ⟨3740739,4008656⟩,
  ⟨3740673,4008594⟩,
  ⟨3740606,4008532⟩,
  ⟨3740540,4008470⟩,
  ⟨3740473,4008408⟩,
  ⟨3740407,4008346⟩,
  ⟨3740340,4008283⟩,
  ⟨3740274,4008221⟩,
  ⟨3740208,4008159⟩,
  ⟨3740141,4008097⟩,
  ⟨3740075,4008035⟩,
  ⟨3740008,4007973⟩,
  ⟨3739942,4007911⟩,
  ⟨3739876,4007848⟩,
  ⟨3739809,4007786⟩,
  ⟨3739743,4007724⟩,
  ⟨3739677,4007662⟩,
  ⟨3739610,4007600⟩,
  ⟨3739544,4007538⟩,
  ⟨3739478,4007476⟩,
  ⟨3739411,4007414⟩
]

theorem screenA322300Block07584_07616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07584 screenA322300Boundary07616 screenA322300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7584 screenA322300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07616_07648 : List CellEndpoint := [
  ⟨3739345,4007352⟩,
  ⟨3739279,4007290⟩,
  ⟨3739213,4007228⟩,
  ⟨3739146,4007166⟩,
  ⟨3739080,4007104⟩,
  ⟨3739014,4007042⟩,
  ⟨3738948,4006980⟩,
  ⟨3738881,4006918⟩,
  ⟨3738815,4006856⟩,
  ⟨3738749,4006794⟩,
  ⟨3738683,4006732⟩,
  ⟨3738616,4006670⟩,
  ⟨3738550,4006608⟩,
  ⟨3738484,4006546⟩,
  ⟨3738418,4006484⟩,
  ⟨3738352,4006422⟩,
  ⟨3738285,4006360⟩,
  ⟨3738219,4006298⟩,
  ⟨3738153,4006236⟩,
  ⟨3738087,4006174⟩,
  ⟨3738021,4006113⟩,
  ⟨3737955,4006051⟩,
  ⟨3737889,4005989⟩,
  ⟨3737822,4005927⟩,
  ⟨3737756,4005865⟩,
  ⟨3737690,4005803⟩,
  ⟨3737624,4005741⟩,
  ⟨3737558,4005679⟩,
  ⟨3737492,4005618⟩,
  ⟨3737426,4005556⟩,
  ⟨3737360,4005494⟩,
  ⟨3737294,4005432⟩
]

theorem screenA322300Block07616_07648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07616 screenA322300Boundary07648 screenA322300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7616 screenA322300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07648_07680 : List CellEndpoint := [
  ⟨3737228,4005370⟩,
  ⟨3737162,4005308⟩,
  ⟨3737095,4005247⟩,
  ⟨3737029,4005185⟩,
  ⟨3736963,4005123⟩,
  ⟨3736897,4005061⟩,
  ⟨3736831,4005000⟩,
  ⟨3736765,4004938⟩,
  ⟨3736699,4004876⟩,
  ⟨3736633,4004814⟩,
  ⟨3736567,4004753⟩,
  ⟨3736501,4004691⟩,
  ⟨3736435,4004629⟩,
  ⟨3736369,4004567⟩,
  ⟨3736304,4004506⟩,
  ⟨3736238,4004444⟩,
  ⟨3736172,4004382⟩,
  ⟨3736106,4004321⟩,
  ⟨3736040,4004259⟩,
  ⟨3735974,4004197⟩,
  ⟨3735908,4004135⟩,
  ⟨3735842,4004074⟩,
  ⟨3735776,4004012⟩,
  ⟨3735710,4003951⟩,
  ⟨3735644,4003889⟩,
  ⟨3735579,4003827⟩,
  ⟨3735513,4003766⟩,
  ⟨3735447,4003704⟩,
  ⟨3735381,4003642⟩,
  ⟨3735315,4003581⟩,
  ⟨3735249,4003519⟩,
  ⟨3735183,4003458⟩
]

theorem screenA322300Block07648_07680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07648 screenA322300Boundary07680 screenA322300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7648 screenA322300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07168_07232 : List CellEndpoint := screenA322300Rows07168_07200++screenA322300Rows07200_07232
theorem screenA322300Block07168_07232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary07232 screenA322300Rows07168_07232 :=
  screenA322300Block07168_07200.append screenA322300Block07200_07232

def screenA322300Rows07232_07296 : List CellEndpoint := screenA322300Rows07232_07264++screenA322300Rows07264_07296
theorem screenA322300Block07232_07296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07232 screenA322300Boundary07296 screenA322300Rows07232_07296 :=
  screenA322300Block07232_07264.append screenA322300Block07264_07296

def screenA322300Rows07168_07296 : List CellEndpoint := screenA322300Rows07168_07232++screenA322300Rows07232_07296
theorem screenA322300Block07168_07296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary07296 screenA322300Rows07168_07296 :=
  screenA322300Block07168_07232.append screenA322300Block07232_07296

def screenA322300Rows07296_07360 : List CellEndpoint := screenA322300Rows07296_07328++screenA322300Rows07328_07360
theorem screenA322300Block07296_07360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07296 screenA322300Boundary07360 screenA322300Rows07296_07360 :=
  screenA322300Block07296_07328.append screenA322300Block07328_07360

def screenA322300Rows07360_07424 : List CellEndpoint := screenA322300Rows07360_07392++screenA322300Rows07392_07424
theorem screenA322300Block07360_07424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07360 screenA322300Boundary07424 screenA322300Rows07360_07424 :=
  screenA322300Block07360_07392.append screenA322300Block07392_07424

def screenA322300Rows07296_07424 : List CellEndpoint := screenA322300Rows07296_07360++screenA322300Rows07360_07424
theorem screenA322300Block07296_07424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07296 screenA322300Boundary07424 screenA322300Rows07296_07424 :=
  screenA322300Block07296_07360.append screenA322300Block07360_07424

def screenA322300Rows07168_07424 : List CellEndpoint := screenA322300Rows07168_07296++screenA322300Rows07296_07424
theorem screenA322300Block07168_07424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary07424 screenA322300Rows07168_07424 :=
  screenA322300Block07168_07296.append screenA322300Block07296_07424

def screenA322300Rows07424_07488 : List CellEndpoint := screenA322300Rows07424_07456++screenA322300Rows07456_07488
theorem screenA322300Block07424_07488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07424 screenA322300Boundary07488 screenA322300Rows07424_07488 :=
  screenA322300Block07424_07456.append screenA322300Block07456_07488

def screenA322300Rows07488_07552 : List CellEndpoint := screenA322300Rows07488_07520++screenA322300Rows07520_07552
theorem screenA322300Block07488_07552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07488 screenA322300Boundary07552 screenA322300Rows07488_07552 :=
  screenA322300Block07488_07520.append screenA322300Block07520_07552

def screenA322300Rows07424_07552 : List CellEndpoint := screenA322300Rows07424_07488++screenA322300Rows07488_07552
theorem screenA322300Block07424_07552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07424 screenA322300Boundary07552 screenA322300Rows07424_07552 :=
  screenA322300Block07424_07488.append screenA322300Block07488_07552

def screenA322300Rows07552_07616 : List CellEndpoint := screenA322300Rows07552_07584++screenA322300Rows07584_07616
theorem screenA322300Block07552_07616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07552 screenA322300Boundary07616 screenA322300Rows07552_07616 :=
  screenA322300Block07552_07584.append screenA322300Block07584_07616

def screenA322300Rows07616_07680 : List CellEndpoint := screenA322300Rows07616_07648++screenA322300Rows07648_07680
theorem screenA322300Block07616_07680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07616 screenA322300Boundary07680 screenA322300Rows07616_07680 :=
  screenA322300Block07616_07648.append screenA322300Block07648_07680

def screenA322300Rows07552_07680 : List CellEndpoint := screenA322300Rows07552_07616++screenA322300Rows07616_07680
theorem screenA322300Block07552_07680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07552 screenA322300Boundary07680 screenA322300Rows07552_07680 :=
  screenA322300Block07552_07616.append screenA322300Block07616_07680

def screenA322300Rows07424_07680 : List CellEndpoint := screenA322300Rows07424_07552++screenA322300Rows07552_07680
theorem screenA322300Block07424_07680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07424 screenA322300Boundary07680 screenA322300Rows07424_07680 :=
  screenA322300Block07424_07552.append screenA322300Block07552_07680

def screenA322300Rows07168_07680 : List CellEndpoint := screenA322300Rows07168_07424++screenA322300Rows07424_07680
theorem screenA322300Block07168_07680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary07680 screenA322300Rows07168_07680 :=
  screenA322300Block07168_07424.append screenA322300Block07424_07680

end V8.RealModel.ScreenGrid
