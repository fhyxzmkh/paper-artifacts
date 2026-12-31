import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows04096_04128 : List CellEndpoint := [
  ⟨3763080,4029427⟩,
  ⟨3762958,4029312⟩,
  ⟨3762836,4029197⟩,
  ⟨3762714,4029082⟩,
  ⟨3762592,4028968⟩,
  ⟨3762470,4028853⟩,
  ⟨3762348,4028738⟩,
  ⟨3762226,4028624⟩,
  ⟨3762104,4028509⟩,
  ⟨3761982,4028395⟩,
  ⟨3761861,4028280⟩,
  ⟨3761739,4028166⟩,
  ⟨3761617,4028051⟩,
  ⟨3761495,4027937⟩,
  ⟨3761374,4027822⟩,
  ⟨3761252,4027708⟩,
  ⟨3761130,4027593⟩,
  ⟨3761009,4027479⟩,
  ⟨3760887,4027365⟩,
  ⟨3760765,4027250⟩,
  ⟨3760644,4027136⟩,
  ⟨3760522,4027022⟩,
  ⟨3760401,4026907⟩,
  ⟨3760279,4026793⟩,
  ⟨3760158,4026679⟩,
  ⟨3760037,4026565⟩,
  ⟨3759915,4026451⟩,
  ⟨3759794,4026336⟩,
  ⟨3759672,4026222⟩,
  ⟨3759551,4026108⟩,
  ⟨3759430,4025994⟩,
  ⟨3759309,4025880⟩
]

theorem screenA109300Block04096_04128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary04128 screenA109300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4096 screenA109300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04128_04160 : List CellEndpoint := [
  ⟨3759187,4025766⟩,
  ⟨3759066,4025652⟩,
  ⟨3758945,4025538⟩,
  ⟨3758824,4025424⟩,
  ⟨3758703,4025310⟩,
  ⟨3758582,4025197⟩,
  ⟨3758460,4025083⟩,
  ⟨3758339,4024969⟩,
  ⟨3758218,4024855⟩,
  ⟨3758097,4024741⟩,
  ⟨3757976,4024627⟩,
  ⟨3757855,4024514⟩,
  ⟨3757734,4024400⟩,
  ⟨3757614,4024286⟩,
  ⟨3757493,4024173⟩,
  ⟨3757372,4024059⟩,
  ⟨3757251,4023945⟩,
  ⟨3757130,4023832⟩,
  ⟨3757009,4023718⟩,
  ⟨3756889,4023605⟩,
  ⟨3756768,4023491⟩,
  ⟨3756647,4023378⟩,
  ⟨3756527,4023264⟩,
  ⟨3756406,4023151⟩,
  ⟨3756285,4023037⟩,
  ⟨3756165,4022924⟩,
  ⟨3756044,4022811⟩,
  ⟨3755924,4022697⟩,
  ⟨3755803,4022584⟩,
  ⟨3755683,4022471⟩,
  ⟨3755562,4022357⟩,
  ⟨3755442,4022244⟩
]

theorem screenA109300Block04128_04160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04128 screenA109300Boundary04160 screenA109300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4128 screenA109300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04160_04192 : List CellEndpoint := [
  ⟨3755321,4022131⟩,
  ⟨3755201,4022018⟩,
  ⟨3755080,4021905⟩,
  ⟨3754960,4021791⟩,
  ⟨3754840,4021678⟩,
  ⟨3754720,4021565⟩,
  ⟨3754599,4021452⟩,
  ⟨3754479,4021339⟩,
  ⟨3754359,4021226⟩,
  ⟨3754239,4021113⟩,
  ⟨3754118,4021000⟩,
  ⟨3753998,4020887⟩,
  ⟨3753878,4020774⟩,
  ⟨3753758,4020661⟩,
  ⟨3753638,4020548⟩,
  ⟨3753518,4020436⟩,
  ⟨3753398,4020323⟩,
  ⟨3753278,4020210⟩,
  ⟨3753158,4020097⟩,
  ⟨3753038,4019984⟩,
  ⟨3752918,4019872⟩,
  ⟨3752798,4019759⟩,
  ⟨3752678,4019646⟩,
  ⟨3752559,4019534⟩,
  ⟨3752439,4019421⟩,
  ⟨3752319,4019308⟩,
  ⟨3752199,4019196⟩,
  ⟨3752079,4019083⟩,
  ⟨3751960,4018971⟩,
  ⟨3751840,4018858⟩,
  ⟨3751720,4018746⟩,
  ⟨3751601,4018633⟩
]

theorem screenA109300Block04160_04192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04160 screenA109300Boundary04192 screenA109300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4160 screenA109300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04192_04224 : List CellEndpoint := [
  ⟨3751481,4018521⟩,
  ⟨3751362,4018408⟩,
  ⟨3751242,4018296⟩,
  ⟨3751123,4018183⟩,
  ⟨3751003,4018071⟩,
  ⟨3750884,4017959⟩,
  ⟨3750764,4017846⟩,
  ⟨3750645,4017734⟩,
  ⟨3750525,4017622⟩,
  ⟨3750406,4017510⟩,
  ⟨3750286,4017397⟩,
  ⟨3750167,4017285⟩,
  ⟨3750048,4017173⟩,
  ⟨3749929,4017061⟩,
  ⟨3749809,4016949⟩,
  ⟨3749690,4016837⟩,
  ⟨3749571,4016725⟩,
  ⟨3749452,4016613⟩,
  ⟨3749332,4016501⟩,
  ⟨3749213,4016389⟩,
  ⟨3749094,4016277⟩,
  ⟨3748975,4016165⟩,
  ⟨3748856,4016053⟩,
  ⟨3748737,4015941⟩,
  ⟨3748618,4015829⟩,
  ⟨3748499,4015717⟩,
  ⟨3748380,4015605⟩,
  ⟨3748261,4015494⟩,
  ⟨3748142,4015382⟩,
  ⟨3748023,4015270⟩,
  ⟨3747904,4015158⟩,
  ⟨3747786,4015047⟩
]

theorem screenA109300Block04192_04224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04192 screenA109300Boundary04224 screenA109300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4192 screenA109300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04224_04256 : List CellEndpoint := [
  ⟨3747667,4014935⟩,
  ⟨3747548,4014823⟩,
  ⟨3747429,4014712⟩,
  ⟨3747310,4014600⟩,
  ⟨3747192,4014488⟩,
  ⟨3747073,4014377⟩,
  ⟨3746954,4014265⟩,
  ⟨3746836,4014154⟩,
  ⟨3746717,4014042⟩,
  ⟨3746599,4013931⟩,
  ⟨3746480,4013819⟩,
  ⟨3746361,4013708⟩,
  ⟨3746243,4013596⟩,
  ⟨3746124,4013485⟩,
  ⟨3746006,4013374⟩,
  ⟨3745888,4013262⟩,
  ⟨3745769,4013151⟩,
  ⟨3745651,4013040⟩,
  ⟨3745532,4012929⟩,
  ⟨3745414,4012817⟩,
  ⟨3745296,4012706⟩,
  ⟨3745177,4012595⟩,
  ⟨3745059,4012484⟩,
  ⟨3744941,4012373⟩,
  ⟨3744823,4012261⟩,
  ⟨3744704,4012150⟩,
  ⟨3744586,4012039⟩,
  ⟨3744468,4011928⟩,
  ⟨3744350,4011817⟩,
  ⟨3744232,4011706⟩,
  ⟨3744114,4011595⟩,
  ⟨3743996,4011484⟩
]

theorem screenA109300Block04224_04256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04224 screenA109300Boundary04256 screenA109300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4224 screenA109300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04256_04288 : List CellEndpoint := [
  ⟨3743878,4011373⟩,
  ⟨3743760,4011262⟩,
  ⟨3743642,4011152⟩,
  ⟨3743524,4011041⟩,
  ⟨3743406,4010930⟩,
  ⟨3743288,4010819⟩,
  ⟨3743170,4010708⟩,
  ⟨3743052,4010597⟩,
  ⟨3742934,4010487⟩,
  ⟨3742817,4010376⟩,
  ⟨3742699,4010265⟩,
  ⟨3742581,4010155⟩,
  ⟨3742463,4010044⟩,
  ⟨3742346,4009933⟩,
  ⟨3742228,4009823⟩,
  ⟨3742110,4009712⟩,
  ⟨3741993,4009601⟩,
  ⟨3741875,4009491⟩,
  ⟨3741757,4009380⟩,
  ⟨3741640,4009270⟩,
  ⟨3741522,4009159⟩,
  ⟨3741405,4009049⟩,
  ⟨3741287,4008939⟩,
  ⟨3741170,4008828⟩,
  ⟨3741052,4008718⟩,
  ⟨3740935,4008607⟩,
  ⟨3740817,4008497⟩,
  ⟨3740700,4008387⟩,
  ⟨3740583,4008277⟩,
  ⟨3740465,4008166⟩,
  ⟨3740348,4008056⟩,
  ⟨3740231,4007946⟩
]

theorem screenA109300Block04256_04288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04256 screenA109300Boundary04288 screenA109300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4256 screenA109300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04288_04320 : List CellEndpoint := [
  ⟨3740114,4007836⟩,
  ⟨3739996,4007725⟩,
  ⟨3739879,4007615⟩,
  ⟨3739762,4007505⟩,
  ⟨3739645,4007395⟩,
  ⟨3739528,4007285⟩,
  ⟨3739410,4007175⟩,
  ⟨3739293,4007065⟩,
  ⟨3739176,4006955⟩,
  ⟨3739059,4006845⟩,
  ⟨3738942,4006735⟩,
  ⟨3738825,4006625⟩,
  ⟨3738708,4006515⟩,
  ⟨3738591,4006405⟩,
  ⟨3738474,4006295⟩,
  ⟨3738358,4006185⟩,
  ⟨3738241,4006076⟩,
  ⟨3738124,4005966⟩,
  ⟨3738007,4005856⟩,
  ⟨3737890,4005746⟩,
  ⟨3737773,4005636⟩,
  ⟨3737657,4005527⟩,
  ⟨3737540,4005417⟩,
  ⟨3737423,4005307⟩,
  ⟨3737307,4005198⟩,
  ⟨3737190,4005088⟩,
  ⟨3737073,4004979⟩,
  ⟨3736957,4004869⟩,
  ⟨3736840,4004759⟩,
  ⟨3736724,4004650⟩,
  ⟨3736607,4004540⟩,
  ⟨3736490,4004431⟩
]

theorem screenA109300Block04288_04320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04288 screenA109300Boundary04320 screenA109300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4288 screenA109300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04320_04352 : List CellEndpoint := [
  ⟨3736374,4004321⟩,
  ⟨3736257,4004212⟩,
  ⟨3736141,4004103⟩,
  ⟨3736025,4003993⟩,
  ⟨3735908,4003884⟩,
  ⟨3735792,4003774⟩,
  ⟨3735675,4003665⟩,
  ⟨3735559,4003556⟩,
  ⟨3735443,4003446⟩,
  ⟨3735327,4003337⟩,
  ⟨3735210,4003228⟩,
  ⟨3735094,4003119⟩,
  ⟨3734978,4003010⟩,
  ⟨3734862,4002900⟩,
  ⟨3734746,4002791⟩,
  ⟨3734629,4002682⟩,
  ⟨3734513,4002573⟩,
  ⟨3734397,4002464⟩,
  ⟨3734281,4002355⟩,
  ⟨3734165,4002246⟩,
  ⟨3734049,4002137⟩,
  ⟨3733933,4002028⟩,
  ⟨3733817,4001919⟩,
  ⟨3733701,4001810⟩,
  ⟨3733585,4001701⟩,
  ⟨3733469,4001592⟩,
  ⟨3733353,4001483⟩,
  ⟨3733238,4001374⟩,
  ⟨3733122,4001266⟩,
  ⟨3733006,4001157⟩,
  ⟨3732890,4001048⟩,
  ⟨3732774,4000939⟩
]

theorem screenA109300Block04320_04352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04320 screenA109300Boundary04352 screenA109300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4320 screenA109300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04352_04384 : List CellEndpoint := [
  ⟨3732659,4000830⟩,
  ⟨3732543,4000722⟩,
  ⟨3732427,4000613⟩,
  ⟨3732312,4000504⟩,
  ⟨3732196,4000396⟩,
  ⟨3732080,4000287⟩,
  ⟨3731965,4000178⟩,
  ⟨3731849,4000070⟩,
  ⟨3731733,3999961⟩,
  ⟨3731618,3999853⟩,
  ⟨3731502,3999744⟩,
  ⟨3731387,3999636⟩,
  ⟨3731271,3999527⟩,
  ⟨3731156,3999419⟩,
  ⟨3731041,3999310⟩,
  ⟨3730925,3999202⟩,
  ⟨3730810,3999093⟩,
  ⟨3730695,3998985⟩,
  ⟨3730579,3998877⟩,
  ⟨3730464,3998768⟩,
  ⟨3730349,3998660⟩,
  ⟨3730233,3998552⟩,
  ⟨3730118,3998444⟩,
  ⟨3730003,3998335⟩,
  ⟨3729888,3998227⟩,
  ⟨3729773,3998119⟩,
  ⟨3729657,3998011⟩,
  ⟨3729542,3997903⟩,
  ⟨3729427,3997795⟩,
  ⟨3729312,3997686⟩,
  ⟨3729197,3997578⟩,
  ⟨3729082,3997470⟩
]

theorem screenA109300Block04352_04384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04352 screenA109300Boundary04384 screenA109300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4352 screenA109300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04384_04416 : List CellEndpoint := [
  ⟨3728967,3997362⟩,
  ⟨3728852,3997254⟩,
  ⟨3728737,3997146⟩,
  ⟨3728622,3997038⟩,
  ⟨3728507,3996930⟩,
  ⟨3728392,3996822⟩,
  ⟨3728278,3996714⟩,
  ⟨3728163,3996607⟩,
  ⟨3728048,3996499⟩,
  ⟨3727933,3996391⟩,
  ⟨3727818,3996283⟩,
  ⟨3727704,3996175⟩,
  ⟨3727589,3996068⟩,
  ⟨3727474,3995960⟩,
  ⟨3727359,3995852⟩,
  ⟨3727245,3995744⟩,
  ⟨3727130,3995637⟩,
  ⟨3727016,3995529⟩,
  ⟨3726901,3995421⟩,
  ⟨3726786,3995314⟩,
  ⟨3726672,3995206⟩,
  ⟨3726557,3995099⟩,
  ⟨3726443,3994991⟩,
  ⟨3726328,3994883⟩,
  ⟨3726214,3994776⟩,
  ⟨3726100,3994668⟩,
  ⟨3725985,3994561⟩,
  ⟨3725871,3994454⟩,
  ⟨3725756,3994346⟩,
  ⟨3725642,3994239⟩,
  ⟨3725528,3994131⟩,
  ⟨3725413,3994024⟩
]

theorem screenA109300Block04384_04416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04384 screenA109300Boundary04416 screenA109300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4384 screenA109300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04416_04448 : List CellEndpoint := [
  ⟨3725299,3993917⟩,
  ⟨3725185,3993809⟩,
  ⟨3725071,3993702⟩,
  ⟨3724957,3993595⟩,
  ⟨3724842,3993487⟩,
  ⟨3724728,3993380⟩,
  ⟨3724614,3993273⟩,
  ⟨3724500,3993166⟩,
  ⟨3724386,3993059⟩,
  ⟨3724272,3992952⟩,
  ⟨3724158,3992844⟩,
  ⟨3724044,3992737⟩,
  ⟨3723930,3992630⟩,
  ⟨3723816,3992523⟩,
  ⟨3723702,3992416⟩,
  ⟨3723588,3992309⟩,
  ⟨3723474,3992202⟩,
  ⟨3723360,3992095⟩,
  ⟨3723246,3991988⟩,
  ⟨3723132,3991881⟩,
  ⟨3723019,3991774⟩,
  ⟨3722905,3991668⟩,
  ⟨3722791,3991561⟩,
  ⟨3722677,3991454⟩,
  ⟨3722564,3991347⟩,
  ⟨3722450,3991240⟩,
  ⟨3722336,3991133⟩,
  ⟨3722222,3991027⟩,
  ⟨3722109,3990920⟩,
  ⟨3721995,3990813⟩,
  ⟨3721882,3990707⟩,
  ⟨3721768,3990600⟩
]

theorem screenA109300Block04416_04448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04416 screenA109300Boundary04448 screenA109300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4416 screenA109300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04448_04480 : List CellEndpoint := [
  ⟨3721654,3990493⟩,
  ⟨3721541,3990387⟩,
  ⟨3721427,3990280⟩,
  ⟨3721314,3990173⟩,
  ⟨3721201,3990067⟩,
  ⟨3721087,3989960⟩,
  ⟨3720974,3989854⟩,
  ⟨3720860,3989747⟩,
  ⟨3720747,3989641⟩,
  ⟨3720634,3989534⟩,
  ⟨3720520,3989428⟩,
  ⟨3720407,3989322⟩,
  ⟨3720294,3989215⟩,
  ⟨3720180,3989109⟩,
  ⟨3720067,3989002⟩,
  ⟨3719954,3988896⟩,
  ⟨3719841,3988790⟩,
  ⟨3719728,3988683⟩,
  ⟨3719614,3988577⟩,
  ⟨3719501,3988471⟩,
  ⟨3719388,3988365⟩,
  ⟨3719275,3988259⟩,
  ⟨3719162,3988152⟩,
  ⟨3719049,3988046⟩,
  ⟨3718936,3987940⟩,
  ⟨3718823,3987834⟩,
  ⟨3718710,3987728⟩,
  ⟨3718597,3987622⟩,
  ⟨3718484,3987516⟩,
  ⟨3718371,3987410⟩,
  ⟨3718258,3987304⟩,
  ⟨3718145,3987198⟩
]

theorem screenA109300Block04448_04480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04448 screenA109300Boundary04480 screenA109300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4448 screenA109300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04480_04512 : List CellEndpoint := [
  ⟨3718033,3987092⟩,
  ⟨3717920,3986986⟩,
  ⟨3717807,3986880⟩,
  ⟨3717694,3986774⟩,
  ⟨3717582,3986668⟩,
  ⟨3717469,3986562⟩,
  ⟨3717356,3986456⟩,
  ⟨3717243,3986351⟩,
  ⟨3717131,3986245⟩,
  ⟨3717018,3986139⟩,
  ⟨3716905,3986033⟩,
  ⟨3716793,3985927⟩,
  ⟨3716680,3985822⟩,
  ⟨3716568,3985716⟩,
  ⟨3716455,3985610⟩,
  ⟨3716343,3985505⟩,
  ⟨3716230,3985399⟩,
  ⟨3716118,3985294⟩,
  ⟨3716005,3985188⟩,
  ⟨3715893,3985082⟩,
  ⟨3715781,3984977⟩,
  ⟨3715668,3984871⟩,
  ⟨3715556,3984766⟩,
  ⟨3715443,3984660⟩,
  ⟨3715331,3984555⟩,
  ⟨3715219,3984449⟩,
  ⟨3715107,3984344⟩,
  ⟨3714994,3984239⟩,
  ⟨3714882,3984133⟩,
  ⟨3714770,3984028⟩,
  ⟨3714658,3983922⟩,
  ⟨3714546,3983817⟩
]

theorem screenA109300Block04480_04512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04480 screenA109300Boundary04512 screenA109300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4480 screenA109300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04512_04544 : List CellEndpoint := [
  ⟨3714433,3983712⟩,
  ⟨3714321,3983607⟩,
  ⟨3714209,3983501⟩,
  ⟨3714097,3983396⟩,
  ⟨3713985,3983291⟩,
  ⟨3713873,3983186⟩,
  ⟨3713761,3983081⟩,
  ⟨3713649,3982975⟩,
  ⟨3713537,3982870⟩,
  ⟨3713425,3982765⟩,
  ⟨3713313,3982660⟩,
  ⟨3713201,3982555⟩,
  ⟨3713090,3982450⟩,
  ⟨3712978,3982345⟩,
  ⟨3712866,3982240⟩,
  ⟨3712754,3982135⟩,
  ⟨3712642,3982030⟩,
  ⟨3712530,3981925⟩,
  ⟨3712419,3981820⟩,
  ⟨3712307,3981715⟩,
  ⟨3712195,3981610⟩,
  ⟨3712084,3981505⟩,
  ⟨3711972,3981401⟩,
  ⟨3711860,3981296⟩,
  ⟨3711749,3981191⟩,
  ⟨3711637,3981086⟩,
  ⟨3711526,3980981⟩,
  ⟨3711414,3980877⟩,
  ⟨3711302,3980772⟩,
  ⟨3711191,3980667⟩,
  ⟨3711079,3980563⟩,
  ⟨3710968,3980458⟩
]

theorem screenA109300Block04512_04544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04512 screenA109300Boundary04544 screenA109300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4512 screenA109300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04544_04576 : List CellEndpoint := [
  ⟨3710857,3980353⟩,
  ⟨3710745,3980249⟩,
  ⟨3710634,3980144⟩,
  ⟨3710522,3980040⟩,
  ⟨3710411,3979935⟩,
  ⟨3710300,3979830⟩,
  ⟨3710188,3979726⟩,
  ⟨3710077,3979621⟩,
  ⟨3709966,3979517⟩,
  ⟨3709854,3979413⟩,
  ⟨3709743,3979308⟩,
  ⟨3709632,3979204⟩,
  ⟨3709521,3979099⟩,
  ⟨3709410,3978995⟩,
  ⟨3709299,3978891⟩,
  ⟨3709187,3978786⟩,
  ⟨3709076,3978682⟩,
  ⟨3708965,3978578⟩,
  ⟨3708854,3978473⟩,
  ⟨3708743,3978369⟩,
  ⟨3708632,3978265⟩,
  ⟨3708521,3978161⟩,
  ⟨3708410,3978057⟩,
  ⟨3708299,3977952⟩,
  ⟨3708188,3977848⟩,
  ⟨3708077,3977744⟩,
  ⟨3707966,3977640⟩,
  ⟨3707856,3977536⟩,
  ⟨3707745,3977432⟩,
  ⟨3707634,3977328⟩,
  ⟨3707523,3977224⟩,
  ⟨3707412,3977120⟩
]

theorem screenA109300Block04544_04576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04544 screenA109300Boundary04576 screenA109300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4544 screenA109300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04576_04608 : List CellEndpoint := [
  ⟨3707302,3977016⟩,
  ⟨3707191,3976912⟩,
  ⟨3707080,3976808⟩,
  ⟨3706969,3976704⟩,
  ⟨3706859,3976600⟩,
  ⟨3706748,3976496⟩,
  ⟨3706637,3976392⟩,
  ⟨3706527,3976289⟩,
  ⟨3706416,3976185⟩,
  ⟨3706306,3976081⟩,
  ⟨3706195,3975977⟩,
  ⟨3706085,3975873⟩,
  ⟨3705974,3975770⟩,
  ⟨3705864,3975666⟩,
  ⟨3705753,3975562⟩,
  ⟨3705643,3975459⟩,
  ⟨3705532,3975355⟩,
  ⟨3705422,3975251⟩,
  ⟨3705311,3975148⟩,
  ⟨3705201,3975044⟩,
  ⟨3705091,3974940⟩,
  ⟨3704980,3974837⟩,
  ⟨3704870,3974733⟩,
  ⟨3704760,3974630⟩,
  ⟨3704650,3974526⟩,
  ⟨3704539,3974423⟩,
  ⟨3704429,3974319⟩,
  ⟨3704319,3974216⟩,
  ⟨3704209,3974113⟩,
  ⟨3704099,3974009⟩,
  ⟨3703988,3973906⟩,
  ⟨3703878,3973802⟩
]

theorem screenA109300Block04576_04608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04576 screenA109300Boundary04608 screenA109300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4576 screenA109300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04096_04160 : List CellEndpoint := screenA109300Rows04096_04128++screenA109300Rows04128_04160
theorem screenA109300Block04096_04160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary04160 screenA109300Rows04096_04160 :=
  screenA109300Block04096_04128.append screenA109300Block04128_04160

def screenA109300Rows04160_04224 : List CellEndpoint := screenA109300Rows04160_04192++screenA109300Rows04192_04224
theorem screenA109300Block04160_04224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04160 screenA109300Boundary04224 screenA109300Rows04160_04224 :=
  screenA109300Block04160_04192.append screenA109300Block04192_04224

def screenA109300Rows04096_04224 : List CellEndpoint := screenA109300Rows04096_04160++screenA109300Rows04160_04224
theorem screenA109300Block04096_04224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary04224 screenA109300Rows04096_04224 :=
  screenA109300Block04096_04160.append screenA109300Block04160_04224

def screenA109300Rows04224_04288 : List CellEndpoint := screenA109300Rows04224_04256++screenA109300Rows04256_04288
theorem screenA109300Block04224_04288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04224 screenA109300Boundary04288 screenA109300Rows04224_04288 :=
  screenA109300Block04224_04256.append screenA109300Block04256_04288

def screenA109300Rows04288_04352 : List CellEndpoint := screenA109300Rows04288_04320++screenA109300Rows04320_04352
theorem screenA109300Block04288_04352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04288 screenA109300Boundary04352 screenA109300Rows04288_04352 :=
  screenA109300Block04288_04320.append screenA109300Block04320_04352

def screenA109300Rows04224_04352 : List CellEndpoint := screenA109300Rows04224_04288++screenA109300Rows04288_04352
theorem screenA109300Block04224_04352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04224 screenA109300Boundary04352 screenA109300Rows04224_04352 :=
  screenA109300Block04224_04288.append screenA109300Block04288_04352

def screenA109300Rows04096_04352 : List CellEndpoint := screenA109300Rows04096_04224++screenA109300Rows04224_04352
theorem screenA109300Block04096_04352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary04352 screenA109300Rows04096_04352 :=
  screenA109300Block04096_04224.append screenA109300Block04224_04352

def screenA109300Rows04352_04416 : List CellEndpoint := screenA109300Rows04352_04384++screenA109300Rows04384_04416
theorem screenA109300Block04352_04416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04352 screenA109300Boundary04416 screenA109300Rows04352_04416 :=
  screenA109300Block04352_04384.append screenA109300Block04384_04416

def screenA109300Rows04416_04480 : List CellEndpoint := screenA109300Rows04416_04448++screenA109300Rows04448_04480
theorem screenA109300Block04416_04480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04416 screenA109300Boundary04480 screenA109300Rows04416_04480 :=
  screenA109300Block04416_04448.append screenA109300Block04448_04480

def screenA109300Rows04352_04480 : List CellEndpoint := screenA109300Rows04352_04416++screenA109300Rows04416_04480
theorem screenA109300Block04352_04480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04352 screenA109300Boundary04480 screenA109300Rows04352_04480 :=
  screenA109300Block04352_04416.append screenA109300Block04416_04480

def screenA109300Rows04480_04544 : List CellEndpoint := screenA109300Rows04480_04512++screenA109300Rows04512_04544
theorem screenA109300Block04480_04544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04480 screenA109300Boundary04544 screenA109300Rows04480_04544 :=
  screenA109300Block04480_04512.append screenA109300Block04512_04544

def screenA109300Rows04544_04608 : List CellEndpoint := screenA109300Rows04544_04576++screenA109300Rows04576_04608
theorem screenA109300Block04544_04608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04544 screenA109300Boundary04608 screenA109300Rows04544_04608 :=
  screenA109300Block04544_04576.append screenA109300Block04576_04608

def screenA109300Rows04480_04608 : List CellEndpoint := screenA109300Rows04480_04544++screenA109300Rows04544_04608
theorem screenA109300Block04480_04608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04480 screenA109300Boundary04608 screenA109300Rows04480_04608 :=
  screenA109300Block04480_04544.append screenA109300Block04544_04608

def screenA109300Rows04352_04608 : List CellEndpoint := screenA109300Rows04352_04480++screenA109300Rows04480_04608
theorem screenA109300Block04352_04608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04352 screenA109300Boundary04608 screenA109300Rows04352_04608 :=
  screenA109300Block04352_04480.append screenA109300Block04480_04608

def screenA109300Rows04096_04608 : List CellEndpoint := screenA109300Rows04096_04352++screenA109300Rows04352_04608
theorem screenA109300Block04096_04608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary04608 screenA109300Rows04096_04608 :=
  screenA109300Block04096_04352.append screenA109300Block04352_04608

end V8.RealModel.ScreenGrid
