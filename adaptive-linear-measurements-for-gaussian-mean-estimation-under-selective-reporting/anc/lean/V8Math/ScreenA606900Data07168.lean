import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows07168_07200 : List CellEndpoint := [
  ⟨3933310,4189904⟩,
  ⟨3933243,4189840⟩,
  ⟨3933176,4189777⟩,
  ⟨3933109,4189714⟩,
  ⟨3933042,4189650⟩,
  ⟨3932975,4189587⟩,
  ⟨3932907,4189524⟩,
  ⟨3932840,4189461⟩,
  ⟨3932773,4189397⟩,
  ⟨3932706,4189334⟩,
  ⟨3932639,4189271⟩,
  ⟨3932572,4189208⟩,
  ⟨3932505,4189144⟩,
  ⟨3932438,4189081⟩,
  ⟨3932371,4189018⟩,
  ⟨3932304,4188955⟩,
  ⟨3932237,4188892⟩,
  ⟨3932170,4188828⟩,
  ⟨3932103,4188765⟩,
  ⟨3932036,4188702⟩,
  ⟨3931969,4188639⟩,
  ⟨3931902,4188576⟩,
  ⟨3931835,4188513⟩,
  ⟨3931768,4188450⟩,
  ⟨3931701,4188386⟩,
  ⟨3931634,4188323⟩,
  ⟨3931567,4188260⟩,
  ⟨3931500,4188197⟩,
  ⟨3931433,4188134⟩,
  ⟨3931366,4188071⟩,
  ⟨3931299,4188008⟩,
  ⟨3931232,4187945⟩
]

theorem screenA606900Block07168_07200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary07200 screenA606900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7168 screenA606900Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07200_07232 : List CellEndpoint := [
  ⟨3931165,4187882⟩,
  ⟨3931099,4187819⟩,
  ⟨3931032,4187756⟩,
  ⟨3930965,4187693⟩,
  ⟨3930898,4187629⟩,
  ⟨3930831,4187566⟩,
  ⟨3930764,4187503⟩,
  ⟨3930697,4187440⟩,
  ⟨3930631,4187377⟩,
  ⟨3930564,4187314⟩,
  ⟨3930497,4187251⟩,
  ⟨3930430,4187188⟩,
  ⟨3930363,4187126⟩,
  ⟨3930297,4187063⟩,
  ⟨3930230,4187000⟩,
  ⟨3930163,4186937⟩,
  ⟨3930096,4186874⟩,
  ⟨3930030,4186811⟩,
  ⟨3929963,4186748⟩,
  ⟨3929896,4186685⟩,
  ⟨3929829,4186622⟩,
  ⟨3929763,4186559⟩,
  ⟨3929696,4186496⟩,
  ⟨3929629,4186433⟩,
  ⟨3929562,4186371⟩,
  ⟨3929496,4186308⟩,
  ⟨3929429,4186245⟩,
  ⟨3929362,4186182⟩,
  ⟨3929296,4186119⟩,
  ⟨3929229,4186056⟩,
  ⟨3929162,4185993⟩,
  ⟨3929096,4185931⟩
]

theorem screenA606900Block07200_07232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07200 screenA606900Boundary07232 screenA606900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7200 screenA606900Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07232_07264 : List CellEndpoint := [
  ⟨3929029,4185868⟩,
  ⟨3928963,4185805⟩,
  ⟨3928896,4185742⟩,
  ⟨3928829,4185679⟩,
  ⟨3928763,4185617⟩,
  ⟨3928696,4185554⟩,
  ⟨3928630,4185491⟩,
  ⟨3928563,4185428⟩,
  ⟨3928496,4185366⟩,
  ⟨3928430,4185303⟩,
  ⟨3928363,4185240⟩,
  ⟨3928297,4185177⟩,
  ⟨3928230,4185115⟩,
  ⟨3928164,4185052⟩,
  ⟨3928097,4184989⟩,
  ⟨3928031,4184927⟩,
  ⟨3927964,4184864⟩,
  ⟨3927898,4184801⟩,
  ⟨3927831,4184739⟩,
  ⟨3927765,4184676⟩,
  ⟨3927698,4184613⟩,
  ⟨3927632,4184551⟩,
  ⟨3927565,4184488⟩,
  ⟨3927499,4184425⟩,
  ⟨3927432,4184363⟩,
  ⟨3927366,4184300⟩,
  ⟨3927300,4184237⟩,
  ⟨3927233,4184175⟩,
  ⟨3927167,4184112⟩,
  ⟨3927100,4184050⟩,
  ⟨3927034,4183987⟩,
  ⟨3926968,4183925⟩
]

theorem screenA606900Block07232_07264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07232 screenA606900Boundary07264 screenA606900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7232 screenA606900Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07264_07296 : List CellEndpoint := [
  ⟨3926901,4183862⟩,
  ⟨3926835,4183799⟩,
  ⟨3926768,4183737⟩,
  ⟨3926702,4183674⟩,
  ⟨3926636,4183612⟩,
  ⟨3926569,4183549⟩,
  ⟨3926503,4183487⟩,
  ⟨3926437,4183424⟩,
  ⟨3926370,4183362⟩,
  ⟨3926304,4183299⟩,
  ⟨3926238,4183237⟩,
  ⟨3926171,4183174⟩,
  ⟨3926105,4183112⟩,
  ⟨3926039,4183049⟩,
  ⟨3925973,4182987⟩,
  ⟨3925906,4182924⟩,
  ⟨3925840,4182862⟩,
  ⟨3925774,4182800⟩,
  ⟨3925708,4182737⟩,
  ⟨3925641,4182675⟩,
  ⟨3925575,4182612⟩,
  ⟨3925509,4182550⟩,
  ⟨3925443,4182488⟩,
  ⟨3925377,4182425⟩,
  ⟨3925310,4182363⟩,
  ⟨3925244,4182300⟩,
  ⟨3925178,4182238⟩,
  ⟨3925112,4182176⟩,
  ⟨3925046,4182113⟩,
  ⟨3924980,4182051⟩,
  ⟨3924913,4181989⟩,
  ⟨3924847,4181926⟩
]

theorem screenA606900Block07264_07296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07264 screenA606900Boundary07296 screenA606900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7264 screenA606900Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07296_07328 : List CellEndpoint := [
  ⟨3924781,4181864⟩,
  ⟨3924715,4181802⟩,
  ⟨3924649,4181739⟩,
  ⟨3924583,4181677⟩,
  ⟨3924517,4181615⟩,
  ⟨3924451,4181553⟩,
  ⟨3924385,4181490⟩,
  ⟨3924318,4181428⟩,
  ⟨3924252,4181366⟩,
  ⟨3924186,4181304⟩,
  ⟨3924120,4181241⟩,
  ⟨3924054,4181179⟩,
  ⟨3923988,4181117⟩,
  ⟨3923922,4181055⟩,
  ⟨3923856,4180992⟩,
  ⟨3923790,4180930⟩,
  ⟨3923724,4180868⟩,
  ⟨3923658,4180806⟩,
  ⟨3923592,4180744⟩,
  ⟨3923526,4180682⟩,
  ⟨3923460,4180619⟩,
  ⟨3923394,4180557⟩,
  ⟨3923328,4180495⟩,
  ⟨3923262,4180433⟩,
  ⟨3923196,4180371⟩,
  ⟨3923131,4180309⟩,
  ⟨3923065,4180247⟩,
  ⟨3922999,4180184⟩,
  ⟨3922933,4180122⟩,
  ⟨3922867,4180060⟩,
  ⟨3922801,4179998⟩,
  ⟨3922735,4179936⟩
]

theorem screenA606900Block07296_07328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07296 screenA606900Boundary07328 screenA606900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7296 screenA606900Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07328_07360 : List CellEndpoint := [
  ⟨3922669,4179874⟩,
  ⟨3922603,4179812⟩,
  ⟨3922538,4179750⟩,
  ⟨3922472,4179688⟩,
  ⟨3922406,4179626⟩,
  ⟨3922340,4179564⟩,
  ⟨3922274,4179502⟩,
  ⟨3922208,4179440⟩,
  ⟨3922143,4179378⟩,
  ⟨3922077,4179316⟩,
  ⟨3922011,4179254⟩,
  ⟨3921945,4179192⟩,
  ⟨3921879,4179130⟩,
  ⟨3921814,4179068⟩,
  ⟨3921748,4179006⟩,
  ⟨3921682,4178944⟩,
  ⟨3921616,4178882⟩,
  ⟨3921551,4178820⟩,
  ⟨3921485,4178758⟩,
  ⟨3921419,4178696⟩,
  ⟨3921354,4178634⟩,
  ⟨3921288,4178572⟩,
  ⟨3921222,4178510⟩,
  ⟨3921156,4178449⟩,
  ⟨3921091,4178387⟩,
  ⟨3921025,4178325⟩,
  ⟨3920959,4178263⟩,
  ⟨3920894,4178201⟩,
  ⟨3920828,4178139⟩,
  ⟨3920763,4178077⟩,
  ⟨3920697,4178015⟩,
  ⟨3920631,4177954⟩
]

theorem screenA606900Block07328_07360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07328 screenA606900Boundary07360 screenA606900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7328 screenA606900Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07360_07392 : List CellEndpoint := [
  ⟨3920566,4177892⟩,
  ⟨3920500,4177830⟩,
  ⟨3920434,4177768⟩,
  ⟨3920369,4177706⟩,
  ⟨3920303,4177645⟩,
  ⟨3920238,4177583⟩,
  ⟨3920172,4177521⟩,
  ⟨3920107,4177459⟩,
  ⟨3920041,4177397⟩,
  ⟨3919975,4177336⟩,
  ⟨3919910,4177274⟩,
  ⟨3919844,4177212⟩,
  ⟨3919779,4177150⟩,
  ⟨3919713,4177089⟩,
  ⟨3919648,4177027⟩,
  ⟨3919582,4176965⟩,
  ⟨3919517,4176904⟩,
  ⟨3919451,4176842⟩,
  ⟨3919386,4176780⟩,
  ⟨3919320,4176719⟩,
  ⟨3919255,4176657⟩,
  ⟨3919189,4176595⟩,
  ⟨3919124,4176534⟩,
  ⟨3919058,4176472⟩,
  ⟨3918993,4176410⟩,
  ⟨3918928,4176349⟩,
  ⟨3918862,4176287⟩,
  ⟨3918797,4176225⟩,
  ⟨3918731,4176164⟩,
  ⟨3918666,4176102⟩,
  ⟨3918601,4176041⟩,
  ⟨3918535,4175979⟩
]

theorem screenA606900Block07360_07392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07360 screenA606900Boundary07392 screenA606900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7360 screenA606900Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07392_07424 : List CellEndpoint := [
  ⟨3918470,4175917⟩,
  ⟨3918404,4175856⟩,
  ⟨3918339,4175794⟩,
  ⟨3918274,4175733⟩,
  ⟨3918208,4175671⟩,
  ⟨3918143,4175610⟩,
  ⟨3918078,4175548⟩,
  ⟨3918012,4175486⟩,
  ⟨3917947,4175425⟩,
  ⟨3917882,4175363⟩,
  ⟨3917817,4175302⟩,
  ⟨3917751,4175240⟩,
  ⟨3917686,4175179⟩,
  ⟨3917621,4175117⟩,
  ⟨3917555,4175056⟩,
  ⟨3917490,4174994⟩,
  ⟨3917425,4174933⟩,
  ⟨3917360,4174872⟩,
  ⟨3917294,4174810⟩,
  ⟨3917229,4174749⟩,
  ⟨3917164,4174687⟩,
  ⟨3917099,4174626⟩,
  ⟨3917034,4174564⟩,
  ⟨3916968,4174503⟩,
  ⟨3916903,4174442⟩,
  ⟨3916838,4174380⟩,
  ⟨3916773,4174319⟩,
  ⟨3916708,4174257⟩,
  ⟨3916642,4174196⟩,
  ⟨3916577,4174135⟩,
  ⟨3916512,4174073⟩,
  ⟨3916447,4174012⟩
]

theorem screenA606900Block07392_07424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07392 screenA606900Boundary07424 screenA606900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7392 screenA606900Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07424_07456 : List CellEndpoint := [
  ⟨3916382,4173951⟩,
  ⟨3916317,4173889⟩,
  ⟨3916252,4173828⟩,
  ⟨3916187,4173767⟩,
  ⟨3916121,4173705⟩,
  ⟨3916056,4173644⟩,
  ⟨3915991,4173583⟩,
  ⟨3915926,4173521⟩,
  ⟨3915861,4173460⟩,
  ⟨3915796,4173399⟩,
  ⟨3915731,4173338⟩,
  ⟨3915666,4173276⟩,
  ⟨3915601,4173215⟩,
  ⟨3915536,4173154⟩,
  ⟨3915471,4173093⟩,
  ⟨3915406,4173031⟩,
  ⟨3915341,4172970⟩,
  ⟨3915276,4172909⟩,
  ⟨3915211,4172848⟩,
  ⟨3915146,4172786⟩,
  ⟨3915081,4172725⟩,
  ⟨3915016,4172664⟩,
  ⟨3914951,4172603⟩,
  ⟨3914886,4172542⟩,
  ⟨3914821,4172481⟩,
  ⟨3914756,4172419⟩,
  ⟨3914691,4172358⟩,
  ⟨3914626,4172297⟩,
  ⟨3914561,4172236⟩,
  ⟨3914497,4172175⟩,
  ⟨3914432,4172114⟩,
  ⟨3914367,4172053⟩
]

theorem screenA606900Block07424_07456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07424 screenA606900Boundary07456 screenA606900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7424 screenA606900Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07456_07488 : List CellEndpoint := [
  ⟨3914302,4171991⟩,
  ⟨3914237,4171930⟩,
  ⟨3914172,4171869⟩,
  ⟨3914107,4171808⟩,
  ⟨3914042,4171747⟩,
  ⟨3913978,4171686⟩,
  ⟨3913913,4171625⟩,
  ⟨3913848,4171564⟩,
  ⟨3913783,4171503⟩,
  ⟨3913718,4171442⟩,
  ⟨3913653,4171381⟩,
  ⟨3913589,4171320⟩,
  ⟨3913524,4171259⟩,
  ⟨3913459,4171198⟩,
  ⟨3913394,4171137⟩,
  ⟨3913330,4171076⟩,
  ⟨3913265,4171015⟩,
  ⟨3913200,4170954⟩,
  ⟨3913135,4170893⟩,
  ⟨3913071,4170832⟩,
  ⟨3913006,4170771⟩,
  ⟨3912941,4170710⟩,
  ⟨3912876,4170649⟩,
  ⟨3912812,4170588⟩,
  ⟨3912747,4170527⟩,
  ⟨3912682,4170466⟩,
  ⟨3912618,4170405⟩,
  ⟨3912553,4170344⟩,
  ⟨3912488,4170283⟩,
  ⟨3912424,4170222⟩,
  ⟨3912359,4170162⟩,
  ⟨3912294,4170101⟩
]

theorem screenA606900Block07456_07488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07456 screenA606900Boundary07488 screenA606900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7456 screenA606900Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07488_07520 : List CellEndpoint := [
  ⟨3912230,4170040⟩,
  ⟨3912165,4169979⟩,
  ⟨3912100,4169918⟩,
  ⟨3912036,4169857⟩,
  ⟨3911971,4169796⟩,
  ⟨3911907,4169736⟩,
  ⟨3911842,4169675⟩,
  ⟨3911777,4169614⟩,
  ⟨3911713,4169553⟩,
  ⟨3911648,4169492⟩,
  ⟨3911584,4169432⟩,
  ⟨3911519,4169371⟩,
  ⟨3911455,4169310⟩,
  ⟨3911390,4169249⟩,
  ⟨3911325,4169188⟩,
  ⟨3911261,4169128⟩,
  ⟨3911196,4169067⟩,
  ⟨3911132,4169006⟩,
  ⟨3911067,4168945⟩,
  ⟨3911003,4168885⟩,
  ⟨3910938,4168824⟩,
  ⟨3910874,4168763⟩,
  ⟨3910809,4168702⟩,
  ⟨3910745,4168642⟩,
  ⟨3910680,4168581⟩,
  ⟨3910616,4168520⟩,
  ⟨3910552,4168460⟩,
  ⟨3910487,4168399⟩,
  ⟨3910423,4168338⟩,
  ⟨3910358,4168278⟩,
  ⟨3910294,4168217⟩,
  ⟨3910229,4168156⟩
]

theorem screenA606900Block07488_07520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07488 screenA606900Boundary07520 screenA606900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7488 screenA606900Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07520_07552 : List CellEndpoint := [
  ⟨3910165,4168096⟩,
  ⟨3910101,4168035⟩,
  ⟨3910036,4167974⟩,
  ⟨3909972,4167914⟩,
  ⟨3909908,4167853⟩,
  ⟨3909843,4167793⟩,
  ⟨3909779,4167732⟩,
  ⟨3909714,4167671⟩,
  ⟨3909650,4167611⟩,
  ⟨3909586,4167550⟩,
  ⟨3909521,4167490⟩,
  ⟨3909457,4167429⟩,
  ⟨3909393,4167369⟩,
  ⟨3909328,4167308⟩,
  ⟨3909264,4167248⟩,
  ⟨3909200,4167187⟩,
  ⟨3909136,4167126⟩,
  ⟨3909071,4167066⟩,
  ⟨3909007,4167005⟩,
  ⟨3908943,4166945⟩,
  ⟨3908879,4166884⟩,
  ⟨3908814,4166824⟩,
  ⟨3908750,4166764⟩,
  ⟨3908686,4166703⟩,
  ⟨3908622,4166643⟩,
  ⟨3908557,4166582⟩,
  ⟨3908493,4166522⟩,
  ⟨3908429,4166461⟩,
  ⟨3908365,4166401⟩,
  ⟨3908301,4166340⟩,
  ⟨3908236,4166280⟩,
  ⟨3908172,4166219⟩
]

theorem screenA606900Block07520_07552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07520 screenA606900Boundary07552 screenA606900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7520 screenA606900Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07552_07584 : List CellEndpoint := [
  ⟨3908108,4166159⟩,
  ⟨3908044,4166099⟩,
  ⟨3907980,4166038⟩,
  ⟨3907916,4165978⟩,
  ⟨3907851,4165918⟩,
  ⟨3907787,4165857⟩,
  ⟨3907723,4165797⟩,
  ⟨3907659,4165736⟩,
  ⟨3907595,4165676⟩,
  ⟨3907531,4165616⟩,
  ⟨3907467,4165555⟩,
  ⟨3907403,4165495⟩,
  ⟨3907339,4165435⟩,
  ⟨3907275,4165374⟩,
  ⟨3907211,4165314⟩,
  ⟨3907146,4165254⟩,
  ⟨3907082,4165194⟩,
  ⟨3907018,4165133⟩,
  ⟨3906954,4165073⟩,
  ⟨3906890,4165013⟩,
  ⟨3906826,4164952⟩,
  ⟨3906762,4164892⟩,
  ⟨3906698,4164832⟩,
  ⟨3906634,4164772⟩,
  ⟨3906570,4164711⟩,
  ⟨3906506,4164651⟩,
  ⟨3906442,4164591⟩,
  ⟨3906378,4164531⟩,
  ⟨3906314,4164471⟩,
  ⟨3906251,4164410⟩,
  ⟨3906187,4164350⟩,
  ⟨3906123,4164290⟩
]

theorem screenA606900Block07552_07584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07552 screenA606900Boundary07584 screenA606900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7552 screenA606900Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07584_07616 : List CellEndpoint := [
  ⟨3906059,4164230⟩,
  ⟨3905995,4164170⟩,
  ⟨3905931,4164109⟩,
  ⟨3905867,4164049⟩,
  ⟨3905803,4163989⟩,
  ⟨3905739,4163929⟩,
  ⟨3905675,4163869⟩,
  ⟨3905611,4163809⟩,
  ⟨3905548,4163749⟩,
  ⟨3905484,4163689⟩,
  ⟨3905420,4163628⟩,
  ⟨3905356,4163568⟩,
  ⟨3905292,4163508⟩,
  ⟨3905228,4163448⟩,
  ⟨3905164,4163388⟩,
  ⟨3905101,4163328⟩,
  ⟨3905037,4163268⟩,
  ⟨3904973,4163208⟩,
  ⟨3904909,4163148⟩,
  ⟨3904845,4163088⟩,
  ⟨3904782,4163028⟩,
  ⟨3904718,4162968⟩,
  ⟨3904654,4162908⟩,
  ⟨3904590,4162848⟩,
  ⟨3904527,4162788⟩,
  ⟨3904463,4162728⟩,
  ⟨3904399,4162668⟩,
  ⟨3904335,4162608⟩,
  ⟨3904272,4162548⟩,
  ⟨3904208,4162488⟩,
  ⟨3904144,4162428⟩,
  ⟨3904081,4162368⟩
]

theorem screenA606900Block07584_07616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07584 screenA606900Boundary07616 screenA606900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7584 screenA606900Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07616_07648 : List CellEndpoint := [
  ⟨3904017,4162308⟩,
  ⟨3903953,4162248⟩,
  ⟨3903889,4162188⟩,
  ⟨3903826,4162128⟩,
  ⟨3903762,4162068⟩,
  ⟨3903698,4162008⟩,
  ⟨3903635,4161948⟩,
  ⟨3903571,4161888⟩,
  ⟨3903508,4161828⟩,
  ⟨3903444,4161769⟩,
  ⟨3903380,4161709⟩,
  ⟨3903317,4161649⟩,
  ⟨3903253,4161589⟩,
  ⟨3903190,4161529⟩,
  ⟨3903126,4161469⟩,
  ⟨3903062,4161409⟩,
  ⟨3902999,4161350⟩,
  ⟨3902935,4161290⟩,
  ⟨3902872,4161230⟩,
  ⟨3902808,4161170⟩,
  ⟨3902745,4161110⟩,
  ⟨3902681,4161051⟩,
  ⟨3902617,4160991⟩,
  ⟨3902554,4160931⟩,
  ⟨3902490,4160871⟩,
  ⟨3902427,4160811⟩,
  ⟨3902363,4160752⟩,
  ⟨3902300,4160692⟩,
  ⟨3902236,4160632⟩,
  ⟨3902173,4160572⟩,
  ⟨3902109,4160513⟩,
  ⟨3902046,4160453⟩
]

theorem screenA606900Block07616_07648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07616 screenA606900Boundary07648 screenA606900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7616 screenA606900Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07648_07680 : List CellEndpoint := [
  ⟨3901982,4160393⟩,
  ⟨3901919,4160333⟩,
  ⟨3901856,4160274⟩,
  ⟨3901792,4160214⟩,
  ⟨3901729,4160154⟩,
  ⟨3901665,4160095⟩,
  ⟨3901602,4160035⟩,
  ⟨3901538,4159975⟩,
  ⟨3901475,4159916⟩,
  ⟨3901412,4159856⟩,
  ⟨3901348,4159796⟩,
  ⟨3901285,4159737⟩,
  ⟨3901221,4159677⟩,
  ⟨3901158,4159617⟩,
  ⟨3901095,4159558⟩,
  ⟨3901031,4159498⟩,
  ⟨3900968,4159438⟩,
  ⟨3900905,4159379⟩,
  ⟨3900841,4159319⟩,
  ⟨3900778,4159260⟩,
  ⟨3900715,4159200⟩,
  ⟨3900651,4159141⟩,
  ⟨3900588,4159081⟩,
  ⟨3900525,4159021⟩,
  ⟨3900462,4158962⟩,
  ⟨3900398,4158902⟩,
  ⟨3900335,4158843⟩,
  ⟨3900272,4158783⟩,
  ⟨3900208,4158724⟩,
  ⟨3900145,4158664⟩,
  ⟨3900082,4158605⟩,
  ⟨3900019,4158545⟩
]

theorem screenA606900Block07648_07680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07648 screenA606900Boundary07680 screenA606900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7648 screenA606900Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07168_07232 : List CellEndpoint := screenA606900Rows07168_07200++screenA606900Rows07200_07232
theorem screenA606900Block07168_07232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary07232 screenA606900Rows07168_07232 :=
  screenA606900Block07168_07200.append screenA606900Block07200_07232

def screenA606900Rows07232_07296 : List CellEndpoint := screenA606900Rows07232_07264++screenA606900Rows07264_07296
theorem screenA606900Block07232_07296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07232 screenA606900Boundary07296 screenA606900Rows07232_07296 :=
  screenA606900Block07232_07264.append screenA606900Block07264_07296

def screenA606900Rows07168_07296 : List CellEndpoint := screenA606900Rows07168_07232++screenA606900Rows07232_07296
theorem screenA606900Block07168_07296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary07296 screenA606900Rows07168_07296 :=
  screenA606900Block07168_07232.append screenA606900Block07232_07296

def screenA606900Rows07296_07360 : List CellEndpoint := screenA606900Rows07296_07328++screenA606900Rows07328_07360
theorem screenA606900Block07296_07360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07296 screenA606900Boundary07360 screenA606900Rows07296_07360 :=
  screenA606900Block07296_07328.append screenA606900Block07328_07360

def screenA606900Rows07360_07424 : List CellEndpoint := screenA606900Rows07360_07392++screenA606900Rows07392_07424
theorem screenA606900Block07360_07424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07360 screenA606900Boundary07424 screenA606900Rows07360_07424 :=
  screenA606900Block07360_07392.append screenA606900Block07392_07424

def screenA606900Rows07296_07424 : List CellEndpoint := screenA606900Rows07296_07360++screenA606900Rows07360_07424
theorem screenA606900Block07296_07424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07296 screenA606900Boundary07424 screenA606900Rows07296_07424 :=
  screenA606900Block07296_07360.append screenA606900Block07360_07424

def screenA606900Rows07168_07424 : List CellEndpoint := screenA606900Rows07168_07296++screenA606900Rows07296_07424
theorem screenA606900Block07168_07424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary07424 screenA606900Rows07168_07424 :=
  screenA606900Block07168_07296.append screenA606900Block07296_07424

def screenA606900Rows07424_07488 : List CellEndpoint := screenA606900Rows07424_07456++screenA606900Rows07456_07488
theorem screenA606900Block07424_07488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07424 screenA606900Boundary07488 screenA606900Rows07424_07488 :=
  screenA606900Block07424_07456.append screenA606900Block07456_07488

def screenA606900Rows07488_07552 : List CellEndpoint := screenA606900Rows07488_07520++screenA606900Rows07520_07552
theorem screenA606900Block07488_07552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07488 screenA606900Boundary07552 screenA606900Rows07488_07552 :=
  screenA606900Block07488_07520.append screenA606900Block07520_07552

def screenA606900Rows07424_07552 : List CellEndpoint := screenA606900Rows07424_07488++screenA606900Rows07488_07552
theorem screenA606900Block07424_07552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07424 screenA606900Boundary07552 screenA606900Rows07424_07552 :=
  screenA606900Block07424_07488.append screenA606900Block07488_07552

def screenA606900Rows07552_07616 : List CellEndpoint := screenA606900Rows07552_07584++screenA606900Rows07584_07616
theorem screenA606900Block07552_07616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07552 screenA606900Boundary07616 screenA606900Rows07552_07616 :=
  screenA606900Block07552_07584.append screenA606900Block07584_07616

def screenA606900Rows07616_07680 : List CellEndpoint := screenA606900Rows07616_07648++screenA606900Rows07648_07680
theorem screenA606900Block07616_07680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07616 screenA606900Boundary07680 screenA606900Rows07616_07680 :=
  screenA606900Block07616_07648.append screenA606900Block07648_07680

def screenA606900Rows07552_07680 : List CellEndpoint := screenA606900Rows07552_07616++screenA606900Rows07616_07680
theorem screenA606900Block07552_07680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07552 screenA606900Boundary07680 screenA606900Rows07552_07680 :=
  screenA606900Block07552_07616.append screenA606900Block07616_07680

def screenA606900Rows07424_07680 : List CellEndpoint := screenA606900Rows07424_07552++screenA606900Rows07552_07680
theorem screenA606900Block07424_07680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07424 screenA606900Boundary07680 screenA606900Rows07424_07680 :=
  screenA606900Block07424_07552.append screenA606900Block07552_07680

def screenA606900Rows07168_07680 : List CellEndpoint := screenA606900Rows07168_07424++screenA606900Rows07424_07680
theorem screenA606900Block07168_07680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary07680 screenA606900Rows07168_07680 :=
  screenA606900Block07168_07424.append screenA606900Block07424_07680

end V8.RealModel.ScreenGrid
