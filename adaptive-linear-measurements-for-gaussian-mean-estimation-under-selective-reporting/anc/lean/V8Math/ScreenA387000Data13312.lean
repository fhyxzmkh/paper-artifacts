import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows13312_13344 : List CellEndpoint := [
  ⟨3495697,3784023⟩,
  ⟨3495656,3783986⟩,
  ⟨3495614,3783949⟩,
  ⟨3495573,3783911⟩,
  ⟨3495531,3783874⟩,
  ⟨3495490,3783837⟩,
  ⟨3495448,3783799⟩,
  ⟨3495407,3783762⟩,
  ⟨3495365,3783725⟩,
  ⟨3495323,3783687⟩,
  ⟨3495282,3783650⟩,
  ⟨3495240,3783612⟩,
  ⟨3495199,3783575⟩,
  ⟨3495157,3783538⟩,
  ⟨3495116,3783500⟩,
  ⟨3495074,3783463⟩,
  ⟨3495033,3783426⟩,
  ⟨3494991,3783388⟩,
  ⟨3494950,3783351⟩,
  ⟨3494908,3783314⟩,
  ⟨3494866,3783276⟩,
  ⟨3494825,3783239⟩,
  ⟨3494783,3783202⟩,
  ⟨3494742,3783165⟩,
  ⟨3494700,3783127⟩,
  ⟨3494659,3783090⟩,
  ⟨3494617,3783053⟩,
  ⟨3494576,3783015⟩,
  ⟨3494534,3782978⟩,
  ⟨3494493,3782941⟩,
  ⟨3494451,3782903⟩,
  ⟨3494410,3782866⟩
]

theorem screenA387000Block13312_13344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary13344 screenA387000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13312 screenA387000Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13344_13376 : List CellEndpoint := [
  ⟨3494368,3782829⟩,
  ⟨3494327,3782791⟩,
  ⟨3494285,3782754⟩,
  ⟨3494244,3782717⟩,
  ⟨3494202,3782680⟩,
  ⟨3494161,3782642⟩,
  ⟨3494119,3782605⟩,
  ⟨3494078,3782568⟩,
  ⟨3494036,3782531⟩,
  ⟨3493995,3782493⟩,
  ⟨3493953,3782456⟩,
  ⟨3493912,3782419⟩,
  ⟨3493871,3782381⟩,
  ⟨3493829,3782344⟩,
  ⟨3493788,3782307⟩,
  ⟨3493746,3782270⟩,
  ⟨3493705,3782232⟩,
  ⟨3493663,3782195⟩,
  ⟨3493622,3782158⟩,
  ⟨3493580,3782121⟩,
  ⟨3493539,3782083⟩,
  ⟨3493497,3782046⟩,
  ⟨3493456,3782009⟩,
  ⟨3493415,3781972⟩,
  ⟨3493373,3781934⟩,
  ⟨3493332,3781897⟩,
  ⟨3493290,3781860⟩,
  ⟨3493249,3781823⟩,
  ⟨3493207,3781786⟩,
  ⟨3493166,3781748⟩,
  ⟨3493124,3781711⟩,
  ⟨3493083,3781674⟩
]

theorem screenA387000Block13344_13376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13344 screenA387000Boundary13376 screenA387000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13344 screenA387000Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13376_13408 : List CellEndpoint := [
  ⟨3493042,3781637⟩,
  ⟨3493000,3781599⟩,
  ⟨3492959,3781562⟩,
  ⟨3492917,3781525⟩,
  ⟨3492876,3781488⟩,
  ⟨3492835,3781451⟩,
  ⟨3492793,3781413⟩,
  ⟨3492752,3781376⟩,
  ⟨3492710,3781339⟩,
  ⟨3492669,3781302⟩,
  ⟨3492628,3781265⟩,
  ⟨3492586,3781227⟩,
  ⟨3492545,3781190⟩,
  ⟨3492503,3781153⟩,
  ⟨3492462,3781116⟩,
  ⟨3492421,3781079⟩,
  ⟨3492379,3781042⟩,
  ⟨3492338,3781004⟩,
  ⟨3492297,3780967⟩,
  ⟨3492255,3780930⟩,
  ⟨3492214,3780893⟩,
  ⟨3492172,3780856⟩,
  ⟨3492131,3780819⟩,
  ⟨3492090,3780781⟩,
  ⟨3492048,3780744⟩,
  ⟨3492007,3780707⟩,
  ⟨3491966,3780670⟩,
  ⟨3491924,3780633⟩,
  ⟨3491883,3780596⟩,
  ⟨3491842,3780558⟩,
  ⟨3491800,3780521⟩,
  ⟨3491759,3780484⟩
]

theorem screenA387000Block13376_13408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13376 screenA387000Boundary13408 screenA387000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13376 screenA387000Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13408_13440 : List CellEndpoint := [
  ⟨3491718,3780447⟩,
  ⟨3491676,3780410⟩,
  ⟨3491635,3780373⟩,
  ⟨3491594,3780336⟩,
  ⟨3491552,3780299⟩,
  ⟨3491511,3780261⟩,
  ⟨3491470,3780224⟩,
  ⟨3491428,3780187⟩,
  ⟨3491387,3780150⟩,
  ⟨3491346,3780113⟩,
  ⟨3491304,3780076⟩,
  ⟨3491263,3780039⟩,
  ⟨3491222,3780002⟩,
  ⟨3491180,3779965⟩,
  ⟨3491139,3779927⟩,
  ⟨3491098,3779890⟩,
  ⟨3491056,3779853⟩,
  ⟨3491015,3779816⟩,
  ⟨3490974,3779779⟩,
  ⟨3490932,3779742⟩,
  ⟨3490891,3779705⟩,
  ⟨3490850,3779668⟩,
  ⟨3490809,3779631⟩,
  ⟨3490767,3779594⟩,
  ⟨3490726,3779557⟩,
  ⟨3490685,3779519⟩,
  ⟨3490643,3779482⟩,
  ⟨3490602,3779445⟩,
  ⟨3490561,3779408⟩,
  ⟨3490520,3779371⟩,
  ⟨3490478,3779334⟩,
  ⟨3490437,3779297⟩
]

theorem screenA387000Block13408_13440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13408 screenA387000Boundary13440 screenA387000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13408 screenA387000Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13440_13472 : List CellEndpoint := [
  ⟨3490396,3779260⟩,
  ⟨3490354,3779223⟩,
  ⟨3490313,3779186⟩,
  ⟨3490272,3779149⟩,
  ⟨3490231,3779112⟩,
  ⟨3490189,3779075⟩,
  ⟨3490148,3779038⟩,
  ⟨3490107,3779001⟩,
  ⟨3490066,3778964⟩,
  ⟨3490024,3778927⟩,
  ⟨3489983,3778890⟩,
  ⟨3489942,3778853⟩,
  ⟨3489901,3778815⟩,
  ⟨3489859,3778778⟩,
  ⟨3489818,3778741⟩,
  ⟨3489777,3778704⟩,
  ⟨3489736,3778667⟩,
  ⟨3489695,3778630⟩,
  ⟨3489653,3778593⟩,
  ⟨3489612,3778556⟩,
  ⟨3489571,3778519⟩,
  ⟨3489530,3778482⟩,
  ⟨3489488,3778445⟩,
  ⟨3489447,3778408⟩,
  ⟨3489406,3778371⟩,
  ⟨3489365,3778334⟩,
  ⟨3489324,3778297⟩,
  ⟨3489282,3778260⟩,
  ⟨3489241,3778223⟩,
  ⟨3489200,3778186⟩,
  ⟨3489159,3778149⟩,
  ⟨3489118,3778112⟩
]

theorem screenA387000Block13440_13472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13440 screenA387000Boundary13472 screenA387000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13440 screenA387000Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13472_13504 : List CellEndpoint := [
  ⟨3489076,3778075⟩,
  ⟨3489035,3778038⟩,
  ⟨3488994,3778001⟩,
  ⟨3488953,3777964⟩,
  ⟨3488912,3777927⟩,
  ⟨3488870,3777891⟩,
  ⟨3488829,3777854⟩,
  ⟨3488788,3777817⟩,
  ⟨3488747,3777780⟩,
  ⟨3488706,3777743⟩,
  ⟨3488665,3777706⟩,
  ⟨3488623,3777669⟩,
  ⟨3488582,3777632⟩,
  ⟨3488541,3777595⟩,
  ⟨3488500,3777558⟩,
  ⟨3488459,3777521⟩,
  ⟨3488418,3777484⟩,
  ⟨3488376,3777447⟩,
  ⟨3488335,3777410⟩,
  ⟨3488294,3777373⟩,
  ⟨3488253,3777336⟩,
  ⟨3488212,3777299⟩,
  ⟨3488171,3777262⟩,
  ⟨3488130,3777225⟩,
  ⟨3488088,3777189⟩,
  ⟨3488047,3777152⟩,
  ⟨3488006,3777115⟩,
  ⟨3487965,3777078⟩,
  ⟨3487924,3777041⟩,
  ⟨3487883,3777004⟩,
  ⟨3487842,3776967⟩,
  ⟨3487801,3776930⟩
]

theorem screenA387000Block13472_13504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13472 screenA387000Boundary13504 screenA387000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13472 screenA387000Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13504_13536 : List CellEndpoint := [
  ⟨3487759,3776893⟩,
  ⟨3487718,3776856⟩,
  ⟨3487677,3776819⟩,
  ⟨3487636,3776783⟩,
  ⟨3487595,3776746⟩,
  ⟨3487554,3776709⟩,
  ⟨3487513,3776672⟩,
  ⟨3487472,3776635⟩,
  ⟨3487431,3776598⟩,
  ⟨3487390,3776561⟩,
  ⟨3487348,3776524⟩,
  ⟨3487307,3776487⟩,
  ⟨3487266,3776451⟩,
  ⟨3487225,3776414⟩,
  ⟨3487184,3776377⟩,
  ⟨3487143,3776340⟩,
  ⟨3487102,3776303⟩,
  ⟨3487061,3776266⟩,
  ⟨3487020,3776229⟩,
  ⟨3486979,3776193⟩,
  ⟨3486938,3776156⟩,
  ⟨3486897,3776119⟩,
  ⟨3486856,3776082⟩,
  ⟨3486814,3776045⟩,
  ⟨3486773,3776008⟩,
  ⟨3486732,3775971⟩,
  ⟨3486691,3775935⟩,
  ⟨3486650,3775898⟩,
  ⟨3486609,3775861⟩,
  ⟨3486568,3775824⟩,
  ⟨3486527,3775787⟩,
  ⟨3486486,3775750⟩
]

theorem screenA387000Block13504_13536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13504 screenA387000Boundary13536 screenA387000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13504 screenA387000Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13536_13568 : List CellEndpoint := [
  ⟨3486445,3775714⟩,
  ⟨3486404,3775677⟩,
  ⟨3486363,3775640⟩,
  ⟨3486322,3775603⟩,
  ⟨3486281,3775566⟩,
  ⟨3486240,3775530⟩,
  ⟨3486199,3775493⟩,
  ⟨3486158,3775456⟩,
  ⟨3486117,3775419⟩,
  ⟨3486076,3775382⟩,
  ⟨3486035,3775345⟩,
  ⟨3485994,3775309⟩,
  ⟨3485953,3775272⟩,
  ⟨3485912,3775235⟩,
  ⟨3485871,3775198⟩,
  ⟨3485830,3775161⟩,
  ⟨3485789,3775125⟩,
  ⟨3485748,3775088⟩,
  ⟨3485707,3775051⟩,
  ⟨3485666,3775014⟩,
  ⟨3485625,3774978⟩,
  ⟨3485584,3774941⟩,
  ⟨3485543,3774904⟩,
  ⟨3485502,3774867⟩,
  ⟨3485461,3774830⟩,
  ⟨3485420,3774794⟩,
  ⟨3485379,3774757⟩,
  ⟨3485338,3774720⟩,
  ⟨3485297,3774683⟩,
  ⟨3485256,3774647⟩,
  ⟨3485215,3774610⟩,
  ⟨3485174,3774573⟩
]

theorem screenA387000Block13536_13568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13536 screenA387000Boundary13568 screenA387000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13536 screenA387000Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13568_13600 : List CellEndpoint := [
  ⟨3485133,3774536⟩,
  ⟨3485092,3774500⟩,
  ⟨3485051,3774463⟩,
  ⟨3485010,3774426⟩,
  ⟨3484969,3774389⟩,
  ⟨3484928,3774353⟩,
  ⟨3484887,3774316⟩,
  ⟨3484846,3774279⟩,
  ⟨3484805,3774242⟩,
  ⟨3484765,3774206⟩,
  ⟨3484724,3774169⟩,
  ⟨3484683,3774132⟩,
  ⟨3484642,3774096⟩,
  ⟨3484601,3774059⟩,
  ⟨3484560,3774022⟩,
  ⟨3484519,3773985⟩,
  ⟨3484478,3773949⟩,
  ⟨3484437,3773912⟩,
  ⟨3484396,3773875⟩,
  ⟨3484355,3773839⟩,
  ⟨3484314,3773802⟩,
  ⟨3484273,3773765⟩,
  ⟨3484232,3773729⟩,
  ⟨3484192,3773692⟩,
  ⟨3484151,3773655⟩,
  ⟨3484110,3773618⟩,
  ⟨3484069,3773582⟩,
  ⟨3484028,3773545⟩,
  ⟨3483987,3773508⟩,
  ⟨3483946,3773472⟩,
  ⟨3483905,3773435⟩,
  ⟨3483864,3773398⟩
]

theorem screenA387000Block13568_13600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13568 screenA387000Boundary13600 screenA387000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13568 screenA387000Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13600_13632 : List CellEndpoint := [
  ⟨3483823,3773362⟩,
  ⟨3483783,3773325⟩,
  ⟨3483742,3773288⟩,
  ⟨3483701,3773252⟩,
  ⟨3483660,3773215⟩,
  ⟨3483619,3773178⟩,
  ⟨3483578,3773142⟩,
  ⟨3483537,3773105⟩,
  ⟨3483496,3773068⟩,
  ⟨3483455,3773032⟩,
  ⟨3483415,3772995⟩,
  ⟨3483374,3772958⟩,
  ⟨3483333,3772922⟩,
  ⟨3483292,3772885⟩,
  ⟨3483251,3772848⟩,
  ⟨3483210,3772812⟩,
  ⟨3483169,3772775⟩,
  ⟨3483129,3772739⟩,
  ⟨3483088,3772702⟩,
  ⟨3483047,3772665⟩,
  ⟨3483006,3772629⟩,
  ⟨3482965,3772592⟩,
  ⟨3482924,3772555⟩,
  ⟨3482883,3772519⟩,
  ⟨3482843,3772482⟩,
  ⟨3482802,3772446⟩,
  ⟨3482761,3772409⟩,
  ⟨3482720,3772372⟩,
  ⟨3482679,3772336⟩,
  ⟨3482638,3772299⟩,
  ⟨3482598,3772263⟩,
  ⟨3482557,3772226⟩
]

theorem screenA387000Block13600_13632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13600 screenA387000Boundary13632 screenA387000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13600 screenA387000Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13632_13664 : List CellEndpoint := [
  ⟨3482516,3772189⟩,
  ⟨3482475,3772153⟩,
  ⟨3482434,3772116⟩,
  ⟨3482394,3772080⟩,
  ⟨3482353,3772043⟩,
  ⟨3482312,3772006⟩,
  ⟨3482271,3771970⟩,
  ⟨3482230,3771933⟩,
  ⟨3482190,3771897⟩,
  ⟨3482149,3771860⟩,
  ⟨3482108,3771824⟩,
  ⟨3482067,3771787⟩,
  ⟨3482026,3771750⟩,
  ⟨3481986,3771714⟩,
  ⟨3481945,3771677⟩,
  ⟨3481904,3771641⟩,
  ⟨3481863,3771604⟩,
  ⟨3481822,3771568⟩,
  ⟨3481782,3771531⟩,
  ⟨3481741,3771494⟩,
  ⟨3481700,3771458⟩,
  ⟨3481659,3771421⟩,
  ⟨3481619,3771385⟩,
  ⟨3481578,3771348⟩,
  ⟨3481537,3771312⟩,
  ⟨3481496,3771275⟩,
  ⟨3481456,3771239⟩,
  ⟨3481415,3771202⟩,
  ⟨3481374,3771166⟩,
  ⟨3481333,3771129⟩,
  ⟨3481293,3771093⟩,
  ⟨3481252,3771056⟩
]

theorem screenA387000Block13632_13664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13632 screenA387000Boundary13664 screenA387000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13632 screenA387000Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13664_13696 : List CellEndpoint := [
  ⟨3481211,3771019⟩,
  ⟨3481170,3770983⟩,
  ⟨3481130,3770946⟩,
  ⟨3481089,3770910⟩,
  ⟨3481048,3770873⟩,
  ⟨3481007,3770837⟩,
  ⟨3480967,3770800⟩,
  ⟨3480926,3770764⟩,
  ⟨3480885,3770727⟩,
  ⟨3480844,3770691⟩,
  ⟨3480804,3770654⟩,
  ⟨3480763,3770618⟩,
  ⟨3480722,3770581⟩,
  ⟨3480682,3770545⟩,
  ⟨3480641,3770508⟩,
  ⟨3480600,3770472⟩,
  ⟨3480559,3770435⟩,
  ⟨3480519,3770399⟩,
  ⟨3480478,3770362⟩,
  ⟨3480437,3770326⟩,
  ⟨3480397,3770290⟩,
  ⟨3480356,3770253⟩,
  ⟨3480315,3770217⟩,
  ⟨3480275,3770180⟩,
  ⟨3480234,3770144⟩,
  ⟨3480193,3770107⟩,
  ⟨3480153,3770071⟩,
  ⟨3480112,3770034⟩,
  ⟨3480071,3769998⟩,
  ⟨3480031,3769961⟩,
  ⟨3479990,3769925⟩,
  ⟨3479949,3769888⟩
]

theorem screenA387000Block13664_13696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13664 screenA387000Boundary13696 screenA387000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13664 screenA387000Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13696_13728 : List CellEndpoint := [
  ⟨3479909,3769852⟩,
  ⟨3479868,3769816⟩,
  ⟨3479827,3769779⟩,
  ⟨3479787,3769743⟩,
  ⟨3479746,3769706⟩,
  ⟨3479705,3769670⟩,
  ⟨3479665,3769633⟩,
  ⟨3479624,3769597⟩,
  ⟨3479583,3769560⟩,
  ⟨3479543,3769524⟩,
  ⟨3479502,3769488⟩,
  ⟨3479461,3769451⟩,
  ⟨3479421,3769415⟩,
  ⟨3479380,3769378⟩,
  ⟨3479339,3769342⟩,
  ⟨3479299,3769306⟩,
  ⟨3479258,3769269⟩,
  ⟨3479218,3769233⟩,
  ⟨3479177,3769196⟩,
  ⟨3479136,3769160⟩,
  ⟨3479096,3769124⟩,
  ⟨3479055,3769087⟩,
  ⟨3479014,3769051⟩,
  ⟨3478974,3769014⟩,
  ⟨3478933,3768978⟩,
  ⟨3478893,3768942⟩,
  ⟨3478852,3768905⟩,
  ⟨3478811,3768869⟩,
  ⟨3478771,3768832⟩,
  ⟨3478730,3768796⟩,
  ⟨3478690,3768760⟩,
  ⟨3478649,3768723⟩
]

theorem screenA387000Block13696_13728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13696 screenA387000Boundary13728 screenA387000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13696 screenA387000Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13728_13760 : List CellEndpoint := [
  ⟨3478608,3768687⟩,
  ⟨3478568,3768651⟩,
  ⟨3478527,3768614⟩,
  ⟨3478487,3768578⟩,
  ⟨3478446,3768541⟩,
  ⟨3478406,3768505⟩,
  ⟨3478365,3768469⟩,
  ⟨3478324,3768432⟩,
  ⟨3478284,3768396⟩,
  ⟨3478243,3768360⟩,
  ⟨3478203,3768323⟩,
  ⟨3478162,3768287⟩,
  ⟨3478122,3768251⟩,
  ⟨3478081,3768214⟩,
  ⟨3478040,3768178⟩,
  ⟨3478000,3768142⟩,
  ⟨3477959,3768105⟩,
  ⟨3477919,3768069⟩,
  ⟨3477878,3768033⟩,
  ⟨3477838,3767996⟩,
  ⟨3477797,3767960⟩,
  ⟨3477756,3767924⟩,
  ⟨3477716,3767887⟩,
  ⟨3477675,3767851⟩,
  ⟨3477635,3767815⟩,
  ⟨3477594,3767778⟩,
  ⟨3477554,3767742⟩,
  ⟨3477513,3767706⟩,
  ⟨3477473,3767669⟩,
  ⟨3477432,3767633⟩,
  ⟨3477392,3767597⟩,
  ⟨3477351,3767561⟩
]

theorem screenA387000Block13728_13760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13728 screenA387000Boundary13760 screenA387000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13728 screenA387000Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13760_13792 : List CellEndpoint := [
  ⟨3477311,3767524⟩,
  ⟨3477270,3767488⟩,
  ⟨3477229,3767452⟩,
  ⟨3477189,3767415⟩,
  ⟨3477148,3767379⟩,
  ⟨3477108,3767343⟩,
  ⟨3477067,3767306⟩,
  ⟨3477027,3767270⟩,
  ⟨3476986,3767234⟩,
  ⟨3476946,3767198⟩,
  ⟨3476905,3767161⟩,
  ⟨3476865,3767125⟩,
  ⟨3476824,3767089⟩,
  ⟨3476784,3767053⟩,
  ⟨3476743,3767016⟩,
  ⟨3476703,3766980⟩,
  ⟨3476662,3766944⟩,
  ⟨3476622,3766908⟩,
  ⟨3476581,3766871⟩,
  ⟨3476541,3766835⟩,
  ⟨3476501,3766799⟩,
  ⟨3476460,3766763⟩,
  ⟨3476420,3766726⟩,
  ⟨3476379,3766690⟩,
  ⟨3476339,3766654⟩,
  ⟨3476298,3766618⟩,
  ⟨3476258,3766581⟩,
  ⟨3476217,3766545⟩,
  ⟨3476177,3766509⟩,
  ⟨3476136,3766473⟩,
  ⟨3476096,3766436⟩,
  ⟨3476055,3766400⟩
]

theorem screenA387000Block13760_13792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13760 screenA387000Boundary13792 screenA387000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13760 screenA387000Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13792_13824 : List CellEndpoint := [
  ⟨3476015,3766364⟩,
  ⟨3475975,3766328⟩,
  ⟨3475934,3766291⟩,
  ⟨3475894,3766255⟩,
  ⟨3475853,3766219⟩,
  ⟨3475813,3766183⟩,
  ⟨3475772,3766147⟩,
  ⟨3475732,3766110⟩,
  ⟨3475691,3766074⟩,
  ⟨3475651,3766038⟩,
  ⟨3475611,3766002⟩,
  ⟨3475570,3765966⟩,
  ⟨3475530,3765929⟩,
  ⟨3475489,3765893⟩,
  ⟨3475449,3765857⟩,
  ⟨3475408,3765821⟩,
  ⟨3475368,3765785⟩,
  ⟨3475328,3765748⟩,
  ⟨3475287,3765712⟩,
  ⟨3475247,3765676⟩,
  ⟨3475206,3765640⟩,
  ⟨3475166,3765604⟩,
  ⟨3475126,3765568⟩,
  ⟨3475085,3765531⟩,
  ⟨3475045,3765495⟩,
  ⟨3475004,3765459⟩,
  ⟨3474964,3765423⟩,
  ⟨3474924,3765387⟩,
  ⟨3474883,3765351⟩,
  ⟨3474843,3765314⟩,
  ⟨3474802,3765278⟩,
  ⟨3474762,3765242⟩
]

theorem screenA387000Block13792_13824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13792 screenA387000Boundary13824 screenA387000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13792 screenA387000Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13312_13376 : List CellEndpoint := screenA387000Rows13312_13344++screenA387000Rows13344_13376
theorem screenA387000Block13312_13376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary13376 screenA387000Rows13312_13376 :=
  screenA387000Block13312_13344.append screenA387000Block13344_13376

def screenA387000Rows13376_13440 : List CellEndpoint := screenA387000Rows13376_13408++screenA387000Rows13408_13440
theorem screenA387000Block13376_13440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13376 screenA387000Boundary13440 screenA387000Rows13376_13440 :=
  screenA387000Block13376_13408.append screenA387000Block13408_13440

def screenA387000Rows13312_13440 : List CellEndpoint := screenA387000Rows13312_13376++screenA387000Rows13376_13440
theorem screenA387000Block13312_13440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary13440 screenA387000Rows13312_13440 :=
  screenA387000Block13312_13376.append screenA387000Block13376_13440

def screenA387000Rows13440_13504 : List CellEndpoint := screenA387000Rows13440_13472++screenA387000Rows13472_13504
theorem screenA387000Block13440_13504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13440 screenA387000Boundary13504 screenA387000Rows13440_13504 :=
  screenA387000Block13440_13472.append screenA387000Block13472_13504

def screenA387000Rows13504_13568 : List CellEndpoint := screenA387000Rows13504_13536++screenA387000Rows13536_13568
theorem screenA387000Block13504_13568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13504 screenA387000Boundary13568 screenA387000Rows13504_13568 :=
  screenA387000Block13504_13536.append screenA387000Block13536_13568

def screenA387000Rows13440_13568 : List CellEndpoint := screenA387000Rows13440_13504++screenA387000Rows13504_13568
theorem screenA387000Block13440_13568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13440 screenA387000Boundary13568 screenA387000Rows13440_13568 :=
  screenA387000Block13440_13504.append screenA387000Block13504_13568

def screenA387000Rows13312_13568 : List CellEndpoint := screenA387000Rows13312_13440++screenA387000Rows13440_13568
theorem screenA387000Block13312_13568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary13568 screenA387000Rows13312_13568 :=
  screenA387000Block13312_13440.append screenA387000Block13440_13568

def screenA387000Rows13568_13632 : List CellEndpoint := screenA387000Rows13568_13600++screenA387000Rows13600_13632
theorem screenA387000Block13568_13632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13568 screenA387000Boundary13632 screenA387000Rows13568_13632 :=
  screenA387000Block13568_13600.append screenA387000Block13600_13632

def screenA387000Rows13632_13696 : List CellEndpoint := screenA387000Rows13632_13664++screenA387000Rows13664_13696
theorem screenA387000Block13632_13696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13632 screenA387000Boundary13696 screenA387000Rows13632_13696 :=
  screenA387000Block13632_13664.append screenA387000Block13664_13696

def screenA387000Rows13568_13696 : List CellEndpoint := screenA387000Rows13568_13632++screenA387000Rows13632_13696
theorem screenA387000Block13568_13696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13568 screenA387000Boundary13696 screenA387000Rows13568_13696 :=
  screenA387000Block13568_13632.append screenA387000Block13632_13696

def screenA387000Rows13696_13760 : List CellEndpoint := screenA387000Rows13696_13728++screenA387000Rows13728_13760
theorem screenA387000Block13696_13760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13696 screenA387000Boundary13760 screenA387000Rows13696_13760 :=
  screenA387000Block13696_13728.append screenA387000Block13728_13760

def screenA387000Rows13760_13824 : List CellEndpoint := screenA387000Rows13760_13792++screenA387000Rows13792_13824
theorem screenA387000Block13760_13824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13760 screenA387000Boundary13824 screenA387000Rows13760_13824 :=
  screenA387000Block13760_13792.append screenA387000Block13792_13824

def screenA387000Rows13696_13824 : List CellEndpoint := screenA387000Rows13696_13760++screenA387000Rows13760_13824
theorem screenA387000Block13696_13824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13696 screenA387000Boundary13824 screenA387000Rows13696_13824 :=
  screenA387000Block13696_13760.append screenA387000Block13760_13824

def screenA387000Rows13568_13824 : List CellEndpoint := screenA387000Rows13568_13696++screenA387000Rows13696_13824
theorem screenA387000Block13568_13824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13568 screenA387000Boundary13824 screenA387000Rows13568_13824 :=
  screenA387000Block13568_13696.append screenA387000Block13696_13824

def screenA387000Rows13312_13824 : List CellEndpoint := screenA387000Rows13312_13568++screenA387000Rows13568_13824
theorem screenA387000Block13312_13824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary13824 screenA387000Rows13312_13824 :=
  screenA387000Block13312_13568.append screenA387000Block13568_13824

end V8.RealModel.ScreenGrid
