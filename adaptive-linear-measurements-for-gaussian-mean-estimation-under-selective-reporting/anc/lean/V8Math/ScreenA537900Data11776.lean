import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows11776_11808 : List CellEndpoint := [
  ⟨3653441,3929624⟩,
  ⟨3653396,3929583⟩,
  ⟨3653351,3929542⟩,
  ⟨3653306,3929502⟩,
  ⟨3653262,3929461⟩,
  ⟨3653217,3929420⟩,
  ⟨3653172,3929379⟩,
  ⟨3653127,3929338⟩,
  ⟨3653082,3929297⟩,
  ⟨3653038,3929257⟩,
  ⟨3652993,3929216⟩,
  ⟨3652948,3929175⟩,
  ⟨3652903,3929134⟩,
  ⟨3652859,3929093⟩,
  ⟨3652814,3929053⟩,
  ⟨3652769,3929012⟩,
  ⟨3652724,3928971⟩,
  ⟨3652679,3928930⟩,
  ⟨3652635,3928889⟩,
  ⟨3652590,3928849⟩,
  ⟨3652545,3928808⟩,
  ⟨3652500,3928767⟩,
  ⟨3652456,3928726⟩,
  ⟨3652411,3928686⟩,
  ⟨3652366,3928645⟩,
  ⟨3652321,3928604⟩,
  ⟨3652277,3928563⟩,
  ⟨3652232,3928522⟩,
  ⟨3652187,3928482⟩,
  ⟨3652142,3928441⟩,
  ⟨3652098,3928400⟩,
  ⟨3652053,3928359⟩
]

theorem screenA537900Block11776_11808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11776 screenA537900Boundary11808 screenA537900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11776 screenA537900Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11808_11840 : List CellEndpoint := [
  ⟨3652008,3928319⟩,
  ⟨3651964,3928278⟩,
  ⟨3651919,3928237⟩,
  ⟨3651874,3928197⟩,
  ⟨3651829,3928156⟩,
  ⟨3651785,3928115⟩,
  ⟨3651740,3928074⟩,
  ⟨3651695,3928034⟩,
  ⟨3651651,3927993⟩,
  ⟨3651606,3927952⟩,
  ⟨3651561,3927911⟩,
  ⟨3651517,3927871⟩,
  ⟨3651472,3927830⟩,
  ⟨3651427,3927789⟩,
  ⟨3651382,3927749⟩,
  ⟨3651338,3927708⟩,
  ⟨3651293,3927667⟩,
  ⟨3651248,3927627⟩,
  ⟨3651204,3927586⟩,
  ⟨3651159,3927545⟩,
  ⟨3651114,3927505⟩,
  ⟨3651070,3927464⟩,
  ⟨3651025,3927423⟩,
  ⟨3650980,3927382⟩,
  ⟨3650936,3927342⟩,
  ⟨3650891,3927301⟩,
  ⟨3650847,3927260⟩,
  ⟨3650802,3927220⟩,
  ⟨3650757,3927179⟩,
  ⟨3650713,3927139⟩,
  ⟨3650668,3927098⟩,
  ⟨3650623,3927057⟩
]

theorem screenA537900Block11808_11840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11808 screenA537900Boundary11840 screenA537900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11808 screenA537900Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11840_11872 : List CellEndpoint := [
  ⟨3650579,3927017⟩,
  ⟨3650534,3926976⟩,
  ⟨3650490,3926935⟩,
  ⟨3650445,3926895⟩,
  ⟨3650400,3926854⟩,
  ⟨3650356,3926813⟩,
  ⟨3650311,3926773⟩,
  ⟨3650266,3926732⟩,
  ⟨3650222,3926692⟩,
  ⟨3650177,3926651⟩,
  ⟨3650133,3926610⟩,
  ⟨3650088,3926570⟩,
  ⟨3650043,3926529⟩,
  ⟨3649999,3926488⟩,
  ⟨3649954,3926448⟩,
  ⟨3649910,3926407⟩,
  ⟨3649865,3926367⟩,
  ⟨3649821,3926326⟩,
  ⟨3649776,3926285⟩,
  ⟨3649731,3926245⟩,
  ⟨3649687,3926204⟩,
  ⟨3649642,3926164⟩,
  ⟨3649598,3926123⟩,
  ⟨3649553,3926083⟩,
  ⟨3649509,3926042⟩,
  ⟨3649464,3926001⟩,
  ⟨3649420,3925961⟩,
  ⟨3649375,3925920⟩,
  ⟨3649331,3925880⟩,
  ⟨3649286,3925839⟩,
  ⟨3649241,3925799⟩,
  ⟨3649197,3925758⟩
]

theorem screenA537900Block11840_11872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11840 screenA537900Boundary11872 screenA537900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11840 screenA537900Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11872_11904 : List CellEndpoint := [
  ⟨3649152,3925718⟩,
  ⟨3649108,3925677⟩,
  ⟨3649063,3925636⟩,
  ⟨3649019,3925596⟩,
  ⟨3648974,3925555⟩,
  ⟨3648930,3925515⟩,
  ⟨3648885,3925474⟩,
  ⟨3648841,3925434⟩,
  ⟨3648796,3925393⟩,
  ⟨3648752,3925353⟩,
  ⟨3648707,3925312⟩,
  ⟨3648663,3925272⟩,
  ⟨3648618,3925231⟩,
  ⟨3648574,3925191⟩,
  ⟨3648529,3925150⟩,
  ⟨3648485,3925110⟩,
  ⟨3648440,3925069⟩,
  ⟨3648396,3925029⟩,
  ⟨3648352,3924988⟩,
  ⟨3648307,3924948⟩,
  ⟨3648263,3924907⟩,
  ⟨3648218,3924867⟩,
  ⟨3648174,3924826⟩,
  ⟨3648129,3924786⟩,
  ⟨3648085,3924745⟩,
  ⟨3648040,3924705⟩,
  ⟨3647996,3924664⟩,
  ⟨3647951,3924624⟩,
  ⟨3647907,3924583⟩,
  ⟨3647863,3924543⟩,
  ⟨3647818,3924502⟩,
  ⟨3647774,3924462⟩
]

theorem screenA537900Block11872_11904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11872 screenA537900Boundary11904 screenA537900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11872 screenA537900Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11904_11936 : List CellEndpoint := [
  ⟨3647729,3924422⟩,
  ⟨3647685,3924381⟩,
  ⟨3647640,3924341⟩,
  ⟨3647596,3924300⟩,
  ⟨3647552,3924260⟩,
  ⟨3647507,3924219⟩,
  ⟨3647463,3924179⟩,
  ⟨3647418,3924139⟩,
  ⟨3647374,3924098⟩,
  ⟨3647330,3924058⟩,
  ⟨3647285,3924017⟩,
  ⟨3647241,3923977⟩,
  ⟨3647196,3923936⟩,
  ⟨3647152,3923896⟩,
  ⟨3647108,3923856⟩,
  ⟨3647063,3923815⟩,
  ⟨3647019,3923775⟩,
  ⟨3646974,3923734⟩,
  ⟨3646930,3923694⟩,
  ⟨3646886,3923654⟩,
  ⟨3646841,3923613⟩,
  ⟨3646797,3923573⟩,
  ⟨3646753,3923532⟩,
  ⟨3646708,3923492⟩,
  ⟨3646664,3923452⟩,
  ⟨3646619,3923411⟩,
  ⟨3646575,3923371⟩,
  ⟨3646531,3923331⟩,
  ⟨3646486,3923290⟩,
  ⟨3646442,3923250⟩,
  ⟨3646398,3923209⟩,
  ⟨3646353,3923169⟩
]

theorem screenA537900Block11904_11936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11904 screenA537900Boundary11936 screenA537900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11904 screenA537900Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11936_11968 : List CellEndpoint := [
  ⟨3646309,3923129⟩,
  ⟨3646265,3923088⟩,
  ⟨3646220,3923048⟩,
  ⟨3646176,3923008⟩,
  ⟨3646132,3922967⟩,
  ⟨3646087,3922927⟩,
  ⟨3646043,3922887⟩,
  ⟨3645999,3922846⟩,
  ⟨3645954,3922806⟩,
  ⟨3645910,3922766⟩,
  ⟨3645866,3922725⟩,
  ⟨3645821,3922685⟩,
  ⟨3645777,3922645⟩,
  ⟨3645733,3922604⟩,
  ⟨3645689,3922564⟩,
  ⟨3645644,3922524⟩,
  ⟨3645600,3922483⟩,
  ⟨3645556,3922443⟩,
  ⟨3645511,3922403⟩,
  ⟨3645467,3922363⟩,
  ⟨3645423,3922322⟩,
  ⟨3645379,3922282⟩,
  ⟨3645334,3922242⟩,
  ⟨3645290,3922201⟩,
  ⟨3645246,3922161⟩,
  ⟨3645201,3922121⟩,
  ⟨3645157,3922081⟩,
  ⟨3645113,3922040⟩,
  ⟨3645069,3922000⟩,
  ⟨3645024,3921960⟩,
  ⟨3644980,3921920⟩,
  ⟨3644936,3921879⟩
]

theorem screenA537900Block11936_11968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11936 screenA537900Boundary11968 screenA537900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11936 screenA537900Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11968_12000 : List CellEndpoint := [
  ⟨3644892,3921839⟩,
  ⟨3644847,3921799⟩,
  ⟨3644803,3921758⟩,
  ⟨3644759,3921718⟩,
  ⟨3644715,3921678⟩,
  ⟨3644670,3921638⟩,
  ⟨3644626,3921598⟩,
  ⟨3644582,3921557⟩,
  ⟨3644538,3921517⟩,
  ⟨3644494,3921477⟩,
  ⟨3644449,3921437⟩,
  ⟨3644405,3921396⟩,
  ⟨3644361,3921356⟩,
  ⟨3644317,3921316⟩,
  ⟨3644272,3921276⟩,
  ⟨3644228,3921235⟩,
  ⟨3644184,3921195⟩,
  ⟨3644140,3921155⟩,
  ⟨3644096,3921115⟩,
  ⟨3644052,3921075⟩,
  ⟨3644007,3921034⟩,
  ⟨3643963,3920994⟩,
  ⟨3643919,3920954⟩,
  ⟨3643875,3920914⟩,
  ⟨3643831,3920874⟩,
  ⟨3643786,3920834⟩,
  ⟨3643742,3920793⟩,
  ⟨3643698,3920753⟩,
  ⟨3643654,3920713⟩,
  ⟨3643610,3920673⟩,
  ⟨3643566,3920633⟩,
  ⟨3643521,3920592⟩
]

theorem screenA537900Block11968_12000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11968 screenA537900Boundary12000 screenA537900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 11968 screenA537900Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12000_12032 : List CellEndpoint := [
  ⟨3643477,3920552⟩,
  ⟨3643433,3920512⟩,
  ⟨3643389,3920472⟩,
  ⟨3643345,3920432⟩,
  ⟨3643301,3920392⟩,
  ⟨3643257,3920352⟩,
  ⟨3643213,3920311⟩,
  ⟨3643168,3920271⟩,
  ⟨3643124,3920231⟩,
  ⟨3643080,3920191⟩,
  ⟨3643036,3920151⟩,
  ⟨3642992,3920111⟩,
  ⟨3642948,3920071⟩,
  ⟨3642904,3920030⟩,
  ⟨3642860,3919990⟩,
  ⟨3642816,3919950⟩,
  ⟨3642771,3919910⟩,
  ⟨3642727,3919870⟩,
  ⟨3642683,3919830⟩,
  ⟨3642639,3919790⟩,
  ⟨3642595,3919750⟩,
  ⟨3642551,3919710⟩,
  ⟨3642507,3919669⟩,
  ⟨3642463,3919629⟩,
  ⟨3642419,3919589⟩,
  ⟨3642375,3919549⟩,
  ⟨3642331,3919509⟩,
  ⟨3642286,3919469⟩,
  ⟨3642242,3919429⟩,
  ⟨3642198,3919389⟩,
  ⟨3642154,3919349⟩,
  ⟨3642110,3919309⟩
]

theorem screenA537900Block12000_12032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12000 screenA537900Boundary12032 screenA537900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12000 screenA537900Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12032_12064 : List CellEndpoint := [
  ⟨3642066,3919269⟩,
  ⟨3642022,3919229⟩,
  ⟨3641978,3919189⟩,
  ⟨3641934,3919148⟩,
  ⟨3641890,3919108⟩,
  ⟨3641846,3919068⟩,
  ⟨3641802,3919028⟩,
  ⟨3641758,3918988⟩,
  ⟨3641714,3918948⟩,
  ⟨3641670,3918908⟩,
  ⟨3641626,3918868⟩,
  ⟨3641582,3918828⟩,
  ⟨3641538,3918788⟩,
  ⟨3641494,3918748⟩,
  ⟨3641450,3918708⟩,
  ⟨3641406,3918668⟩,
  ⟨3641362,3918628⟩,
  ⟨3641318,3918588⟩,
  ⟨3641274,3918548⟩,
  ⟨3641230,3918508⟩,
  ⟨3641186,3918468⟩,
  ⟨3641142,3918428⟩,
  ⟨3641098,3918388⟩,
  ⟨3641054,3918348⟩,
  ⟨3641010,3918308⟩,
  ⟨3640966,3918268⟩,
  ⟨3640922,3918228⟩,
  ⟨3640878,3918188⟩,
  ⟨3640834,3918148⟩,
  ⟨3640790,3918108⟩,
  ⟨3640746,3918068⟩,
  ⟨3640702,3918028⟩
]

theorem screenA537900Block12032_12064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12032 screenA537900Boundary12064 screenA537900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12032 screenA537900Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12064_12096 : List CellEndpoint := [
  ⟨3640658,3917988⟩,
  ⟨3640614,3917948⟩,
  ⟨3640570,3917908⟩,
  ⟨3640526,3917868⟩,
  ⟨3640482,3917828⟩,
  ⟨3640438,3917788⟩,
  ⟨3640394,3917748⟩,
  ⟨3640350,3917708⟩,
  ⟨3640306,3917668⟩,
  ⟨3640262,3917628⟩,
  ⟨3640218,3917588⟩,
  ⟨3640174,3917549⟩,
  ⟨3640131,3917509⟩,
  ⟨3640087,3917469⟩,
  ⟨3640043,3917429⟩,
  ⟨3639999,3917389⟩,
  ⟨3639955,3917349⟩,
  ⟨3639911,3917309⟩,
  ⟨3639867,3917269⟩,
  ⟨3639823,3917229⟩,
  ⟨3639779,3917189⟩,
  ⟨3639735,3917149⟩,
  ⟨3639691,3917109⟩,
  ⟨3639647,3917069⟩,
  ⟨3639604,3917030⟩,
  ⟨3639560,3916990⟩,
  ⟨3639516,3916950⟩,
  ⟨3639472,3916910⟩,
  ⟨3639428,3916870⟩,
  ⟨3639384,3916830⟩,
  ⟨3639340,3916790⟩,
  ⟨3639296,3916750⟩
]

theorem screenA537900Block12064_12096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12064 screenA537900Boundary12096 screenA537900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12064 screenA537900Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12096_12128 : List CellEndpoint := [
  ⟨3639253,3916710⟩,
  ⟨3639209,3916671⟩,
  ⟨3639165,3916631⟩,
  ⟨3639121,3916591⟩,
  ⟨3639077,3916551⟩,
  ⟨3639033,3916511⟩,
  ⟨3638989,3916471⟩,
  ⟨3638946,3916431⟩,
  ⟨3638902,3916392⟩,
  ⟨3638858,3916352⟩,
  ⟨3638814,3916312⟩,
  ⟨3638770,3916272⟩,
  ⟨3638726,3916232⟩,
  ⟨3638682,3916192⟩,
  ⟨3638639,3916152⟩,
  ⟨3638595,3916113⟩,
  ⟨3638551,3916073⟩,
  ⟨3638507,3916033⟩,
  ⟨3638463,3915993⟩,
  ⟨3638420,3915953⟩,
  ⟨3638376,3915913⟩,
  ⟨3638332,3915874⟩,
  ⟨3638288,3915834⟩,
  ⟨3638244,3915794⟩,
  ⟨3638200,3915754⟩,
  ⟨3638157,3915714⟩,
  ⟨3638113,3915675⟩,
  ⟨3638069,3915635⟩,
  ⟨3638025,3915595⟩,
  ⟨3637981,3915555⟩,
  ⟨3637938,3915515⟩,
  ⟨3637894,3915476⟩
]

theorem screenA537900Block12096_12128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12096 screenA537900Boundary12128 screenA537900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12096 screenA537900Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12128_12160 : List CellEndpoint := [
  ⟨3637850,3915436⟩,
  ⟨3637806,3915396⟩,
  ⟨3637763,3915356⟩,
  ⟨3637719,3915317⟩,
  ⟨3637675,3915277⟩,
  ⟨3637631,3915237⟩,
  ⟨3637588,3915197⟩,
  ⟨3637544,3915157⟩,
  ⟨3637500,3915118⟩,
  ⟨3637456,3915078⟩,
  ⟨3637413,3915038⟩,
  ⟨3637369,3914998⟩,
  ⟨3637325,3914959⟩,
  ⟨3637281,3914919⟩,
  ⟨3637238,3914879⟩,
  ⟨3637194,3914839⟩,
  ⟨3637150,3914800⟩,
  ⟨3637106,3914760⟩,
  ⟨3637063,3914720⟩,
  ⟨3637019,3914681⟩,
  ⟨3636975,3914641⟩,
  ⟨3636931,3914601⟩,
  ⟨3636888,3914561⟩,
  ⟨3636844,3914522⟩,
  ⟨3636800,3914482⟩,
  ⟨3636757,3914442⟩,
  ⟨3636713,3914402⟩,
  ⟨3636669,3914363⟩,
  ⟨3636625,3914323⟩,
  ⟨3636582,3914283⟩,
  ⟨3636538,3914244⟩,
  ⟨3636494,3914204⟩
]

theorem screenA537900Block12128_12160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12128 screenA537900Boundary12160 screenA537900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12128 screenA537900Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12160_12192 : List CellEndpoint := [
  ⟨3636451,3914164⟩,
  ⟨3636407,3914125⟩,
  ⟨3636363,3914085⟩,
  ⟨3636320,3914045⟩,
  ⟨3636276,3914006⟩,
  ⟨3636232,3913966⟩,
  ⟨3636189,3913926⟩,
  ⟨3636145,3913887⟩,
  ⟨3636101,3913847⟩,
  ⟨3636058,3913807⟩,
  ⟨3636014,3913768⟩,
  ⟨3635970,3913728⟩,
  ⟨3635927,3913688⟩,
  ⟨3635883,3913649⟩,
  ⟨3635839,3913609⟩,
  ⟨3635796,3913569⟩,
  ⟨3635752,3913530⟩,
  ⟨3635708,3913490⟩,
  ⟨3635665,3913450⟩,
  ⟨3635621,3913411⟩,
  ⟨3635577,3913371⟩,
  ⟨3635534,3913331⟩,
  ⟨3635490,3913292⟩,
  ⟨3635447,3913252⟩,
  ⟨3635403,3913213⟩,
  ⟨3635359,3913173⟩,
  ⟨3635316,3913133⟩,
  ⟨3635272,3913094⟩,
  ⟨3635229,3913054⟩,
  ⟨3635185,3913014⟩,
  ⟨3635141,3912975⟩,
  ⟨3635098,3912935⟩
]

theorem screenA537900Block12160_12192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12160 screenA537900Boundary12192 screenA537900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12160 screenA537900Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12192_12224 : List CellEndpoint := [
  ⟨3635054,3912896⟩,
  ⟨3635011,3912856⟩,
  ⟨3634967,3912816⟩,
  ⟨3634923,3912777⟩,
  ⟨3634880,3912737⟩,
  ⟨3634836,3912698⟩,
  ⟨3634793,3912658⟩,
  ⟨3634749,3912619⟩,
  ⟨3634705,3912579⟩,
  ⟨3634662,3912539⟩,
  ⟨3634618,3912500⟩,
  ⟨3634575,3912460⟩,
  ⟨3634531,3912421⟩,
  ⟨3634488,3912381⟩,
  ⟨3634444,3912342⟩,
  ⟨3634400,3912302⟩,
  ⟨3634357,3912262⟩,
  ⟨3634313,3912223⟩,
  ⟨3634270,3912183⟩,
  ⟨3634226,3912144⟩,
  ⟨3634183,3912104⟩,
  ⟨3634139,3912065⟩,
  ⟨3634096,3912025⟩,
  ⟨3634052,3911986⟩,
  ⟨3634009,3911946⟩,
  ⟨3633965,3911907⟩,
  ⟨3633921,3911867⟩,
  ⟨3633878,3911828⟩,
  ⟨3633834,3911788⟩,
  ⟨3633791,3911748⟩,
  ⟨3633747,3911709⟩,
  ⟨3633704,3911669⟩
]

theorem screenA537900Block12192_12224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12192 screenA537900Boundary12224 screenA537900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12192 screenA537900Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12224_12256 : List CellEndpoint := [
  ⟨3633660,3911630⟩,
  ⟨3633617,3911590⟩,
  ⟨3633573,3911551⟩,
  ⟨3633530,3911511⟩,
  ⟨3633486,3911472⟩,
  ⟨3633443,3911432⟩,
  ⟨3633399,3911393⟩,
  ⟨3633356,3911353⟩,
  ⟨3633312,3911314⟩,
  ⟨3633269,3911275⟩,
  ⟨3633226,3911235⟩,
  ⟨3633182,3911196⟩,
  ⟨3633139,3911156⟩,
  ⟨3633095,3911117⟩,
  ⟨3633052,3911077⟩,
  ⟨3633008,3911038⟩,
  ⟨3632965,3910998⟩,
  ⟨3632921,3910959⟩,
  ⟨3632878,3910919⟩,
  ⟨3632834,3910880⟩,
  ⟨3632791,3910840⟩,
  ⟨3632747,3910801⟩,
  ⟨3632704,3910762⟩,
  ⟨3632661,3910722⟩,
  ⟨3632617,3910683⟩,
  ⟨3632574,3910643⟩,
  ⟨3632530,3910604⟩,
  ⟨3632487,3910564⟩,
  ⟨3632443,3910525⟩,
  ⟨3632400,3910485⟩,
  ⟨3632357,3910446⟩,
  ⟨3632313,3910407⟩
]

theorem screenA537900Block12224_12256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12224 screenA537900Boundary12256 screenA537900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12224 screenA537900Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12256_12288 : List CellEndpoint := [
  ⟨3632270,3910367⟩,
  ⟨3632226,3910328⟩,
  ⟨3632183,3910288⟩,
  ⟨3632140,3910249⟩,
  ⟨3632096,3910210⟩,
  ⟨3632053,3910170⟩,
  ⟨3632009,3910131⟩,
  ⟨3631966,3910091⟩,
  ⟨3631923,3910052⟩,
  ⟨3631879,3910013⟩,
  ⟨3631836,3909973⟩,
  ⟨3631792,3909934⟩,
  ⟨3631749,3909894⟩,
  ⟨3631706,3909855⟩,
  ⟨3631662,3909816⟩,
  ⟨3631619,3909776⟩,
  ⟨3631575,3909737⟩,
  ⟨3631532,3909698⟩,
  ⟨3631489,3909658⟩,
  ⟨3631445,3909619⟩,
  ⟨3631402,3909580⟩,
  ⟨3631359,3909540⟩,
  ⟨3631315,3909501⟩,
  ⟨3631272,3909461⟩,
  ⟨3631229,3909422⟩,
  ⟨3631185,3909383⟩,
  ⟨3631142,3909343⟩,
  ⟨3631099,3909304⟩,
  ⟨3631055,3909265⟩,
  ⟨3631012,3909225⟩,
  ⟨3630968,3909186⟩,
  ⟨3630925,3909147⟩
]

theorem screenA537900Block12256_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12256 screenA537900Boundary12288 screenA537900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12256 screenA537900Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows11776_11840 : List CellEndpoint := screenA537900Rows11776_11808++screenA537900Rows11808_11840
theorem screenA537900Block11776_11840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11776 screenA537900Boundary11840 screenA537900Rows11776_11840 :=
  screenA537900Block11776_11808.append screenA537900Block11808_11840

def screenA537900Rows11840_11904 : List CellEndpoint := screenA537900Rows11840_11872++screenA537900Rows11872_11904
theorem screenA537900Block11840_11904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11840 screenA537900Boundary11904 screenA537900Rows11840_11904 :=
  screenA537900Block11840_11872.append screenA537900Block11872_11904

def screenA537900Rows11776_11904 : List CellEndpoint := screenA537900Rows11776_11840++screenA537900Rows11840_11904
theorem screenA537900Block11776_11904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11776 screenA537900Boundary11904 screenA537900Rows11776_11904 :=
  screenA537900Block11776_11840.append screenA537900Block11840_11904

def screenA537900Rows11904_11968 : List CellEndpoint := screenA537900Rows11904_11936++screenA537900Rows11936_11968
theorem screenA537900Block11904_11968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11904 screenA537900Boundary11968 screenA537900Rows11904_11968 :=
  screenA537900Block11904_11936.append screenA537900Block11936_11968

def screenA537900Rows11968_12032 : List CellEndpoint := screenA537900Rows11968_12000++screenA537900Rows12000_12032
theorem screenA537900Block11968_12032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11968 screenA537900Boundary12032 screenA537900Rows11968_12032 :=
  screenA537900Block11968_12000.append screenA537900Block12000_12032

def screenA537900Rows11904_12032 : List CellEndpoint := screenA537900Rows11904_11968++screenA537900Rows11968_12032
theorem screenA537900Block11904_12032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11904 screenA537900Boundary12032 screenA537900Rows11904_12032 :=
  screenA537900Block11904_11968.append screenA537900Block11968_12032

def screenA537900Rows11776_12032 : List CellEndpoint := screenA537900Rows11776_11904++screenA537900Rows11904_12032
theorem screenA537900Block11776_12032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11776 screenA537900Boundary12032 screenA537900Rows11776_12032 :=
  screenA537900Block11776_11904.append screenA537900Block11904_12032

def screenA537900Rows12032_12096 : List CellEndpoint := screenA537900Rows12032_12064++screenA537900Rows12064_12096
theorem screenA537900Block12032_12096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12032 screenA537900Boundary12096 screenA537900Rows12032_12096 :=
  screenA537900Block12032_12064.append screenA537900Block12064_12096

def screenA537900Rows12096_12160 : List CellEndpoint := screenA537900Rows12096_12128++screenA537900Rows12128_12160
theorem screenA537900Block12096_12160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12096 screenA537900Boundary12160 screenA537900Rows12096_12160 :=
  screenA537900Block12096_12128.append screenA537900Block12128_12160

def screenA537900Rows12032_12160 : List CellEndpoint := screenA537900Rows12032_12096++screenA537900Rows12096_12160
theorem screenA537900Block12032_12160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12032 screenA537900Boundary12160 screenA537900Rows12032_12160 :=
  screenA537900Block12032_12096.append screenA537900Block12096_12160

def screenA537900Rows12160_12224 : List CellEndpoint := screenA537900Rows12160_12192++screenA537900Rows12192_12224
theorem screenA537900Block12160_12224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12160 screenA537900Boundary12224 screenA537900Rows12160_12224 :=
  screenA537900Block12160_12192.append screenA537900Block12192_12224

def screenA537900Rows12224_12288 : List CellEndpoint := screenA537900Rows12224_12256++screenA537900Rows12256_12288
theorem screenA537900Block12224_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12224 screenA537900Boundary12288 screenA537900Rows12224_12288 :=
  screenA537900Block12224_12256.append screenA537900Block12256_12288

def screenA537900Rows12160_12288 : List CellEndpoint := screenA537900Rows12160_12224++screenA537900Rows12224_12288
theorem screenA537900Block12160_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12160 screenA537900Boundary12288 screenA537900Rows12160_12288 :=
  screenA537900Block12160_12224.append screenA537900Block12224_12288

def screenA537900Rows12032_12288 : List CellEndpoint := screenA537900Rows12032_12160++screenA537900Rows12160_12288
theorem screenA537900Block12032_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12032 screenA537900Boundary12288 screenA537900Rows12032_12288 :=
  screenA537900Block12032_12160.append screenA537900Block12160_12288

def screenA537900Rows11776_12288 : List CellEndpoint := screenA537900Rows11776_12032++screenA537900Rows12032_12288
theorem screenA537900Block11776_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11776 screenA537900Boundary12288 screenA537900Rows11776_12288 :=
  screenA537900Block11776_12032.append screenA537900Block12032_12288

end V8.RealModel.ScreenGrid
