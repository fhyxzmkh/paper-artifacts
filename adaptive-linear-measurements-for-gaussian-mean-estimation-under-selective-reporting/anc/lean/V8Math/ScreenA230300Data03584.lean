import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows03584_03616 : List CellEndpoint := [
  ⟨4018884,4270766⟩,
  ⟨4018752,4270642⟩,
  ⟨4018621,4270518⟩,
  ⟨4018489,4270393⟩,
  ⟨4018358,4270269⟩,
  ⟨4018227,4270145⟩,
  ⟨4018096,4270020⟩,
  ⟨4017964,4269896⟩,
  ⟨4017833,4269772⟩,
  ⟨4017702,4269648⟩,
  ⟨4017571,4269524⟩,
  ⟨4017440,4269400⟩,
  ⟨4017308,4269275⟩,
  ⟨4017177,4269151⟩,
  ⟨4017046,4269027⟩,
  ⟨4016915,4268903⟩,
  ⟨4016784,4268779⟩,
  ⟨4016654,4268656⟩,
  ⟨4016523,4268532⟩,
  ⟨4016392,4268408⟩,
  ⟨4016261,4268284⟩,
  ⟨4016130,4268160⟩,
  ⟨4015999,4268036⟩,
  ⟨4015869,4267913⟩,
  ⟨4015738,4267789⟩,
  ⟨4015607,4267665⟩,
  ⟨4015477,4267542⟩,
  ⟨4015346,4267418⟩,
  ⟨4015215,4267294⟩,
  ⟨4015085,4267171⟩,
  ⟨4014954,4267047⟩,
  ⟨4014824,4266924⟩
]

theorem screenA230300Block03584_03616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03584 screenA230300Boundary03616 screenA230300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3584 screenA230300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03616_03648 : List CellEndpoint := [
  ⟨4014694,4266800⟩,
  ⟨4014563,4266677⟩,
  ⟨4014433,4266554⟩,
  ⟨4014302,4266430⟩,
  ⟨4014172,4266307⟩,
  ⟨4014042,4266184⟩,
  ⟨4013912,4266060⟩,
  ⟨4013781,4265937⟩,
  ⟨4013651,4265814⟩,
  ⟨4013521,4265691⟩,
  ⟨4013391,4265567⟩,
  ⟨4013261,4265444⟩,
  ⟨4013131,4265321⟩,
  ⟨4013001,4265198⟩,
  ⟨4012871,4265075⟩,
  ⟨4012741,4264952⟩,
  ⟨4012611,4264829⟩,
  ⟨4012481,4264706⟩,
  ⟨4012351,4264583⟩,
  ⟨4012221,4264460⟩,
  ⟨4012091,4264338⟩,
  ⟨4011962,4264215⟩,
  ⟨4011832,4264092⟩,
  ⟨4011702,4263969⟩,
  ⟨4011573,4263847⟩,
  ⟨4011443,4263724⟩,
  ⟨4011313,4263601⟩,
  ⟨4011184,4263479⟩,
  ⟨4011054,4263356⟩,
  ⟨4010925,4263233⟩,
  ⟨4010795,4263111⟩,
  ⟨4010666,4262988⟩
]

theorem screenA230300Block03616_03648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03616 screenA230300Boundary03648 screenA230300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3616 screenA230300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03648_03680 : List CellEndpoint := [
  ⟨4010536,4262866⟩,
  ⟨4010407,4262743⟩,
  ⟨4010278,4262621⟩,
  ⟨4010148,4262499⟩,
  ⟨4010019,4262376⟩,
  ⟨4009890,4262254⟩,
  ⟨4009760,4262132⟩,
  ⟨4009631,4262009⟩,
  ⟨4009502,4261887⟩,
  ⟨4009373,4261765⟩,
  ⟨4009244,4261643⟩,
  ⟨4009115,4261521⟩,
  ⟨4008986,4261398⟩,
  ⟨4008857,4261276⟩,
  ⟨4008728,4261154⟩,
  ⟨4008599,4261032⟩,
  ⟨4008470,4260910⟩,
  ⟨4008341,4260788⟩,
  ⟨4008212,4260666⟩,
  ⟨4008083,4260545⟩,
  ⟨4007955,4260423⟩,
  ⟨4007826,4260301⟩,
  ⟨4007697,4260179⟩,
  ⟨4007568,4260057⟩,
  ⟨4007440,4259935⟩,
  ⟨4007311,4259814⟩,
  ⟨4007182,4259692⟩,
  ⟨4007054,4259570⟩,
  ⟨4006925,4259449⟩,
  ⟨4006797,4259327⟩,
  ⟨4006668,4259206⟩,
  ⟨4006540,4259084⟩
]

theorem screenA230300Block03648_03680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03648 screenA230300Boundary03680 screenA230300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3648 screenA230300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03680_03712 : List CellEndpoint := [
  ⟨4006412,4258962⟩,
  ⟨4006283,4258841⟩,
  ⟨4006155,4258720⟩,
  ⟨4006027,4258598⟩,
  ⟨4005898,4258477⟩,
  ⟨4005770,4258355⟩,
  ⟨4005642,4258234⟩,
  ⟨4005514,4258113⟩,
  ⟨4005385,4257991⟩,
  ⟨4005257,4257870⟩,
  ⟨4005129,4257749⟩,
  ⟨4005001,4257628⟩,
  ⟨4004873,4257507⟩,
  ⟨4004745,4257386⟩,
  ⟨4004617,4257264⟩,
  ⟨4004489,4257143⟩,
  ⟨4004361,4257022⟩,
  ⟨4004233,4256901⟩,
  ⟨4004105,4256780⟩,
  ⟨4003978,4256659⟩,
  ⟨4003850,4256538⟩,
  ⟨4003722,4256418⟩,
  ⟨4003594,4256297⟩,
  ⟨4003467,4256176⟩,
  ⟨4003339,4256055⟩,
  ⟨4003211,4255934⟩,
  ⟨4003084,4255814⟩,
  ⟨4002956,4255693⟩,
  ⟨4002829,4255572⟩,
  ⟨4002701,4255451⟩,
  ⟨4002574,4255331⟩,
  ⟨4002446,4255210⟩
]

theorem screenA230300Block03680_03712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03680 screenA230300Boundary03712 screenA230300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3680 screenA230300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03712_03744 : List CellEndpoint := [
  ⟨4002319,4255090⟩,
  ⟨4002191,4254969⟩,
  ⟨4002064,4254849⟩,
  ⟨4001937,4254728⟩,
  ⟨4001809,4254608⟩,
  ⟨4001682,4254487⟩,
  ⟨4001555,4254367⟩,
  ⟨4001428,4254247⟩,
  ⟨4001300,4254126⟩,
  ⟨4001173,4254006⟩,
  ⟨4001046,4253886⟩,
  ⟨4000919,4253765⟩,
  ⟨4000792,4253645⟩,
  ⟨4000665,4253525⟩,
  ⟨4000538,4253405⟩,
  ⟨4000411,4253285⟩,
  ⟨4000284,4253165⟩,
  ⟨4000157,4253045⟩,
  ⟨4000030,4252924⟩,
  ⟨3999903,4252804⟩,
  ⟨3999777,4252684⟩,
  ⟨3999650,4252565⟩,
  ⟨3999523,4252445⟩,
  ⟨3999396,4252325⟩,
  ⟨3999270,4252205⟩,
  ⟨3999143,4252085⟩,
  ⟨3999016,4251965⟩,
  ⟨3998890,4251845⟩,
  ⟨3998763,4251726⟩,
  ⟨3998637,4251606⟩,
  ⟨3998510,4251486⟩,
  ⟨3998384,4251367⟩
]

theorem screenA230300Block03712_03744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03712 screenA230300Boundary03744 screenA230300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3712 screenA230300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03744_03776 : List CellEndpoint := [
  ⟨3998257,4251247⟩,
  ⟨3998131,4251127⟩,
  ⟨3998004,4251008⟩,
  ⟨3997878,4250888⟩,
  ⟨3997752,4250769⟩,
  ⟨3997625,4250649⟩,
  ⟨3997499,4250530⟩,
  ⟨3997373,4250410⟩,
  ⟨3997247,4250291⟩,
  ⟨3997121,4250172⟩,
  ⟨3996994,4250052⟩,
  ⟨3996868,4249933⟩,
  ⟨3996742,4249814⟩,
  ⟨3996616,4249694⟩,
  ⟨3996490,4249575⟩,
  ⟨3996364,4249456⟩,
  ⟨3996238,4249337⟩,
  ⟨3996112,4249218⟩,
  ⟨3995986,4249098⟩,
  ⟨3995860,4248979⟩,
  ⟨3995735,4248860⟩,
  ⟨3995609,4248741⟩,
  ⟨3995483,4248622⟩,
  ⟨3995357,4248503⟩,
  ⟨3995231,4248384⟩,
  ⟨3995106,4248265⟩,
  ⟨3994980,4248147⟩,
  ⟨3994854,4248028⟩,
  ⟨3994729,4247909⟩,
  ⟨3994603,4247790⟩,
  ⟨3994478,4247671⟩,
  ⟨3994352,4247552⟩
]

theorem screenA230300Block03744_03776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03744 screenA230300Boundary03776 screenA230300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3744 screenA230300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03776_03808 : List CellEndpoint := [
  ⟨3994227,4247434⟩,
  ⟨3994101,4247315⟩,
  ⟨3993976,4247196⟩,
  ⟨3993850,4247078⟩,
  ⟨3993725,4246959⟩,
  ⟨3993600,4246841⟩,
  ⟨3993474,4246722⟩,
  ⟨3993349,4246604⟩,
  ⟨3993224,4246485⟩,
  ⟨3993099,4246367⟩,
  ⟨3992973,4246248⟩,
  ⟨3992848,4246130⟩,
  ⟨3992723,4246011⟩,
  ⟨3992598,4245893⟩,
  ⟨3992473,4245775⟩,
  ⟨3992348,4245656⟩,
  ⟨3992223,4245538⟩,
  ⟨3992098,4245420⟩,
  ⟨3991973,4245302⟩,
  ⟨3991848,4245183⟩,
  ⟨3991723,4245065⟩,
  ⟨3991598,4244947⟩,
  ⟨3991473,4244829⟩,
  ⟨3991348,4244711⟩,
  ⟨3991224,4244593⟩,
  ⟨3991099,4244475⟩,
  ⟨3990974,4244357⟩,
  ⟨3990849,4244239⟩,
  ⟨3990725,4244121⟩,
  ⟨3990600,4244003⟩,
  ⟨3990476,4243885⟩,
  ⟨3990351,4243768⟩
]

theorem screenA230300Block03776_03808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03776 screenA230300Boundary03808 screenA230300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3776 screenA230300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03808_03840 : List CellEndpoint := [
  ⟨3990226,4243650⟩,
  ⟨3990102,4243532⟩,
  ⟨3989977,4243414⟩,
  ⟨3989853,4243296⟩,
  ⟨3989729,4243179⟩,
  ⟨3989604,4243061⟩,
  ⟨3989480,4242943⟩,
  ⟨3989355,4242826⟩,
  ⟨3989231,4242708⟩,
  ⟨3989107,4242591⟩,
  ⟨3988983,4242473⟩,
  ⟨3988858,4242356⟩,
  ⟨3988734,4242238⟩,
  ⟨3988610,4242121⟩,
  ⟨3988486,4242003⟩,
  ⟨3988362,4241886⟩,
  ⟨3988238,4241768⟩,
  ⟨3988113,4241651⟩,
  ⟨3987989,4241534⟩,
  ⟨3987865,4241416⟩,
  ⟨3987741,4241299⟩,
  ⟨3987618,4241182⟩,
  ⟨3987494,4241065⟩,
  ⟨3987370,4240948⟩,
  ⟨3987246,4240830⟩,
  ⟨3987122,4240713⟩,
  ⟨3986998,4240596⟩,
  ⟨3986874,4240479⟩,
  ⟨3986751,4240362⟩,
  ⟨3986627,4240245⟩,
  ⟨3986503,4240128⟩,
  ⟨3986380,4240011⟩
]

theorem screenA230300Block03808_03840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03808 screenA230300Boundary03840 screenA230300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3808 screenA230300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03840_03872 : List CellEndpoint := [
  ⟨3986256,4239894⟩,
  ⟨3986132,4239777⟩,
  ⟨3986009,4239660⟩,
  ⟨3985885,4239544⟩,
  ⟨3985762,4239427⟩,
  ⟨3985638,4239310⟩,
  ⟨3985515,4239193⟩,
  ⟨3985391,4239077⟩,
  ⟨3985268,4238960⟩,
  ⟨3985145,4238843⟩,
  ⟨3985021,4238726⟩,
  ⟨3984898,4238610⟩,
  ⟨3984775,4238493⟩,
  ⟨3984652,4238377⟩,
  ⟨3984528,4238260⟩,
  ⟨3984405,4238144⟩,
  ⟨3984282,4238027⟩,
  ⟨3984159,4237911⟩,
  ⟨3984036,4237794⟩,
  ⟨3983913,4237678⟩,
  ⟨3983790,4237561⟩,
  ⟨3983667,4237445⟩,
  ⟨3983544,4237329⟩,
  ⟨3983421,4237212⟩,
  ⟨3983298,4237096⟩,
  ⟨3983175,4236980⟩,
  ⟨3983052,4236864⟩,
  ⟨3982929,4236748⟩,
  ⟨3982806,4236631⟩,
  ⟨3982683,4236515⟩,
  ⟨3982561,4236399⟩,
  ⟨3982438,4236283⟩
]

theorem screenA230300Block03840_03872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03840 screenA230300Boundary03872 screenA230300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3840 screenA230300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03872_03904 : List CellEndpoint := [
  ⟨3982315,4236167⟩,
  ⟨3982192,4236051⟩,
  ⟨3982070,4235935⟩,
  ⟨3981947,4235819⟩,
  ⟨3981825,4235703⟩,
  ⟨3981702,4235587⟩,
  ⟨3981579,4235471⟩,
  ⟨3981457,4235355⟩,
  ⟨3981334,4235239⟩,
  ⟨3981212,4235124⟩,
  ⟨3981090,4235008⟩,
  ⟨3980967,4234892⟩,
  ⟨3980845,4234776⟩,
  ⟨3980722,4234661⟩,
  ⟨3980600,4234545⟩,
  ⟨3980478,4234429⟩,
  ⟨3980356,4234314⟩,
  ⟨3980233,4234198⟩,
  ⟨3980111,4234083⟩,
  ⟨3979989,4233967⟩,
  ⟨3979867,4233852⟩,
  ⟨3979745,4233736⟩,
  ⟨3979623,4233621⟩,
  ⟨3979500,4233505⟩,
  ⟨3979378,4233390⟩,
  ⟨3979256,4233274⟩,
  ⟨3979134,4233159⟩,
  ⟨3979013,4233044⟩,
  ⟨3978891,4232928⟩,
  ⟨3978769,4232813⟩,
  ⟨3978647,4232698⟩,
  ⟨3978525,4232583⟩
]

theorem screenA230300Block03872_03904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03872 screenA230300Boundary03904 screenA230300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3872 screenA230300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03904_03936 : List CellEndpoint := [
  ⟨3978403,4232467⟩,
  ⟨3978281,4232352⟩,
  ⟨3978160,4232237⟩,
  ⟨3978038,4232122⟩,
  ⟨3977916,4232007⟩,
  ⟨3977794,4231892⟩,
  ⟨3977673,4231777⟩,
  ⟨3977551,4231662⟩,
  ⟨3977430,4231547⟩,
  ⟨3977308,4231432⟩,
  ⟨3977187,4231317⟩,
  ⟨3977065,4231202⟩,
  ⟨3976944,4231087⟩,
  ⟨3976822,4230972⟩,
  ⟨3976701,4230857⟩,
  ⟨3976579,4230743⟩,
  ⟨3976458,4230628⟩,
  ⟨3976337,4230513⟩,
  ⟨3976215,4230398⟩,
  ⟨3976094,4230284⟩,
  ⟨3975973,4230169⟩,
  ⟨3975851,4230054⟩,
  ⟨3975730,4229940⟩,
  ⟨3975609,4229825⟩,
  ⟨3975488,4229711⟩,
  ⟨3975367,4229596⟩,
  ⟨3975246,4229482⟩,
  ⟨3975125,4229367⟩,
  ⟨3975004,4229253⟩,
  ⟨3974883,4229138⟩,
  ⟨3974762,4229024⟩,
  ⟨3974641,4228910⟩
]

theorem screenA230300Block03904_03936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03904 screenA230300Boundary03936 screenA230300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3904 screenA230300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03936_03968 : List CellEndpoint := [
  ⟨3974520,4228795⟩,
  ⟨3974399,4228681⟩,
  ⟨3974278,4228567⟩,
  ⟨3974157,4228452⟩,
  ⟨3974036,4228338⟩,
  ⟨3973915,4228224⟩,
  ⟨3973795,4228110⟩,
  ⟨3973674,4227995⟩,
  ⟨3973553,4227881⟩,
  ⟨3973432,4227767⟩,
  ⟨3973312,4227653⟩,
  ⟨3973191,4227539⟩,
  ⟨3973071,4227425⟩,
  ⟨3972950,4227311⟩,
  ⟨3972829,4227197⟩,
  ⟨3972709,4227083⟩,
  ⟨3972588,4226969⟩,
  ⟨3972468,4226855⟩,
  ⟨3972348,4226741⟩,
  ⟨3972227,4226627⟩,
  ⟨3972107,4226514⟩,
  ⟨3971986,4226400⟩,
  ⟨3971866,4226286⟩,
  ⟨3971746,4226172⟩,
  ⟨3971625,4226059⟩,
  ⟨3971505,4225945⟩,
  ⟨3971385,4225831⟩,
  ⟨3971265,4225718⟩,
  ⟨3971145,4225604⟩,
  ⟨3971024,4225490⟩,
  ⟨3970904,4225377⟩,
  ⟨3970784,4225263⟩
]

theorem screenA230300Block03936_03968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03936 screenA230300Boundary03968 screenA230300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3936 screenA230300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03968_04000 : List CellEndpoint := [
  ⟨3970664,4225150⟩,
  ⟨3970544,4225036⟩,
  ⟨3970424,4224923⟩,
  ⟨3970304,4224809⟩,
  ⟨3970184,4224696⟩,
  ⟨3970064,4224583⟩,
  ⟨3969944,4224469⟩,
  ⟨3969824,4224356⟩,
  ⟨3969705,4224243⟩,
  ⟨3969585,4224129⟩,
  ⟨3969465,4224016⟩,
  ⟨3969345,4223903⟩,
  ⟨3969226,4223790⟩,
  ⟨3969106,4223676⟩,
  ⟨3968986,4223563⟩,
  ⟨3968866,4223450⟩,
  ⟨3968747,4223337⟩,
  ⟨3968627,4223224⟩,
  ⟨3968508,4223111⟩,
  ⟨3968388,4222998⟩,
  ⟨3968269,4222885⟩,
  ⟨3968149,4222772⟩,
  ⟨3968030,4222659⟩,
  ⟨3967910,4222546⟩,
  ⟨3967791,4222433⟩,
  ⟨3967671,4222320⟩,
  ⟨3967552,4222207⟩,
  ⟨3967433,4222095⟩,
  ⟨3967313,4221982⟩,
  ⟨3967194,4221869⟩,
  ⟨3967075,4221756⟩,
  ⟨3966956,4221643⟩
]

theorem screenA230300Block03968_04000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03968 screenA230300Boundary04000 screenA230300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3968 screenA230300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04000_04032 : List CellEndpoint := [
  ⟨3966836,4221531⟩,
  ⟨3966717,4221418⟩,
  ⟨3966598,4221305⟩,
  ⟨3966479,4221193⟩,
  ⟨3966360,4221080⟩,
  ⟨3966241,4220968⟩,
  ⟨3966122,4220855⟩,
  ⟨3966003,4220743⟩,
  ⟨3965884,4220630⟩,
  ⟨3965765,4220518⟩,
  ⟨3965646,4220405⟩,
  ⟨3965527,4220293⟩,
  ⟨3965408,4220180⟩,
  ⟨3965289,4220068⟩,
  ⟨3965170,4219956⟩,
  ⟨3965051,4219843⟩,
  ⟨3964933,4219731⟩,
  ⟨3964814,4219619⟩,
  ⟨3964695,4219507⟩,
  ⟨3964576,4219394⟩,
  ⟨3964458,4219282⟩,
  ⟨3964339,4219170⟩,
  ⟨3964220,4219058⟩,
  ⟨3964102,4218946⟩,
  ⟨3963983,4218834⟩,
  ⟨3963865,4218722⟩,
  ⟨3963746,4218610⟩,
  ⟨3963628,4218498⟩,
  ⟨3963509,4218386⟩,
  ⟨3963391,4218274⟩,
  ⟨3963272,4218162⟩,
  ⟨3963154,4218050⟩
]

theorem screenA230300Block04000_04032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04000 screenA230300Boundary04032 screenA230300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4000 screenA230300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04032_04064 : List CellEndpoint := [
  ⟨3963036,4217938⟩,
  ⟨3962917,4217826⟩,
  ⟨3962799,4217714⟩,
  ⟨3962681,4217602⟩,
  ⟨3962562,4217491⟩,
  ⟨3962444,4217379⟩,
  ⟨3962326,4217267⟩,
  ⟨3962208,4217155⟩,
  ⟨3962090,4217044⟩,
  ⟨3961972,4216932⟩,
  ⟨3961853,4216820⟩,
  ⟨3961735,4216709⟩,
  ⟨3961617,4216597⟩,
  ⟨3961499,4216486⟩,
  ⟨3961381,4216374⟩,
  ⟨3961263,4216263⟩,
  ⟨3961145,4216151⟩,
  ⟨3961027,4216040⟩,
  ⟨3960910,4215928⟩,
  ⟨3960792,4215817⟩,
  ⟨3960674,4215705⟩,
  ⟨3960556,4215594⟩,
  ⟨3960438,4215483⟩,
  ⟨3960321,4215371⟩,
  ⟨3960203,4215260⟩,
  ⟨3960085,4215149⟩,
  ⟨3959967,4215038⟩,
  ⟨3959850,4214926⟩,
  ⟨3959732,4214815⟩,
  ⟨3959614,4214704⟩,
  ⟨3959497,4214593⟩,
  ⟨3959379,4214482⟩
]

theorem screenA230300Block04032_04064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04032 screenA230300Boundary04064 screenA230300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4032 screenA230300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04064_04096 : List CellEndpoint := [
  ⟨3959262,4214371⟩,
  ⟨3959144,4214260⟩,
  ⟨3959027,4214149⟩,
  ⟨3958909,4214038⟩,
  ⟨3958792,4213927⟩,
  ⟨3958675,4213816⟩,
  ⟨3958557,4213705⟩,
  ⟨3958440,4213594⟩,
  ⟨3958322,4213483⟩,
  ⟨3958205,4213372⟩,
  ⟨3958088,4213261⟩,
  ⟨3957971,4213150⟩,
  ⟨3957853,4213039⟩,
  ⟨3957736,4212929⟩,
  ⟨3957619,4212818⟩,
  ⟨3957502,4212707⟩,
  ⟨3957385,4212597⟩,
  ⟨3957268,4212486⟩,
  ⟨3957151,4212375⟩,
  ⟨3957034,4212265⟩,
  ⟨3956917,4212154⟩,
  ⟨3956800,4212043⟩,
  ⟨3956683,4211933⟩,
  ⟨3956566,4211822⟩,
  ⟨3956449,4211712⟩,
  ⟨3956332,4211601⟩,
  ⟨3956215,4211491⟩,
  ⟨3956098,4211380⟩,
  ⟨3955981,4211270⟩,
  ⟨3955865,4211160⟩,
  ⟨3955748,4211049⟩,
  ⟨3955631,4210939⟩
]

theorem screenA230300Block04064_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04064 screenA230300Boundary04096 screenA230300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4064 screenA230300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03584_03648 : List CellEndpoint := screenA230300Rows03584_03616++screenA230300Rows03616_03648
theorem screenA230300Block03584_03648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03584 screenA230300Boundary03648 screenA230300Rows03584_03648 :=
  screenA230300Block03584_03616.append screenA230300Block03616_03648

def screenA230300Rows03648_03712 : List CellEndpoint := screenA230300Rows03648_03680++screenA230300Rows03680_03712
theorem screenA230300Block03648_03712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03648 screenA230300Boundary03712 screenA230300Rows03648_03712 :=
  screenA230300Block03648_03680.append screenA230300Block03680_03712

def screenA230300Rows03584_03712 : List CellEndpoint := screenA230300Rows03584_03648++screenA230300Rows03648_03712
theorem screenA230300Block03584_03712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03584 screenA230300Boundary03712 screenA230300Rows03584_03712 :=
  screenA230300Block03584_03648.append screenA230300Block03648_03712

def screenA230300Rows03712_03776 : List CellEndpoint := screenA230300Rows03712_03744++screenA230300Rows03744_03776
theorem screenA230300Block03712_03776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03712 screenA230300Boundary03776 screenA230300Rows03712_03776 :=
  screenA230300Block03712_03744.append screenA230300Block03744_03776

def screenA230300Rows03776_03840 : List CellEndpoint := screenA230300Rows03776_03808++screenA230300Rows03808_03840
theorem screenA230300Block03776_03840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03776 screenA230300Boundary03840 screenA230300Rows03776_03840 :=
  screenA230300Block03776_03808.append screenA230300Block03808_03840

def screenA230300Rows03712_03840 : List CellEndpoint := screenA230300Rows03712_03776++screenA230300Rows03776_03840
theorem screenA230300Block03712_03840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03712 screenA230300Boundary03840 screenA230300Rows03712_03840 :=
  screenA230300Block03712_03776.append screenA230300Block03776_03840

def screenA230300Rows03584_03840 : List CellEndpoint := screenA230300Rows03584_03712++screenA230300Rows03712_03840
theorem screenA230300Block03584_03840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03584 screenA230300Boundary03840 screenA230300Rows03584_03840 :=
  screenA230300Block03584_03712.append screenA230300Block03712_03840

def screenA230300Rows03840_03904 : List CellEndpoint := screenA230300Rows03840_03872++screenA230300Rows03872_03904
theorem screenA230300Block03840_03904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03840 screenA230300Boundary03904 screenA230300Rows03840_03904 :=
  screenA230300Block03840_03872.append screenA230300Block03872_03904

def screenA230300Rows03904_03968 : List CellEndpoint := screenA230300Rows03904_03936++screenA230300Rows03936_03968
theorem screenA230300Block03904_03968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03904 screenA230300Boundary03968 screenA230300Rows03904_03968 :=
  screenA230300Block03904_03936.append screenA230300Block03936_03968

def screenA230300Rows03840_03968 : List CellEndpoint := screenA230300Rows03840_03904++screenA230300Rows03904_03968
theorem screenA230300Block03840_03968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03840 screenA230300Boundary03968 screenA230300Rows03840_03968 :=
  screenA230300Block03840_03904.append screenA230300Block03904_03968

def screenA230300Rows03968_04032 : List CellEndpoint := screenA230300Rows03968_04000++screenA230300Rows04000_04032
theorem screenA230300Block03968_04032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03968 screenA230300Boundary04032 screenA230300Rows03968_04032 :=
  screenA230300Block03968_04000.append screenA230300Block04000_04032

def screenA230300Rows04032_04096 : List CellEndpoint := screenA230300Rows04032_04064++screenA230300Rows04064_04096
theorem screenA230300Block04032_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04032 screenA230300Boundary04096 screenA230300Rows04032_04096 :=
  screenA230300Block04032_04064.append screenA230300Block04064_04096

def screenA230300Rows03968_04096 : List CellEndpoint := screenA230300Rows03968_04032++screenA230300Rows04032_04096
theorem screenA230300Block03968_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03968 screenA230300Boundary04096 screenA230300Rows03968_04096 :=
  screenA230300Block03968_04032.append screenA230300Block04032_04096

def screenA230300Rows03840_04096 : List CellEndpoint := screenA230300Rows03840_03968++screenA230300Rows03968_04096
theorem screenA230300Block03840_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03840 screenA230300Boundary04096 screenA230300Rows03840_04096 :=
  screenA230300Block03840_03968.append screenA230300Block03968_04096

def screenA230300Rows03584_04096 : List CellEndpoint := screenA230300Rows03584_03840++screenA230300Rows03840_04096
theorem screenA230300Block03584_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03584 screenA230300Boundary04096 screenA230300Rows03584_04096 :=
  screenA230300Block03584_03840.append screenA230300Block03840_04096

end V8.RealModel.ScreenGrid
