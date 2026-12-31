import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows03584_03616 : List CellEndpoint := [
  ⟨3885677,4144909⟩,
  ⟨3885541,4144781⟩,
  ⟨3885406,4144653⟩,
  ⟨3885270,4144525⟩,
  ⟨3885135,4144397⟩,
  ⟨3884999,4144270⟩,
  ⟨3884864,4144142⟩,
  ⟨3884729,4144014⟩,
  ⟨3884594,4143887⟩,
  ⟨3884458,4143759⟩,
  ⟨3884323,4143632⟩,
  ⟨3884188,4143504⟩,
  ⟨3884053,4143376⟩,
  ⟨3883918,4143249⟩,
  ⟨3883783,4143122⟩,
  ⟨3883648,4142994⟩,
  ⟨3883513,4142867⟩,
  ⟨3883378,4142739⟩,
  ⟨3883243,4142612⟩,
  ⟨3883108,4142485⟩,
  ⟨3882973,4142358⟩,
  ⟨3882838,4142230⟩,
  ⟨3882703,4142103⟩,
  ⟨3882568,4141976⟩,
  ⟨3882434,4141849⟩,
  ⟨3882299,4141722⟩,
  ⟨3882164,4141595⟩,
  ⟨3882030,4141468⟩,
  ⟨3881895,4141341⟩,
  ⟨3881760,4141214⟩,
  ⟨3881626,4141087⟩,
  ⟨3881491,4140960⟩
]

theorem screenA135500Block03584_03616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03584 screenA135500Boundary03616 screenA135500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3584 screenA135500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03616_03648 : List CellEndpoint := [
  ⟨3881357,4140833⟩,
  ⟨3881222,4140706⟩,
  ⟨3881088,4140579⟩,
  ⟨3880954,4140453⟩,
  ⟨3880819,4140326⟩,
  ⟨3880685,4140199⟩,
  ⟨3880551,4140072⟩,
  ⟨3880417,4139946⟩,
  ⟨3880282,4139819⟩,
  ⟨3880148,4139693⟩,
  ⟨3880014,4139566⟩,
  ⟨3879880,4139439⟩,
  ⟨3879746,4139313⟩,
  ⟨3879612,4139187⟩,
  ⟨3879478,4139060⟩,
  ⟨3879344,4138934⟩,
  ⟨3879210,4138807⟩,
  ⟨3879076,4138681⟩,
  ⟨3878942,4138555⟩,
  ⟨3878808,4138428⟩,
  ⟨3878674,4138302⟩,
  ⟨3878540,4138176⟩,
  ⟨3878407,4138050⟩,
  ⟨3878273,4137924⟩,
  ⟨3878139,4137798⟩,
  ⟨3878006,4137671⟩,
  ⟨3877872,4137545⟩,
  ⟨3877738,4137419⟩,
  ⟨3877605,4137293⟩,
  ⟨3877471,4137167⟩,
  ⟨3877338,4137041⟩,
  ⟨3877204,4136916⟩
]

theorem screenA135500Block03616_03648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03616 screenA135500Boundary03648 screenA135500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3616 screenA135500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03648_03680 : List CellEndpoint := [
  ⟨3877071,4136790⟩,
  ⟨3876938,4136664⟩,
  ⟨3876804,4136538⟩,
  ⟨3876671,4136412⟩,
  ⟨3876538,4136287⟩,
  ⟨3876404,4136161⟩,
  ⟨3876271,4136035⟩,
  ⟨3876138,4135909⟩,
  ⟨3876005,4135784⟩,
  ⟨3875872,4135658⟩,
  ⟨3875738,4135533⟩,
  ⟨3875605,4135407⟩,
  ⟨3875472,4135282⟩,
  ⟨3875339,4135156⟩,
  ⟨3875206,4135031⟩,
  ⟨3875073,4134905⟩,
  ⟨3874940,4134780⟩,
  ⟨3874808,4134655⟩,
  ⟨3874675,4134529⟩,
  ⟨3874542,4134404⟩,
  ⟨3874409,4134279⟩,
  ⟨3874276,4134154⟩,
  ⟨3874144,4134028⟩,
  ⟨3874011,4133903⟩,
  ⟨3873878,4133778⟩,
  ⟨3873746,4133653⟩,
  ⟨3873613,4133528⟩,
  ⟨3873481,4133403⟩,
  ⟨3873348,4133278⟩,
  ⟨3873215,4133153⟩,
  ⟨3873083,4133028⟩,
  ⟨3872951,4132903⟩
]

theorem screenA135500Block03648_03680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03648 screenA135500Boundary03680 screenA135500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3648 screenA135500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03680_03712 : List CellEndpoint := [
  ⟨3872818,4132778⟩,
  ⟨3872686,4132653⟩,
  ⟨3872553,4132528⟩,
  ⟨3872421,4132404⟩,
  ⟨3872289,4132279⟩,
  ⟨3872157,4132154⟩,
  ⟨3872024,4132029⟩,
  ⟨3871892,4131905⟩,
  ⟨3871760,4131780⟩,
  ⟨3871628,4131656⟩,
  ⟨3871496,4131531⟩,
  ⟨3871364,4131406⟩,
  ⟨3871232,4131282⟩,
  ⟨3871100,4131157⟩,
  ⟨3870968,4131033⟩,
  ⟨3870836,4130908⟩,
  ⟨3870704,4130784⟩,
  ⟨3870572,4130660⟩,
  ⟨3870440,4130535⟩,
  ⟨3870309,4130411⟩,
  ⟨3870177,4130287⟩,
  ⟨3870045,4130163⟩,
  ⟨3869913,4130038⟩,
  ⟨3869782,4129914⟩,
  ⟨3869650,4129790⟩,
  ⟨3869518,4129666⟩,
  ⟨3869387,4129542⟩,
  ⟨3869255,4129418⟩,
  ⟨3869124,4129294⟩,
  ⟨3868992,4129170⟩,
  ⟨3868861,4129046⟩,
  ⟨3868729,4128922⟩
]

theorem screenA135500Block03680_03712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03680 screenA135500Boundary03712 screenA135500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3680 screenA135500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03712_03744 : List CellEndpoint := [
  ⟨3868598,4128798⟩,
  ⟨3868467,4128674⟩,
  ⟨3868335,4128550⟩,
  ⟨3868204,4128426⟩,
  ⟨3868073,4128302⟩,
  ⟨3867942,4128179⟩,
  ⟨3867810,4128055⟩,
  ⟨3867679,4127931⟩,
  ⟨3867548,4127808⟩,
  ⟨3867417,4127684⟩,
  ⟨3867286,4127560⟩,
  ⟨3867155,4127437⟩,
  ⟨3867024,4127313⟩,
  ⟨3866893,4127190⟩,
  ⟨3866762,4127066⟩,
  ⟨3866631,4126943⟩,
  ⟨3866500,4126819⟩,
  ⟨3866369,4126696⟩,
  ⟨3866238,4126572⟩,
  ⟨3866108,4126449⟩,
  ⟨3865977,4126326⟩,
  ⟨3865846,4126202⟩,
  ⟨3865715,4126079⟩,
  ⟨3865585,4125956⟩,
  ⟨3865454,4125833⟩,
  ⟨3865323,4125710⟩,
  ⟨3865193,4125586⟩,
  ⟨3865062,4125463⟩,
  ⟨3864932,4125340⟩,
  ⟨3864801,4125217⟩,
  ⟨3864671,4125094⟩,
  ⟨3864540,4124971⟩
]

theorem screenA135500Block03712_03744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03712 screenA135500Boundary03744 screenA135500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3712 screenA135500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03744_03776 : List CellEndpoint := [
  ⟨3864410,4124848⟩,
  ⟨3864280,4124725⟩,
  ⟨3864149,4124602⟩,
  ⟨3864019,4124479⟩,
  ⟨3863889,4124357⟩,
  ⟨3863759,4124234⟩,
  ⟨3863628,4124111⟩,
  ⟨3863498,4123988⟩,
  ⟨3863368,4123866⟩,
  ⟨3863238,4123743⟩,
  ⟨3863108,4123620⟩,
  ⟨3862978,4123498⟩,
  ⟨3862848,4123375⟩,
  ⟨3862718,4123252⟩,
  ⟨3862588,4123130⟩,
  ⟨3862458,4123007⟩,
  ⟨3862328,4122885⟩,
  ⟨3862198,4122762⟩,
  ⟨3862068,4122640⟩,
  ⟨3861938,4122517⟩,
  ⟨3861809,4122395⟩,
  ⟨3861679,4122273⟩,
  ⟨3861549,4122150⟩,
  ⟨3861419,4122028⟩,
  ⟨3861290,4121906⟩,
  ⟨3861160,4121784⟩,
  ⟨3861031,4121661⟩,
  ⟨3860901,4121539⟩,
  ⟨3860771,4121417⟩,
  ⟨3860642,4121295⟩,
  ⟨3860512,4121173⟩,
  ⟨3860383,4121051⟩
]

theorem screenA135500Block03744_03776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03744 screenA135500Boundary03776 screenA135500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3744 screenA135500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03776_03808 : List CellEndpoint := [
  ⟨3860254,4120929⟩,
  ⟨3860124,4120807⟩,
  ⟨3859995,4120685⟩,
  ⟨3859866,4120563⟩,
  ⟨3859736,4120441⟩,
  ⟨3859607,4120319⟩,
  ⟨3859478,4120197⟩,
  ⟨3859349,4120075⟩,
  ⟨3859219,4119954⟩,
  ⟨3859090,4119832⟩,
  ⟨3858961,4119710⟩,
  ⟨3858832,4119588⟩,
  ⟨3858703,4119467⟩,
  ⟨3858574,4119345⟩,
  ⟨3858445,4119224⟩,
  ⟨3858316,4119102⟩,
  ⟨3858187,4118980⟩,
  ⟨3858058,4118859⟩,
  ⟨3857929,4118737⟩,
  ⟨3857800,4118616⟩,
  ⟨3857672,4118494⟩,
  ⟨3857543,4118373⟩,
  ⟨3857414,4118252⟩,
  ⟨3857285,4118130⟩,
  ⟨3857157,4118009⟩,
  ⟨3857028,4117888⟩,
  ⟨3856899,4117766⟩,
  ⟨3856771,4117645⟩,
  ⟨3856642,4117524⟩,
  ⟨3856514,4117403⟩,
  ⟨3856385,4117281⟩,
  ⟨3856257,4117160⟩
]

theorem screenA135500Block03776_03808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03776 screenA135500Boundary03808 screenA135500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3776 screenA135500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03808_03840 : List CellEndpoint := [
  ⟨3856128,4117039⟩,
  ⟨3856000,4116918⟩,
  ⟨3855871,4116797⟩,
  ⟨3855743,4116676⟩,
  ⟨3855615,4116555⟩,
  ⟨3855486,4116434⟩,
  ⟨3855358,4116313⟩,
  ⟨3855230,4116192⟩,
  ⟨3855102,4116071⟩,
  ⟨3854974,4115951⟩,
  ⟨3854845,4115830⟩,
  ⟨3854717,4115709⟩,
  ⟨3854589,4115588⟩,
  ⟨3854461,4115467⟩,
  ⟨3854333,4115347⟩,
  ⟨3854205,4115226⟩,
  ⟨3854077,4115105⟩,
  ⟨3853949,4114985⟩,
  ⟨3853821,4114864⟩,
  ⟨3853693,4114744⟩,
  ⟨3853565,4114623⟩,
  ⟨3853438,4114503⟩,
  ⟨3853310,4114382⟩,
  ⟨3853182,4114262⟩,
  ⟨3853054,4114141⟩,
  ⟨3852927,4114021⟩,
  ⟨3852799,4113900⟩,
  ⟨3852671,4113780⟩,
  ⟨3852544,4113660⟩,
  ⟨3852416,4113540⟩,
  ⟨3852289,4113419⟩,
  ⟨3852161,4113299⟩
]

theorem screenA135500Block03808_03840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03808 screenA135500Boundary03840 screenA135500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3808 screenA135500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03840_03872 : List CellEndpoint := [
  ⟨3852033,4113179⟩,
  ⟨3851906,4113059⟩,
  ⟨3851779,4112939⟩,
  ⟨3851651,4112818⟩,
  ⟨3851524,4112698⟩,
  ⟨3851396,4112578⟩,
  ⟨3851269,4112458⟩,
  ⟨3851142,4112338⟩,
  ⟨3851015,4112218⟩,
  ⟨3850887,4112098⟩,
  ⟨3850760,4111978⟩,
  ⟨3850633,4111859⟩,
  ⟨3850506,4111739⟩,
  ⟨3850379,4111619⟩,
  ⟨3850252,4111499⟩,
  ⟨3850124,4111379⟩,
  ⟨3849997,4111259⟩,
  ⟨3849870,4111140⟩,
  ⟨3849743,4111020⟩,
  ⟨3849616,4110900⟩,
  ⟨3849490,4110781⟩,
  ⟨3849363,4110661⟩,
  ⟨3849236,4110542⟩,
  ⟨3849109,4110422⟩,
  ⟨3848982,4110302⟩,
  ⟨3848855,4110183⟩,
  ⟨3848729,4110064⟩,
  ⟨3848602,4109944⟩,
  ⟨3848475,4109825⟩,
  ⟨3848349,4109705⟩,
  ⟨3848222,4109586⟩,
  ⟨3848095,4109467⟩
]

theorem screenA135500Block03840_03872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03840 screenA135500Boundary03872 screenA135500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3840 screenA135500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03872_03904 : List CellEndpoint := [
  ⟨3847969,4109347⟩,
  ⟨3847842,4109228⟩,
  ⟨3847716,4109109⟩,
  ⟨3847589,4108990⟩,
  ⟨3847463,4108870⟩,
  ⟨3847336,4108751⟩,
  ⟨3847210,4108632⟩,
  ⟨3847084,4108513⟩,
  ⟨3846957,4108394⟩,
  ⟨3846831,4108275⟩,
  ⟨3846705,4108156⟩,
  ⟨3846578,4108037⟩,
  ⟨3846452,4107918⟩,
  ⟨3846326,4107799⟩,
  ⟨3846200,4107680⟩,
  ⟨3846074,4107561⟩,
  ⟨3845948,4107442⟩,
  ⟨3845821,4107323⟩,
  ⟨3845695,4107204⟩,
  ⟨3845569,4107086⟩,
  ⟨3845443,4106967⟩,
  ⟨3845317,4106848⟩,
  ⟨3845191,4106730⟩,
  ⟨3845066,4106611⟩,
  ⟨3844940,4106492⟩,
  ⟨3844814,4106374⟩,
  ⟨3844688,4106255⟩,
  ⟨3844562,4106136⟩,
  ⟨3844436,4106018⟩,
  ⟨3844311,4105899⟩,
  ⟨3844185,4105781⟩,
  ⟨3844059,4105662⟩
]

theorem screenA135500Block03872_03904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03872 screenA135500Boundary03904 screenA135500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3872 screenA135500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03904_03936 : List CellEndpoint := [
  ⟨3843934,4105544⟩,
  ⟨3843808,4105426⟩,
  ⟨3843682,4105307⟩,
  ⟨3843557,4105189⟩,
  ⟨3843431,4105071⟩,
  ⟨3843306,4104952⟩,
  ⟨3843180,4104834⟩,
  ⟨3843055,4104716⟩,
  ⟨3842929,4104598⟩,
  ⟨3842804,4104479⟩,
  ⟨3842679,4104361⟩,
  ⟨3842553,4104243⟩,
  ⟨3842428,4104125⟩,
  ⟨3842303,4104007⟩,
  ⟨3842178,4103889⟩,
  ⟨3842052,4103771⟩,
  ⟨3841927,4103653⟩,
  ⟨3841802,4103535⟩,
  ⟨3841677,4103417⟩,
  ⟨3841552,4103299⟩,
  ⟨3841427,4103181⟩,
  ⟨3841302,4103063⟩,
  ⟨3841176,4102945⟩,
  ⟨3841051,4102828⟩,
  ⟨3840927,4102710⟩,
  ⟨3840802,4102592⟩,
  ⟨3840677,4102474⟩,
  ⟨3840552,4102357⟩,
  ⟨3840427,4102239⟩,
  ⟨3840302,4102121⟩,
  ⟨3840177,4102004⟩,
  ⟨3840052,4101886⟩
]

theorem screenA135500Block03904_03936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03904 screenA135500Boundary03936 screenA135500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3904 screenA135500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03936_03968 : List CellEndpoint := [
  ⟨3839928,4101769⟩,
  ⟨3839803,4101651⟩,
  ⟨3839678,4101534⟩,
  ⟨3839554,4101416⟩,
  ⟨3839429,4101299⟩,
  ⟨3839304,4101181⟩,
  ⟨3839180,4101064⟩,
  ⟨3839055,4100946⟩,
  ⟨3838931,4100829⟩,
  ⟨3838806,4100712⟩,
  ⟨3838682,4100594⟩,
  ⟨3838557,4100477⟩,
  ⟨3838433,4100360⟩,
  ⟨3838309,4100243⟩,
  ⟨3838184,4100126⟩,
  ⟨3838060,4100008⟩,
  ⟨3837936,4099891⟩,
  ⟨3837811,4099774⟩,
  ⟨3837687,4099657⟩,
  ⟨3837563,4099540⟩,
  ⟨3837439,4099423⟩,
  ⟨3837314,4099306⟩,
  ⟨3837190,4099189⟩,
  ⟨3837066,4099072⟩,
  ⟨3836942,4098955⟩,
  ⟨3836818,4098838⟩,
  ⟨3836694,4098721⟩,
  ⟨3836570,4098605⟩,
  ⟨3836446,4098488⟩,
  ⟨3836322,4098371⟩,
  ⟨3836198,4098254⟩,
  ⟨3836074,4098137⟩
]

theorem screenA135500Block03936_03968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03936 screenA135500Boundary03968 screenA135500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3936 screenA135500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03968_04000 : List CellEndpoint := [
  ⟨3835950,4098021⟩,
  ⟨3835827,4097904⟩,
  ⟨3835703,4097787⟩,
  ⟨3835579,4097671⟩,
  ⟨3835455,4097554⟩,
  ⟨3835332,4097438⟩,
  ⟨3835208,4097321⟩,
  ⟨3835084,4097204⟩,
  ⟨3834961,4097088⟩,
  ⟨3834837,4096972⟩,
  ⟨3834713,4096855⟩,
  ⟨3834590,4096739⟩,
  ⟨3834466,4096622⟩,
  ⟨3834343,4096506⟩,
  ⟨3834219,4096390⟩,
  ⟨3834096,4096273⟩,
  ⟨3833972,4096157⟩,
  ⟨3833849,4096041⟩,
  ⟨3833726,4095924⟩,
  ⟨3833602,4095808⟩,
  ⟨3833479,4095692⟩,
  ⟨3833356,4095576⟩,
  ⟨3833233,4095460⟩,
  ⟨3833109,4095344⟩,
  ⟨3832986,4095228⟩,
  ⟨3832863,4095112⟩,
  ⟨3832740,4094995⟩,
  ⟨3832617,4094879⟩,
  ⟨3832494,4094764⟩,
  ⟨3832370,4094648⟩,
  ⟨3832247,4094532⟩,
  ⟨3832124,4094416⟩
]

theorem screenA135500Block03968_04000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03968 screenA135500Boundary04000 screenA135500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3968 screenA135500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04000_04032 : List CellEndpoint := [
  ⟨3832001,4094300⟩,
  ⟨3831879,4094184⟩,
  ⟨3831756,4094068⟩,
  ⟨3831633,4093952⟩,
  ⟨3831510,4093837⟩,
  ⟨3831387,4093721⟩,
  ⟨3831264,4093605⟩,
  ⟨3831141,4093489⟩,
  ⟨3831019,4093374⟩,
  ⟨3830896,4093258⟩,
  ⟨3830773,4093143⟩,
  ⟨3830650,4093027⟩,
  ⟨3830528,4092911⟩,
  ⟨3830405,4092796⟩,
  ⟨3830283,4092680⟩,
  ⟨3830160,4092565⟩,
  ⟨3830037,4092449⟩,
  ⟨3829915,4092334⟩,
  ⟨3829792,4092219⟩,
  ⟨3829670,4092103⟩,
  ⟨3829547,4091988⟩,
  ⟨3829425,4091873⟩,
  ⟨3829303,4091757⟩,
  ⟨3829180,4091642⟩,
  ⟨3829058,4091527⟩,
  ⟨3828936,4091411⟩,
  ⟨3828813,4091296⟩,
  ⟨3828691,4091181⟩,
  ⟨3828569,4091066⟩,
  ⟨3828447,4090951⟩,
  ⟨3828325,4090836⟩,
  ⟨3828202,4090721⟩
]

theorem screenA135500Block04000_04032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04000 screenA135500Boundary04032 screenA135500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4000 screenA135500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04032_04064 : List CellEndpoint := [
  ⟨3828080,4090606⟩,
  ⟨3827958,4090491⟩,
  ⟨3827836,4090376⟩,
  ⟨3827714,4090261⟩,
  ⟨3827592,4090146⟩,
  ⟨3827470,4090031⟩,
  ⟨3827348,4089916⟩,
  ⟨3827226,4089801⟩,
  ⟨3827104,4089686⟩,
  ⟨3826982,4089571⟩,
  ⟨3826861,4089457⟩,
  ⟨3826739,4089342⟩,
  ⟨3826617,4089227⟩,
  ⟨3826495,4089112⟩,
  ⟨3826373,4088998⟩,
  ⟨3826252,4088883⟩,
  ⟨3826130,4088768⟩,
  ⟨3826008,4088654⟩,
  ⟨3825887,4088539⟩,
  ⟨3825765,4088425⟩,
  ⟨3825643,4088310⟩,
  ⟨3825522,4088196⟩,
  ⟨3825400,4088081⟩,
  ⟨3825279,4087967⟩,
  ⟨3825157,4087852⟩,
  ⟨3825036,4087738⟩,
  ⟨3824914,4087623⟩,
  ⟨3824793,4087509⟩,
  ⟨3824672,4087395⟩,
  ⟨3824550,4087280⟩,
  ⟨3824429,4087166⟩,
  ⟨3824308,4087052⟩
]

theorem screenA135500Block04032_04064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04032 screenA135500Boundary04064 screenA135500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4032 screenA135500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04064_04096 : List CellEndpoint := [
  ⟨3824186,4086938⟩,
  ⟨3824065,4086823⟩,
  ⟨3823944,4086709⟩,
  ⟨3823823,4086595⟩,
  ⟨3823702,4086481⟩,
  ⟨3823581,4086367⟩,
  ⟨3823459,4086253⟩,
  ⟨3823338,4086139⟩,
  ⟨3823217,4086025⟩,
  ⟨3823096,4085911⟩,
  ⟨3822975,4085797⟩,
  ⟨3822854,4085683⟩,
  ⟨3822733,4085569⟩,
  ⟨3822612,4085455⟩,
  ⟨3822491,4085341⟩,
  ⟨3822371,4085227⟩,
  ⟨3822250,4085113⟩,
  ⟨3822129,4084999⟩,
  ⟨3822008,4084886⟩,
  ⟨3821887,4084772⟩,
  ⟨3821767,4084658⟩,
  ⟨3821646,4084544⟩,
  ⟨3821525,4084431⟩,
  ⟨3821404,4084317⟩,
  ⟨3821284,4084204⟩,
  ⟨3821163,4084090⟩,
  ⟨3821043,4083976⟩,
  ⟨3820922,4083863⟩,
  ⟨3820802,4083749⟩,
  ⟨3820681,4083636⟩,
  ⟨3820561,4083522⟩,
  ⟨3820440,4083409⟩
]

theorem screenA135500Block04064_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04064 screenA135500Boundary04096 screenA135500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4064 screenA135500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03584_03648 : List CellEndpoint := screenA135500Rows03584_03616++screenA135500Rows03616_03648
theorem screenA135500Block03584_03648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03584 screenA135500Boundary03648 screenA135500Rows03584_03648 :=
  screenA135500Block03584_03616.append screenA135500Block03616_03648

def screenA135500Rows03648_03712 : List CellEndpoint := screenA135500Rows03648_03680++screenA135500Rows03680_03712
theorem screenA135500Block03648_03712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03648 screenA135500Boundary03712 screenA135500Rows03648_03712 :=
  screenA135500Block03648_03680.append screenA135500Block03680_03712

def screenA135500Rows03584_03712 : List CellEndpoint := screenA135500Rows03584_03648++screenA135500Rows03648_03712
theorem screenA135500Block03584_03712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03584 screenA135500Boundary03712 screenA135500Rows03584_03712 :=
  screenA135500Block03584_03648.append screenA135500Block03648_03712

def screenA135500Rows03712_03776 : List CellEndpoint := screenA135500Rows03712_03744++screenA135500Rows03744_03776
theorem screenA135500Block03712_03776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03712 screenA135500Boundary03776 screenA135500Rows03712_03776 :=
  screenA135500Block03712_03744.append screenA135500Block03744_03776

def screenA135500Rows03776_03840 : List CellEndpoint := screenA135500Rows03776_03808++screenA135500Rows03808_03840
theorem screenA135500Block03776_03840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03776 screenA135500Boundary03840 screenA135500Rows03776_03840 :=
  screenA135500Block03776_03808.append screenA135500Block03808_03840

def screenA135500Rows03712_03840 : List CellEndpoint := screenA135500Rows03712_03776++screenA135500Rows03776_03840
theorem screenA135500Block03712_03840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03712 screenA135500Boundary03840 screenA135500Rows03712_03840 :=
  screenA135500Block03712_03776.append screenA135500Block03776_03840

def screenA135500Rows03584_03840 : List CellEndpoint := screenA135500Rows03584_03712++screenA135500Rows03712_03840
theorem screenA135500Block03584_03840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03584 screenA135500Boundary03840 screenA135500Rows03584_03840 :=
  screenA135500Block03584_03712.append screenA135500Block03712_03840

def screenA135500Rows03840_03904 : List CellEndpoint := screenA135500Rows03840_03872++screenA135500Rows03872_03904
theorem screenA135500Block03840_03904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03840 screenA135500Boundary03904 screenA135500Rows03840_03904 :=
  screenA135500Block03840_03872.append screenA135500Block03872_03904

def screenA135500Rows03904_03968 : List CellEndpoint := screenA135500Rows03904_03936++screenA135500Rows03936_03968
theorem screenA135500Block03904_03968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03904 screenA135500Boundary03968 screenA135500Rows03904_03968 :=
  screenA135500Block03904_03936.append screenA135500Block03936_03968

def screenA135500Rows03840_03968 : List CellEndpoint := screenA135500Rows03840_03904++screenA135500Rows03904_03968
theorem screenA135500Block03840_03968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03840 screenA135500Boundary03968 screenA135500Rows03840_03968 :=
  screenA135500Block03840_03904.append screenA135500Block03904_03968

def screenA135500Rows03968_04032 : List CellEndpoint := screenA135500Rows03968_04000++screenA135500Rows04000_04032
theorem screenA135500Block03968_04032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03968 screenA135500Boundary04032 screenA135500Rows03968_04032 :=
  screenA135500Block03968_04000.append screenA135500Block04000_04032

def screenA135500Rows04032_04096 : List CellEndpoint := screenA135500Rows04032_04064++screenA135500Rows04064_04096
theorem screenA135500Block04032_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04032 screenA135500Boundary04096 screenA135500Rows04032_04096 :=
  screenA135500Block04032_04064.append screenA135500Block04064_04096

def screenA135500Rows03968_04096 : List CellEndpoint := screenA135500Rows03968_04032++screenA135500Rows04032_04096
theorem screenA135500Block03968_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03968 screenA135500Boundary04096 screenA135500Rows03968_04096 :=
  screenA135500Block03968_04032.append screenA135500Block04032_04096

def screenA135500Rows03840_04096 : List CellEndpoint := screenA135500Rows03840_03968++screenA135500Rows03968_04096
theorem screenA135500Block03840_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03840 screenA135500Boundary04096 screenA135500Rows03840_04096 :=
  screenA135500Block03840_03968.append screenA135500Block03968_04096

def screenA135500Rows03584_04096 : List CellEndpoint := screenA135500Rows03584_03840++screenA135500Rows03840_04096
theorem screenA135500Block03584_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03584 screenA135500Boundary04096 screenA135500Rows03584_04096 :=
  screenA135500Block03584_03840.append screenA135500Block03840_04096

end V8.RealModel.ScreenGrid
