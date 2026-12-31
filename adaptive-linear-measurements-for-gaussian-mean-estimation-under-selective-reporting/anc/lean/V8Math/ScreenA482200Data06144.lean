import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows06144_06176 : List CellEndpoint := [
  ⟨3949169,4204824⟩,
  ⟨3949091,4204750⟩,
  ⟨3949014,4204676⟩,
  ⟨3948936,4204603⟩,
  ⟨3948858,4204529⟩,
  ⟨3948780,4204456⟩,
  ⟨3948702,4204382⟩,
  ⟨3948624,4204308⟩,
  ⟨3948546,4204235⟩,
  ⟨3948468,4204161⟩,
  ⟨3948390,4204088⟩,
  ⟨3948312,4204014⟩,
  ⟨3948235,4203941⟩,
  ⟨3948157,4203867⟩,
  ⟨3948079,4203794⟩,
  ⟨3948001,4203720⟩,
  ⟨3947923,4203647⟩,
  ⟨3947846,4203573⟩,
  ⟨3947768,4203500⟩,
  ⟨3947690,4203427⟩,
  ⟨3947612,4203353⟩,
  ⟨3947535,4203280⟩,
  ⟨3947457,4203206⟩,
  ⟨3947379,4203133⟩,
  ⟨3947301,4203060⟩,
  ⟨3947224,4202986⟩,
  ⟨3947146,4202913⟩,
  ⟨3947068,4202840⟩,
  ⟨3946991,4202766⟩,
  ⟨3946913,4202693⟩,
  ⟨3946836,4202620⟩,
  ⟨3946758,4202546⟩
]

theorem screenA482200Block06144_06176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary06176 screenA482200Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6144 screenA482200Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06176_06208 : List CellEndpoint := [
  ⟨3946680,4202473⟩,
  ⟨3946603,4202400⟩,
  ⟨3946525,4202326⟩,
  ⟨3946448,4202253⟩,
  ⟨3946370,4202180⟩,
  ⟨3946292,4202107⟩,
  ⟨3946215,4202034⟩,
  ⟨3946137,4201960⟩,
  ⟨3946060,4201887⟩,
  ⟨3945982,4201814⟩,
  ⟨3945905,4201741⟩,
  ⟨3945827,4201668⟩,
  ⟨3945750,4201594⟩,
  ⟨3945672,4201521⟩,
  ⟨3945595,4201448⟩,
  ⟨3945517,4201375⟩,
  ⟨3945440,4201302⟩,
  ⟨3945363,4201229⟩,
  ⟨3945285,4201156⟩,
  ⟨3945208,4201083⟩,
  ⟨3945130,4201010⟩,
  ⟨3945053,4200936⟩,
  ⟨3944976,4200863⟩,
  ⟨3944898,4200790⟩,
  ⟨3944821,4200717⟩,
  ⟨3944744,4200644⟩,
  ⟨3944666,4200571⟩,
  ⟨3944589,4200498⟩,
  ⟨3944512,4200425⟩,
  ⟨3944434,4200352⟩,
  ⟨3944357,4200279⟩,
  ⟨3944280,4200206⟩
]

theorem screenA482200Block06176_06208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06176 screenA482200Boundary06208 screenA482200Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6176 screenA482200Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06208_06240 : List CellEndpoint := [
  ⟨3944203,4200133⟩,
  ⟨3944125,4200061⟩,
  ⟨3944048,4199988⟩,
  ⟨3943971,4199915⟩,
  ⟨3943894,4199842⟩,
  ⟨3943816,4199769⟩,
  ⟨3943739,4199696⟩,
  ⟨3943662,4199623⟩,
  ⟨3943585,4199550⟩,
  ⟨3943508,4199477⟩,
  ⟨3943431,4199405⟩,
  ⟨3943353,4199332⟩,
  ⟨3943276,4199259⟩,
  ⟨3943199,4199186⟩,
  ⟨3943122,4199113⟩,
  ⟨3943045,4199041⟩,
  ⟨3942968,4198968⟩,
  ⟨3942891,4198895⟩,
  ⟨3942814,4198822⟩,
  ⟨3942737,4198749⟩,
  ⟨3942660,4198677⟩,
  ⟨3942583,4198604⟩,
  ⟨3942506,4198531⟩,
  ⟨3942429,4198459⟩,
  ⟨3942352,4198386⟩,
  ⟨3942275,4198313⟩,
  ⟨3942198,4198241⟩,
  ⟨3942121,4198168⟩,
  ⟨3942044,4198095⟩,
  ⟨3941967,4198023⟩,
  ⟨3941890,4197950⟩,
  ⟨3941813,4197877⟩
]

theorem screenA482200Block06208_06240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06208 screenA482200Boundary06240 screenA482200Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6208 screenA482200Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06240_06272 : List CellEndpoint := [
  ⟨3941736,4197805⟩,
  ⟨3941659,4197732⟩,
  ⟨3941582,4197660⟩,
  ⟨3941505,4197587⟩,
  ⟨3941429,4197514⟩,
  ⟨3941352,4197442⟩,
  ⟨3941275,4197369⟩,
  ⟨3941198,4197297⟩,
  ⟨3941121,4197224⟩,
  ⟨3941044,4197152⟩,
  ⟨3940968,4197079⟩,
  ⟨3940891,4197007⟩,
  ⟨3940814,4196934⟩,
  ⟨3940737,4196862⟩,
  ⟨3940661,4196789⟩,
  ⟨3940584,4196717⟩,
  ⟨3940507,4196644⟩,
  ⟨3940430,4196572⟩,
  ⟨3940354,4196500⟩,
  ⟨3940277,4196427⟩,
  ⟨3940200,4196355⟩,
  ⟨3940124,4196282⟩,
  ⟨3940047,4196210⟩,
  ⟨3939970,4196138⟩,
  ⟨3939894,4196065⟩,
  ⟨3939817,4195993⟩,
  ⟨3939740,4195921⟩,
  ⟨3939664,4195848⟩,
  ⟨3939587,4195776⟩,
  ⟨3939511,4195704⟩,
  ⟨3939434,4195631⟩,
  ⟨3939357,4195559⟩
]

theorem screenA482200Block06240_06272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06240 screenA482200Boundary06272 screenA482200Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6240 screenA482200Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06272_06304 : List CellEndpoint := [
  ⟨3939281,4195487⟩,
  ⟨3939204,4195414⟩,
  ⟨3939128,4195342⟩,
  ⟨3939051,4195270⟩,
  ⟨3938975,4195198⟩,
  ⟨3938898,4195126⟩,
  ⟨3938822,4195053⟩,
  ⟨3938745,4194981⟩,
  ⟨3938669,4194909⟩,
  ⟨3938592,4194837⟩,
  ⟨3938516,4194765⟩,
  ⟨3938439,4194692⟩,
  ⟨3938363,4194620⟩,
  ⟨3938286,4194548⟩,
  ⟨3938210,4194476⟩,
  ⟨3938134,4194404⟩,
  ⟨3938057,4194332⟩,
  ⟨3937981,4194260⟩,
  ⟨3937905,4194188⟩,
  ⟨3937828,4194115⟩,
  ⟨3937752,4194043⟩,
  ⟨3937675,4193971⟩,
  ⟨3937599,4193899⟩,
  ⟨3937523,4193827⟩,
  ⟨3937447,4193755⟩,
  ⟨3937370,4193683⟩,
  ⟨3937294,4193611⟩,
  ⟨3937218,4193539⟩,
  ⟨3937141,4193467⟩,
  ⟨3937065,4193395⟩,
  ⟨3936989,4193323⟩,
  ⟨3936913,4193251⟩
]

theorem screenA482200Block06272_06304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06272 screenA482200Boundary06304 screenA482200Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6272 screenA482200Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06304_06336 : List CellEndpoint := [
  ⟨3936837,4193179⟩,
  ⟨3936760,4193107⟩,
  ⟨3936684,4193036⟩,
  ⟨3936608,4192964⟩,
  ⟨3936532,4192892⟩,
  ⟨3936456,4192820⟩,
  ⟨3936379,4192748⟩,
  ⟨3936303,4192676⟩,
  ⟨3936227,4192604⟩,
  ⟨3936151,4192532⟩,
  ⟨3936075,4192461⟩,
  ⟨3935999,4192389⟩,
  ⟨3935923,4192317⟩,
  ⟨3935847,4192245⟩,
  ⟨3935771,4192173⟩,
  ⟨3935695,4192101⟩,
  ⟨3935619,4192030⟩,
  ⟨3935542,4191958⟩,
  ⟨3935466,4191886⟩,
  ⟨3935390,4191814⟩,
  ⟨3935314,4191743⟩,
  ⟨3935238,4191671⟩,
  ⟨3935162,4191599⟩,
  ⟨3935087,4191528⟩,
  ⟨3935011,4191456⟩,
  ⟨3934935,4191384⟩,
  ⟨3934859,4191312⟩,
  ⟨3934783,4191241⟩,
  ⟨3934707,4191169⟩,
  ⟨3934631,4191097⟩,
  ⟨3934555,4191026⟩,
  ⟨3934479,4190954⟩
]

theorem screenA482200Block06304_06336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06304 screenA482200Boundary06336 screenA482200Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6304 screenA482200Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06336_06368 : List CellEndpoint := [
  ⟨3934403,4190883⟩,
  ⟨3934327,4190811⟩,
  ⟨3934252,4190739⟩,
  ⟨3934176,4190668⟩,
  ⟨3934100,4190596⟩,
  ⟨3934024,4190525⟩,
  ⟨3933948,4190453⟩,
  ⟨3933872,4190382⟩,
  ⟨3933797,4190310⟩,
  ⟨3933721,4190239⟩,
  ⟨3933645,4190167⟩,
  ⟨3933569,4190095⟩,
  ⟨3933494,4190024⟩,
  ⟨3933418,4189953⟩,
  ⟨3933342,4189881⟩,
  ⟨3933266,4189810⟩,
  ⟨3933191,4189738⟩,
  ⟨3933115,4189667⟩,
  ⟨3933039,4189595⟩,
  ⟨3932964,4189524⟩,
  ⟨3932888,4189452⟩,
  ⟨3932812,4189381⟩,
  ⟨3932737,4189310⟩,
  ⟨3932661,4189238⟩,
  ⟨3932585,4189167⟩,
  ⟨3932510,4189095⟩,
  ⟨3932434,4189024⟩,
  ⟨3932359,4188953⟩,
  ⟨3932283,4188881⟩,
  ⟨3932207,4188810⟩,
  ⟨3932132,4188739⟩,
  ⟨3932056,4188668⟩
]

theorem screenA482200Block06336_06368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06336 screenA482200Boundary06368 screenA482200Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6336 screenA482200Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06368_06400 : List CellEndpoint := [
  ⟨3931981,4188596⟩,
  ⟨3931905,4188525⟩,
  ⟨3931830,4188454⟩,
  ⟨3931754,4188382⟩,
  ⟨3931679,4188311⟩,
  ⟨3931603,4188240⟩,
  ⟨3931528,4188169⟩,
  ⟨3931452,4188097⟩,
  ⟨3931377,4188026⟩,
  ⟨3931301,4187955⟩,
  ⟨3931226,4187884⟩,
  ⟨3931151,4187813⟩,
  ⟨3931075,4187741⟩,
  ⟨3931000,4187670⟩,
  ⟨3930924,4187599⟩,
  ⟨3930849,4187528⟩,
  ⟨3930774,4187457⟩,
  ⟨3930698,4187386⟩,
  ⟨3930623,4187315⟩,
  ⟨3930547,4187244⟩,
  ⟨3930472,4187172⟩,
  ⟨3930397,4187101⟩,
  ⟨3930322,4187030⟩,
  ⟨3930246,4186959⟩,
  ⟨3930171,4186888⟩,
  ⟨3930096,4186817⟩,
  ⟨3930020,4186746⟩,
  ⟨3929945,4186675⟩,
  ⟨3929870,4186604⟩,
  ⟨3929795,4186533⟩,
  ⟨3929719,4186462⟩,
  ⟨3929644,4186391⟩
]

theorem screenA482200Block06368_06400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06368 screenA482200Boundary06400 screenA482200Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6368 screenA482200Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06400_06432 : List CellEndpoint := [
  ⟨3929569,4186320⟩,
  ⟨3929494,4186249⟩,
  ⟨3929419,4186178⟩,
  ⟨3929343,4186107⟩,
  ⟨3929268,4186036⟩,
  ⟨3929193,4185965⟩,
  ⟨3929118,4185895⟩,
  ⟨3929043,4185824⟩,
  ⟨3928968,4185753⟩,
  ⟨3928893,4185682⟩,
  ⟨3928817,4185611⟩,
  ⟨3928742,4185540⟩,
  ⟨3928667,4185469⟩,
  ⟨3928592,4185398⟩,
  ⟨3928517,4185328⟩,
  ⟨3928442,4185257⟩,
  ⟨3928367,4185186⟩,
  ⟨3928292,4185115⟩,
  ⟨3928217,4185044⟩,
  ⟨3928142,4184974⟩,
  ⟨3928067,4184903⟩,
  ⟨3927992,4184832⟩,
  ⟨3927917,4184761⟩,
  ⟨3927842,4184691⟩,
  ⟨3927767,4184620⟩,
  ⟨3927692,4184549⟩,
  ⟨3927617,4184478⟩,
  ⟨3927542,4184408⟩,
  ⟨3927467,4184337⟩,
  ⟨3927392,4184266⟩,
  ⟨3927318,4184196⟩,
  ⟨3927243,4184125⟩
]

theorem screenA482200Block06400_06432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06400 screenA482200Boundary06432 screenA482200Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6400 screenA482200Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06432_06464 : List CellEndpoint := [
  ⟨3927168,4184054⟩,
  ⟨3927093,4183984⟩,
  ⟨3927018,4183913⟩,
  ⟨3926943,4183842⟩,
  ⟨3926868,4183772⟩,
  ⟨3926794,4183701⟩,
  ⟨3926719,4183631⟩,
  ⟨3926644,4183560⟩,
  ⟨3926569,4183490⟩,
  ⟨3926494,4183419⟩,
  ⟨3926420,4183348⟩,
  ⟨3926345,4183278⟩,
  ⟨3926270,4183207⟩,
  ⟨3926195,4183137⟩,
  ⟨3926121,4183066⟩,
  ⟨3926046,4182996⟩,
  ⟨3925971,4182925⟩,
  ⟨3925897,4182855⟩,
  ⟨3925822,4182784⟩,
  ⟨3925747,4182714⟩,
  ⟨3925672,4182643⟩,
  ⟨3925598,4182573⟩,
  ⟨3925523,4182503⟩,
  ⟨3925449,4182432⟩,
  ⟨3925374,4182362⟩,
  ⟨3925299,4182291⟩,
  ⟨3925225,4182221⟩,
  ⟨3925150,4182150⟩,
  ⟨3925075,4182080⟩,
  ⟨3925001,4182010⟩,
  ⟨3924926,4181939⟩,
  ⟨3924852,4181869⟩
]

theorem screenA482200Block06432_06464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06432 screenA482200Boundary06464 screenA482200Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6432 screenA482200Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06464_06496 : List CellEndpoint := [
  ⟨3924777,4181799⟩,
  ⟨3924703,4181728⟩,
  ⟨3924628,4181658⟩,
  ⟨3924554,4181588⟩,
  ⟨3924479,4181517⟩,
  ⟨3924405,4181447⟩,
  ⟨3924330,4181377⟩,
  ⟨3924256,4181307⟩,
  ⟨3924181,4181236⟩,
  ⟨3924107,4181166⟩,
  ⟨3924032,4181096⟩,
  ⟨3923958,4181026⟩,
  ⟨3923883,4180955⟩,
  ⟨3923809,4180885⟩,
  ⟨3923735,4180815⟩,
  ⟨3923660,4180745⟩,
  ⟨3923586,4180675⟩,
  ⟨3923511,4180604⟩,
  ⟨3923437,4180534⟩,
  ⟨3923363,4180464⟩,
  ⟨3923288,4180394⟩,
  ⟨3923214,4180324⟩,
  ⟨3923140,4180254⟩,
  ⟨3923065,4180184⟩,
  ⟨3922991,4180114⟩,
  ⟨3922917,4180043⟩,
  ⟨3922842,4179973⟩,
  ⟨3922768,4179903⟩,
  ⟨3922694,4179833⟩,
  ⟨3922620,4179763⟩,
  ⟨3922545,4179693⟩,
  ⟨3922471,4179623⟩
]

theorem screenA482200Block06464_06496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06464 screenA482200Boundary06496 screenA482200Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6464 screenA482200Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06496_06528 : List CellEndpoint := [
  ⟨3922397,4179553⟩,
  ⟨3922323,4179483⟩,
  ⟨3922249,4179413⟩,
  ⟨3922174,4179343⟩,
  ⟨3922100,4179273⟩,
  ⟨3922026,4179203⟩,
  ⟨3921952,4179133⟩,
  ⟨3921878,4179063⟩,
  ⟨3921804,4178993⟩,
  ⟨3921729,4178923⟩,
  ⟨3921655,4178853⟩,
  ⟨3921581,4178783⟩,
  ⟨3921507,4178714⟩,
  ⟨3921433,4178644⟩,
  ⟨3921359,4178574⟩,
  ⟨3921285,4178504⟩,
  ⟨3921211,4178434⟩,
  ⟨3921137,4178364⟩,
  ⟨3921063,4178294⟩,
  ⟨3920989,4178224⟩,
  ⟨3920915,4178155⟩,
  ⟨3920841,4178085⟩,
  ⟨3920767,4178015⟩,
  ⟨3920693,4177945⟩,
  ⟨3920619,4177875⟩,
  ⟨3920545,4177806⟩,
  ⟨3920471,4177736⟩,
  ⟨3920397,4177666⟩,
  ⟨3920323,4177596⟩,
  ⟨3920249,4177527⟩,
  ⟨3920175,4177457⟩,
  ⟨3920101,4177387⟩
]

theorem screenA482200Block06496_06528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06496 screenA482200Boundary06528 screenA482200Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6496 screenA482200Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06528_06560 : List CellEndpoint := [
  ⟨3920027,4177317⟩,
  ⟨3919953,4177248⟩,
  ⟨3919879,4177178⟩,
  ⟨3919805,4177108⟩,
  ⟨3919732,4177039⟩,
  ⟨3919658,4176969⟩,
  ⟨3919584,4176899⟩,
  ⟨3919510,4176830⟩,
  ⟨3919436,4176760⟩,
  ⟨3919362,4176690⟩,
  ⟨3919289,4176621⟩,
  ⟨3919215,4176551⟩,
  ⟨3919141,4176482⟩,
  ⟨3919067,4176412⟩,
  ⟨3918993,4176342⟩,
  ⟨3918920,4176273⟩,
  ⟨3918846,4176203⟩,
  ⟨3918772,4176134⟩,
  ⟨3918698,4176064⟩,
  ⟨3918625,4175995⟩,
  ⟨3918551,4175925⟩,
  ⟨3918477,4175856⟩,
  ⟨3918404,4175786⟩,
  ⟨3918330,4175717⟩,
  ⟨3918256,4175647⟩,
  ⟨3918183,4175578⟩,
  ⟨3918109,4175508⟩,
  ⟨3918035,4175439⟩,
  ⟨3917962,4175369⟩,
  ⟨3917888,4175300⟩,
  ⟨3917815,4175230⟩,
  ⟨3917741,4175161⟩
]

theorem screenA482200Block06528_06560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06528 screenA482200Boundary06560 screenA482200Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6528 screenA482200Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06560_06592 : List CellEndpoint := [
  ⟨3917667,4175092⟩,
  ⟨3917594,4175022⟩,
  ⟨3917520,4174953⟩,
  ⟨3917447,4174883⟩,
  ⟨3917373,4174814⟩,
  ⟨3917300,4174745⟩,
  ⟨3917226,4174675⟩,
  ⟨3917153,4174606⟩,
  ⟨3917079,4174537⟩,
  ⟨3917006,4174467⟩,
  ⟨3916932,4174398⟩,
  ⟨3916859,4174329⟩,
  ⟨3916785,4174259⟩,
  ⟨3916712,4174190⟩,
  ⟨3916638,4174121⟩,
  ⟨3916565,4174052⟩,
  ⟨3916491,4173982⟩,
  ⟨3916418,4173913⟩,
  ⟨3916345,4173844⟩,
  ⟨3916271,4173775⟩,
  ⟨3916198,4173705⟩,
  ⟨3916124,4173636⟩,
  ⟨3916051,4173567⟩,
  ⟨3915978,4173498⟩,
  ⟨3915904,4173429⟩,
  ⟨3915831,4173359⟩,
  ⟨3915758,4173290⟩,
  ⟨3915684,4173221⟩,
  ⟨3915611,4173152⟩,
  ⟨3915538,4173083⟩,
  ⟨3915464,4173014⟩,
  ⟨3915391,4172945⟩
]

theorem screenA482200Block06560_06592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06560 screenA482200Boundary06592 screenA482200Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6560 screenA482200Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06592_06624 : List CellEndpoint := [
  ⟨3915318,4172876⟩,
  ⟨3915245,4172806⟩,
  ⟨3915171,4172737⟩,
  ⟨3915098,4172668⟩,
  ⟨3915025,4172599⟩,
  ⟨3914952,4172530⟩,
  ⟨3914878,4172461⟩,
  ⟨3914805,4172392⟩,
  ⟨3914732,4172323⟩,
  ⟨3914659,4172254⟩,
  ⟨3914586,4172185⟩,
  ⟨3914512,4172116⟩,
  ⟨3914439,4172047⟩,
  ⟨3914366,4171978⟩,
  ⟨3914293,4171909⟩,
  ⟨3914220,4171840⟩,
  ⟨3914147,4171771⟩,
  ⟨3914074,4171702⟩,
  ⟨3914001,4171633⟩,
  ⟨3913927,4171564⟩,
  ⟨3913854,4171495⟩,
  ⟨3913781,4171426⟩,
  ⟨3913708,4171358⟩,
  ⟨3913635,4171289⟩,
  ⟨3913562,4171220⟩,
  ⟨3913489,4171151⟩,
  ⟨3913416,4171082⟩,
  ⟨3913343,4171013⟩,
  ⟨3913270,4170944⟩,
  ⟨3913197,4170876⟩,
  ⟨3913124,4170807⟩,
  ⟨3913051,4170738⟩
]

theorem screenA482200Block06592_06624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06592 screenA482200Boundary06624 screenA482200Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6592 screenA482200Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06624_06656 : List CellEndpoint := [
  ⟨3912978,4170669⟩,
  ⟨3912905,4170600⟩,
  ⟨3912832,4170532⟩,
  ⟨3912759,4170463⟩,
  ⟨3912686,4170394⟩,
  ⟨3912614,4170325⟩,
  ⟨3912541,4170256⟩,
  ⟨3912468,4170188⟩,
  ⟨3912395,4170119⟩,
  ⟨3912322,4170050⟩,
  ⟨3912249,4169982⟩,
  ⟨3912176,4169913⟩,
  ⟨3912103,4169844⟩,
  ⟨3912031,4169775⟩,
  ⟨3911958,4169707⟩,
  ⟨3911885,4169638⟩,
  ⟨3911812,4169569⟩,
  ⟨3911739,4169501⟩,
  ⟨3911667,4169432⟩,
  ⟨3911594,4169364⟩,
  ⟨3911521,4169295⟩,
  ⟨3911448,4169226⟩,
  ⟨3911376,4169158⟩,
  ⟨3911303,4169089⟩,
  ⟨3911230,4169021⟩,
  ⟨3911157,4168952⟩,
  ⟨3911085,4168883⟩,
  ⟨3911012,4168815⟩,
  ⟨3910939,4168746⟩,
  ⟨3910867,4168678⟩,
  ⟨3910794,4168609⟩,
  ⟨3910721,4168541⟩
]

theorem screenA482200Block06624_06656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06624 screenA482200Boundary06656 screenA482200Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 6624 screenA482200Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows06144_06208 : List CellEndpoint := screenA482200Rows06144_06176++screenA482200Rows06176_06208
theorem screenA482200Block06144_06208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary06208 screenA482200Rows06144_06208 :=
  screenA482200Block06144_06176.append screenA482200Block06176_06208

def screenA482200Rows06208_06272 : List CellEndpoint := screenA482200Rows06208_06240++screenA482200Rows06240_06272
theorem screenA482200Block06208_06272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06208 screenA482200Boundary06272 screenA482200Rows06208_06272 :=
  screenA482200Block06208_06240.append screenA482200Block06240_06272

def screenA482200Rows06144_06272 : List CellEndpoint := screenA482200Rows06144_06208++screenA482200Rows06208_06272
theorem screenA482200Block06144_06272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary06272 screenA482200Rows06144_06272 :=
  screenA482200Block06144_06208.append screenA482200Block06208_06272

def screenA482200Rows06272_06336 : List CellEndpoint := screenA482200Rows06272_06304++screenA482200Rows06304_06336
theorem screenA482200Block06272_06336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06272 screenA482200Boundary06336 screenA482200Rows06272_06336 :=
  screenA482200Block06272_06304.append screenA482200Block06304_06336

def screenA482200Rows06336_06400 : List CellEndpoint := screenA482200Rows06336_06368++screenA482200Rows06368_06400
theorem screenA482200Block06336_06400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06336 screenA482200Boundary06400 screenA482200Rows06336_06400 :=
  screenA482200Block06336_06368.append screenA482200Block06368_06400

def screenA482200Rows06272_06400 : List CellEndpoint := screenA482200Rows06272_06336++screenA482200Rows06336_06400
theorem screenA482200Block06272_06400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06272 screenA482200Boundary06400 screenA482200Rows06272_06400 :=
  screenA482200Block06272_06336.append screenA482200Block06336_06400

def screenA482200Rows06144_06400 : List CellEndpoint := screenA482200Rows06144_06272++screenA482200Rows06272_06400
theorem screenA482200Block06144_06400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary06400 screenA482200Rows06144_06400 :=
  screenA482200Block06144_06272.append screenA482200Block06272_06400

def screenA482200Rows06400_06464 : List CellEndpoint := screenA482200Rows06400_06432++screenA482200Rows06432_06464
theorem screenA482200Block06400_06464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06400 screenA482200Boundary06464 screenA482200Rows06400_06464 :=
  screenA482200Block06400_06432.append screenA482200Block06432_06464

def screenA482200Rows06464_06528 : List CellEndpoint := screenA482200Rows06464_06496++screenA482200Rows06496_06528
theorem screenA482200Block06464_06528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06464 screenA482200Boundary06528 screenA482200Rows06464_06528 :=
  screenA482200Block06464_06496.append screenA482200Block06496_06528

def screenA482200Rows06400_06528 : List CellEndpoint := screenA482200Rows06400_06464++screenA482200Rows06464_06528
theorem screenA482200Block06400_06528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06400 screenA482200Boundary06528 screenA482200Rows06400_06528 :=
  screenA482200Block06400_06464.append screenA482200Block06464_06528

def screenA482200Rows06528_06592 : List CellEndpoint := screenA482200Rows06528_06560++screenA482200Rows06560_06592
theorem screenA482200Block06528_06592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06528 screenA482200Boundary06592 screenA482200Rows06528_06592 :=
  screenA482200Block06528_06560.append screenA482200Block06560_06592

def screenA482200Rows06592_06656 : List CellEndpoint := screenA482200Rows06592_06624++screenA482200Rows06624_06656
theorem screenA482200Block06592_06656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06592 screenA482200Boundary06656 screenA482200Rows06592_06656 :=
  screenA482200Block06592_06624.append screenA482200Block06624_06656

def screenA482200Rows06528_06656 : List CellEndpoint := screenA482200Rows06528_06592++screenA482200Rows06592_06656
theorem screenA482200Block06528_06656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06528 screenA482200Boundary06656 screenA482200Rows06528_06656 :=
  screenA482200Block06528_06592.append screenA482200Block06592_06656

def screenA482200Rows06400_06656 : List CellEndpoint := screenA482200Rows06400_06528++screenA482200Rows06528_06656
theorem screenA482200Block06400_06656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06400 screenA482200Boundary06656 screenA482200Rows06400_06656 :=
  screenA482200Block06400_06528.append screenA482200Block06528_06656

def screenA482200Rows06144_06656 : List CellEndpoint := screenA482200Rows06144_06400++screenA482200Rows06400_06656
theorem screenA482200Block06144_06656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary06656 screenA482200Rows06144_06656 :=
  screenA482200Block06144_06400.append screenA482200Block06400_06656

end V8.RealModel.ScreenGrid
