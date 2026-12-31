import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows04608_04640 : List CellEndpoint := [
  ⟨3829511,4091951⟩,
  ⟨3829405,4091851⟩,
  ⟨3829298,4091750⟩,
  ⟨3829191,4091650⟩,
  ⟨3829084,4091549⟩,
  ⟨3828978,4091449⟩,
  ⟨3828871,4091348⟩,
  ⟨3828764,4091248⟩,
  ⟨3828657,4091147⟩,
  ⟨3828551,4091047⟩,
  ⟨3828444,4090946⟩,
  ⟨3828338,4090846⟩,
  ⟨3828231,4090745⟩,
  ⟨3828124,4090645⟩,
  ⟨3828018,4090545⟩,
  ⟨3827911,4090444⟩,
  ⟨3827805,4090344⟩,
  ⟨3827698,4090244⟩,
  ⟨3827592,4090143⟩,
  ⟨3827485,4090043⟩,
  ⟨3827379,4089943⟩,
  ⟨3827272,4089843⟩,
  ⟨3827166,4089742⟩,
  ⟨3827060,4089642⟩,
  ⟨3826953,4089542⟩,
  ⟨3826847,4089442⟩,
  ⟨3826741,4089342⟩,
  ⟨3826634,4089242⟩,
  ⟨3826528,4089142⟩,
  ⟨3826422,4089042⟩,
  ⟨3826316,4088941⟩,
  ⟨3826209,4088841⟩
]

theorem screenA175400Block04608_04640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04608 screenA175400Boundary04640 screenA175400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4608 screenA175400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04640_04672 : List CellEndpoint := [
  ⟨3826103,4088741⟩,
  ⟨3825997,4088641⟩,
  ⟨3825891,4088541⟩,
  ⟨3825785,4088442⟩,
  ⟨3825679,4088342⟩,
  ⟨3825573,4088242⟩,
  ⟨3825467,4088142⟩,
  ⟨3825361,4088042⟩,
  ⟨3825254,4087942⟩,
  ⟨3825148,4087842⟩,
  ⟨3825042,4087742⟩,
  ⟨3824937,4087643⟩,
  ⟨3824831,4087543⟩,
  ⟨3824725,4087443⟩,
  ⟨3824619,4087343⟩,
  ⟨3824513,4087244⟩,
  ⟨3824407,4087144⟩,
  ⟨3824301,4087044⟩,
  ⟨3824195,4086945⟩,
  ⟨3824089,4086845⟩,
  ⟨3823984,4086745⟩,
  ⟨3823878,4086646⟩,
  ⟨3823772,4086546⟩,
  ⟨3823666,4086447⟩,
  ⟨3823561,4086347⟩,
  ⟨3823455,4086247⟩,
  ⟨3823349,4086148⟩,
  ⟨3823244,4086048⟩,
  ⟨3823138,4085949⟩,
  ⟨3823033,4085850⟩,
  ⟨3822927,4085750⟩,
  ⟨3822821,4085651⟩
]

theorem screenA175400Block04640_04672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04640 screenA175400Boundary04672 screenA175400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4640 screenA175400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04672_04704 : List CellEndpoint := [
  ⟨3822716,4085551⟩,
  ⟨3822610,4085452⟩,
  ⟨3822505,4085353⟩,
  ⟨3822399,4085253⟩,
  ⟨3822294,4085154⟩,
  ⟨3822188,4085055⟩,
  ⟨3822083,4084955⟩,
  ⟨3821978,4084856⟩,
  ⟨3821872,4084757⟩,
  ⟨3821767,4084658⟩,
  ⟨3821661,4084558⟩,
  ⟨3821556,4084459⟩,
  ⟨3821451,4084360⟩,
  ⟨3821345,4084261⟩,
  ⟨3821240,4084162⟩,
  ⟨3821135,4084063⟩,
  ⟨3821030,4083964⟩,
  ⟨3820925,4083864⟩,
  ⟨3820819,4083765⟩,
  ⟨3820714,4083666⟩,
  ⟨3820609,4083567⟩,
  ⟨3820504,4083468⟩,
  ⟨3820399,4083369⟩,
  ⟨3820294,4083270⟩,
  ⟨3820189,4083171⟩,
  ⟨3820084,4083073⟩,
  ⟨3819978,4082974⟩,
  ⟨3819873,4082875⟩,
  ⟨3819768,4082776⟩,
  ⟨3819663,4082677⟩,
  ⟨3819559,4082578⟩,
  ⟨3819454,4082479⟩
]

theorem screenA175400Block04672_04704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04672 screenA175400Boundary04704 screenA175400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4672 screenA175400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04704_04736 : List CellEndpoint := [
  ⟨3819349,4082381⟩,
  ⟨3819244,4082282⟩,
  ⟨3819139,4082183⟩,
  ⟨3819034,4082084⟩,
  ⟨3818929,4081986⟩,
  ⟨3818824,4081887⟩,
  ⟨3818720,4081788⟩,
  ⟨3818615,4081690⟩,
  ⟨3818510,4081591⟩,
  ⟨3818405,4081492⟩,
  ⟨3818301,4081394⟩,
  ⟨3818196,4081295⟩,
  ⟨3818091,4081197⟩,
  ⟨3817987,4081098⟩,
  ⟨3817882,4081000⟩,
  ⟨3817777,4080901⟩,
  ⟨3817673,4080803⟩,
  ⟨3817568,4080704⟩,
  ⟨3817464,4080606⟩,
  ⟨3817359,4080507⟩,
  ⟨3817254,4080409⟩,
  ⟨3817150,4080310⟩,
  ⟨3817045,4080212⟩,
  ⟨3816941,4080114⟩,
  ⟨3816837,4080015⟩,
  ⟨3816732,4079917⟩,
  ⟨3816628,4079819⟩,
  ⟨3816523,4079720⟩,
  ⟨3816419,4079622⟩,
  ⟨3816315,4079524⟩,
  ⟨3816210,4079426⟩,
  ⟨3816106,4079327⟩
]

theorem screenA175400Block04704_04736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04704 screenA175400Boundary04736 screenA175400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4704 screenA175400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04736_04768 : List CellEndpoint := [
  ⟨3816002,4079229⟩,
  ⟨3815897,4079131⟩,
  ⟨3815793,4079033⟩,
  ⟨3815689,4078935⟩,
  ⟨3815585,4078837⟩,
  ⟨3815481,4078739⟩,
  ⟨3815376,4078640⟩,
  ⟨3815272,4078542⟩,
  ⟨3815168,4078444⟩,
  ⟨3815064,4078346⟩,
  ⟨3814960,4078248⟩,
  ⟨3814856,4078150⟩,
  ⟨3814752,4078052⟩,
  ⟨3814648,4077954⟩,
  ⟨3814544,4077857⟩,
  ⟨3814440,4077759⟩,
  ⟨3814336,4077661⟩,
  ⟨3814232,4077563⟩,
  ⟨3814128,4077465⟩,
  ⟨3814024,4077367⟩,
  ⟨3813920,4077269⟩,
  ⟨3813816,4077172⟩,
  ⟨3813712,4077074⟩,
  ⟨3813608,4076976⟩,
  ⟨3813505,4076878⟩,
  ⟨3813401,4076780⟩,
  ⟨3813297,4076683⟩,
  ⟨3813193,4076585⟩,
  ⟨3813089,4076487⟩,
  ⟨3812986,4076390⟩,
  ⟨3812882,4076292⟩,
  ⟨3812778,4076195⟩
]

theorem screenA175400Block04736_04768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04736 screenA175400Boundary04768 screenA175400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4736 screenA175400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04768_04800 : List CellEndpoint := [
  ⟨3812675,4076097⟩,
  ⟨3812571,4075999⟩,
  ⟨3812467,4075902⟩,
  ⟨3812364,4075804⟩,
  ⟨3812260,4075707⟩,
  ⟨3812157,4075609⟩,
  ⟨3812053,4075512⟩,
  ⟨3811949,4075414⟩,
  ⟨3811846,4075317⟩,
  ⟨3811742,4075219⟩,
  ⟨3811639,4075122⟩,
  ⟨3811536,4075025⟩,
  ⟨3811432,4074927⟩,
  ⟨3811329,4074830⟩,
  ⟨3811225,4074732⟩,
  ⟨3811122,4074635⟩,
  ⟨3811018,4074538⟩,
  ⟨3810915,4074441⟩,
  ⟨3810812,4074343⟩,
  ⟨3810708,4074246⟩,
  ⟨3810605,4074149⟩,
  ⟨3810502,4074052⟩,
  ⟨3810399,4073954⟩,
  ⟨3810295,4073857⟩,
  ⟨3810192,4073760⟩,
  ⟨3810089,4073663⟩,
  ⟨3809986,4073566⟩,
  ⟨3809883,4073469⟩,
  ⟨3809780,4073372⟩,
  ⟨3809676,4073274⟩,
  ⟨3809573,4073177⟩,
  ⟨3809470,4073080⟩
]

theorem screenA175400Block04768_04800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04768 screenA175400Boundary04800 screenA175400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4768 screenA175400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04800_04832 : List CellEndpoint := [
  ⟨3809367,4072983⟩,
  ⟨3809264,4072886⟩,
  ⟨3809161,4072789⟩,
  ⟨3809058,4072692⟩,
  ⟨3808955,4072595⟩,
  ⟨3808852,4072499⟩,
  ⟨3808749,4072402⟩,
  ⟨3808646,4072305⟩,
  ⟨3808543,4072208⟩,
  ⟨3808440,4072111⟩,
  ⟨3808338,4072014⟩,
  ⟨3808235,4071917⟩,
  ⟨3808132,4071821⟩,
  ⟨3808029,4071724⟩,
  ⟨3807926,4071627⟩,
  ⟨3807823,4071530⟩,
  ⟨3807721,4071434⟩,
  ⟨3807618,4071337⟩,
  ⟨3807515,4071240⟩,
  ⟨3807412,4071144⟩,
  ⟨3807310,4071047⟩,
  ⟨3807207,4070950⟩,
  ⟨3807104,4070854⟩,
  ⟨3807002,4070757⟩,
  ⟨3806899,4070660⟩,
  ⟨3806797,4070564⟩,
  ⟨3806694,4070467⟩,
  ⟨3806592,4070371⟩,
  ⟨3806489,4070274⟩,
  ⟨3806386,4070178⟩,
  ⟨3806284,4070081⟩,
  ⟨3806181,4069985⟩
]

theorem screenA175400Block04800_04832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04800 screenA175400Boundary04832 screenA175400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4800 screenA175400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04832_04864 : List CellEndpoint := [
  ⟨3806079,4069888⟩,
  ⟨3805977,4069792⟩,
  ⟨3805874,4069696⟩,
  ⟨3805772,4069599⟩,
  ⟨3805669,4069503⟩,
  ⟨3805567,4069406⟩,
  ⟨3805465,4069310⟩,
  ⟨3805362,4069214⟩,
  ⟨3805260,4069118⟩,
  ⟨3805158,4069021⟩,
  ⟨3805055,4068925⟩,
  ⟨3804953,4068829⟩,
  ⟨3804851,4068733⟩,
  ⟨3804749,4068636⟩,
  ⟨3804646,4068540⟩,
  ⟨3804544,4068444⟩,
  ⟨3804442,4068348⟩,
  ⟨3804340,4068252⟩,
  ⟨3804238,4068156⟩,
  ⟨3804136,4068059⟩,
  ⟨3804034,4067963⟩,
  ⟨3803932,4067867⟩,
  ⟨3803830,4067771⟩,
  ⟨3803727,4067675⟩,
  ⟨3803625,4067579⟩,
  ⟨3803523,4067483⟩,
  ⟨3803421,4067387⟩,
  ⟨3803320,4067291⟩,
  ⟨3803218,4067195⟩,
  ⟨3803116,4067099⟩,
  ⟨3803014,4067003⟩,
  ⟨3802912,4066908⟩
]

theorem screenA175400Block04832_04864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04832 screenA175400Boundary04864 screenA175400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4832 screenA175400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04864_04896 : List CellEndpoint := [
  ⟨3802810,4066812⟩,
  ⟨3802708,4066716⟩,
  ⟨3802606,4066620⟩,
  ⟨3802505,4066524⟩,
  ⟨3802403,4066428⟩,
  ⟨3802301,4066333⟩,
  ⟨3802199,4066237⟩,
  ⟨3802097,4066141⟩,
  ⟨3801996,4066045⟩,
  ⟨3801894,4065950⟩,
  ⟨3801792,4065854⟩,
  ⟨3801691,4065758⟩,
  ⟨3801589,4065663⟩,
  ⟨3801487,4065567⟩,
  ⟨3801386,4065471⟩,
  ⟨3801284,4065376⟩,
  ⟨3801183,4065280⟩,
  ⟨3801081,4065185⟩,
  ⟨3800980,4065089⟩,
  ⟨3800878,4064994⟩,
  ⟨3800776,4064898⟩,
  ⟨3800675,4064803⟩,
  ⟨3800574,4064707⟩,
  ⟨3800472,4064612⟩,
  ⟨3800371,4064516⟩,
  ⟨3800269,4064421⟩,
  ⟨3800168,4064325⟩,
  ⟨3800066,4064230⟩,
  ⟨3799965,4064134⟩,
  ⟨3799864,4064039⟩,
  ⟨3799762,4063944⟩,
  ⟨3799661,4063848⟩
]

theorem screenA175400Block04864_04896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04864 screenA175400Boundary04896 screenA175400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4864 screenA175400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04896_04928 : List CellEndpoint := [
  ⟨3799560,4063753⟩,
  ⟨3799459,4063658⟩,
  ⟨3799357,4063563⟩,
  ⟨3799256,4063467⟩,
  ⟨3799155,4063372⟩,
  ⟨3799054,4063277⟩,
  ⟨3798953,4063182⟩,
  ⟨3798851,4063086⟩,
  ⟨3798750,4062991⟩,
  ⟨3798649,4062896⟩,
  ⟨3798548,4062801⟩,
  ⟨3798447,4062706⟩,
  ⟨3798346,4062611⟩,
  ⟨3798245,4062516⟩,
  ⟨3798144,4062421⟩,
  ⟨3798043,4062326⟩,
  ⟨3797942,4062231⟩,
  ⟨3797841,4062136⟩,
  ⟨3797740,4062041⟩,
  ⟨3797639,4061946⟩,
  ⟨3797538,4061851⟩,
  ⟨3797437,4061756⟩,
  ⟨3797336,4061661⟩,
  ⟨3797235,4061566⟩,
  ⟨3797134,4061471⟩,
  ⟨3797034,4061376⟩,
  ⟨3796933,4061281⟩,
  ⟨3796832,4061186⟩,
  ⟨3796731,4061092⟩,
  ⟨3796630,4060997⟩,
  ⟨3796530,4060902⟩,
  ⟨3796429,4060807⟩
]

theorem screenA175400Block04896_04928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04896 screenA175400Boundary04928 screenA175400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4896 screenA175400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04928_04960 : List CellEndpoint := [
  ⟨3796328,4060712⟩,
  ⟨3796228,4060618⟩,
  ⟨3796127,4060523⟩,
  ⟨3796026,4060428⟩,
  ⟨3795926,4060334⟩,
  ⟨3795825,4060239⟩,
  ⟨3795724,4060144⟩,
  ⟨3795624,4060050⟩,
  ⟨3795523,4059955⟩,
  ⟨3795423,4059860⟩,
  ⟨3795322,4059766⟩,
  ⟨3795222,4059671⟩,
  ⟨3795121,4059577⟩,
  ⟨3795021,4059482⟩,
  ⟨3794920,4059388⟩,
  ⟨3794820,4059293⟩,
  ⟨3794719,4059199⟩,
  ⟨3794619,4059104⟩,
  ⟨3794519,4059010⟩,
  ⟨3794418,4058915⟩,
  ⟨3794318,4058821⟩,
  ⟨3794218,4058727⟩,
  ⟨3794117,4058632⟩,
  ⟨3794017,4058538⟩,
  ⟨3793917,4058443⟩,
  ⟨3793817,4058349⟩,
  ⟨3793716,4058255⟩,
  ⟨3793616,4058161⟩,
  ⟨3793516,4058066⟩,
  ⟨3793416,4057972⟩,
  ⟨3793315,4057878⟩,
  ⟨3793215,4057784⟩
]

theorem screenA175400Block04928_04960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04928 screenA175400Boundary04960 screenA175400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4928 screenA175400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04960_04992 : List CellEndpoint := [
  ⟨3793115,4057689⟩,
  ⟨3793015,4057595⟩,
  ⟨3792915,4057501⟩,
  ⟨3792815,4057407⟩,
  ⟨3792715,4057313⟩,
  ⟨3792615,4057219⟩,
  ⟨3792515,4057124⟩,
  ⟨3792415,4057030⟩,
  ⟨3792315,4056936⟩,
  ⟨3792215,4056842⟩,
  ⟨3792115,4056748⟩,
  ⟨3792015,4056654⟩,
  ⟨3791915,4056560⟩,
  ⟨3791815,4056466⟩,
  ⟨3791715,4056372⟩,
  ⟨3791615,4056278⟩,
  ⟨3791515,4056184⟩,
  ⟨3791416,4056090⟩,
  ⟨3791316,4055997⟩,
  ⟨3791216,4055903⟩,
  ⟨3791116,4055809⟩,
  ⟨3791016,4055715⟩,
  ⟨3790917,4055621⟩,
  ⟨3790817,4055527⟩,
  ⟨3790717,4055434⟩,
  ⟨3790618,4055340⟩,
  ⟨3790518,4055246⟩,
  ⟨3790418,4055152⟩,
  ⟨3790319,4055058⟩,
  ⟨3790219,4054965⟩,
  ⟨3790119,4054871⟩,
  ⟨3790020,4054777⟩
]

theorem screenA175400Block04960_04992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04960 screenA175400Boundary04992 screenA175400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4960 screenA175400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04992_05024 : List CellEndpoint := [
  ⟨3789920,4054684⟩,
  ⟨3789821,4054590⟩,
  ⟨3789721,4054496⟩,
  ⟨3789622,4054403⟩,
  ⟨3789522,4054309⟩,
  ⟨3789423,4054216⟩,
  ⟨3789323,4054122⟩,
  ⟨3789224,4054029⟩,
  ⟨3789124,4053935⟩,
  ⟨3789025,4053841⟩,
  ⟨3788926,4053748⟩,
  ⟨3788826,4053655⟩,
  ⟨3788727,4053561⟩,
  ⟨3788627,4053468⟩,
  ⟨3788528,4053374⟩,
  ⟨3788429,4053281⟩,
  ⟨3788330,4053187⟩,
  ⟨3788230,4053094⟩,
  ⟨3788131,4053001⟩,
  ⟨3788032,4052907⟩,
  ⟨3787933,4052814⟩,
  ⟨3787833,4052721⟩,
  ⟨3787734,4052627⟩,
  ⟨3787635,4052534⟩,
  ⟨3787536,4052441⟩,
  ⟨3787437,4052348⟩,
  ⟨3787338,4052254⟩,
  ⟨3787238,4052161⟩,
  ⟨3787139,4052068⟩,
  ⟨3787040,4051975⟩,
  ⟨3786941,4051882⟩,
  ⟨3786842,4051788⟩
]

theorem screenA175400Block04992_05024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04992 screenA175400Boundary05024 screenA175400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4992 screenA175400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05024_05056 : List CellEndpoint := [
  ⟨3786743,4051695⟩,
  ⟨3786644,4051602⟩,
  ⟨3786545,4051509⟩,
  ⟨3786446,4051416⟩,
  ⟨3786347,4051323⟩,
  ⟨3786248,4051230⟩,
  ⟨3786150,4051137⟩,
  ⟨3786051,4051044⟩,
  ⟨3785952,4050951⟩,
  ⟨3785853,4050858⟩,
  ⟨3785754,4050765⟩,
  ⟨3785655,4050672⟩,
  ⟨3785556,4050579⟩,
  ⟨3785458,4050486⟩,
  ⟨3785359,4050393⟩,
  ⟨3785260,4050300⟩,
  ⟨3785161,4050207⟩,
  ⟨3785063,4050115⟩,
  ⟨3784964,4050022⟩,
  ⟨3784865,4049929⟩,
  ⟨3784767,4049836⟩,
  ⟨3784668,4049743⟩,
  ⟨3784569,4049651⟩,
  ⟨3784471,4049558⟩,
  ⟨3784372,4049465⟩,
  ⟨3784274,4049372⟩,
  ⟨3784175,4049280⟩,
  ⟨3784076,4049187⟩,
  ⟨3783978,4049094⟩,
  ⟨3783879,4049002⟩,
  ⟨3783781,4048909⟩,
  ⟨3783682,4048816⟩
]

theorem screenA175400Block05024_05056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05024 screenA175400Boundary05056 screenA175400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5024 screenA175400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05056_05088 : List CellEndpoint := [
  ⟨3783584,4048724⟩,
  ⟨3783485,4048631⟩,
  ⟨3783387,4048539⟩,
  ⟨3783289,4048446⟩,
  ⟨3783190,4048354⟩,
  ⟨3783092,4048261⟩,
  ⟨3782994,4048169⟩,
  ⟨3782895,4048076⟩,
  ⟨3782797,4047984⟩,
  ⟨3782699,4047891⟩,
  ⟨3782600,4047799⟩,
  ⟨3782502,4047706⟩,
  ⟨3782404,4047614⟩,
  ⟨3782306,4047521⟩,
  ⟨3782207,4047429⟩,
  ⟨3782109,4047337⟩,
  ⟨3782011,4047244⟩,
  ⟨3781913,4047152⟩,
  ⟨3781815,4047060⟩,
  ⟨3781716,4046967⟩,
  ⟨3781618,4046875⟩,
  ⟨3781520,4046783⟩,
  ⟨3781422,4046691⟩,
  ⟨3781324,4046598⟩,
  ⟨3781226,4046506⟩,
  ⟨3781128,4046414⟩,
  ⟨3781030,4046322⟩,
  ⟨3780932,4046230⟩,
  ⟨3780834,4046138⟩,
  ⟨3780736,4046045⟩,
  ⟨3780638,4045953⟩,
  ⟨3780540,4045861⟩
]

theorem screenA175400Block05056_05088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05056 screenA175400Boundary05088 screenA175400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5056 screenA175400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05088_05120 : List CellEndpoint := [
  ⟨3780442,4045769⟩,
  ⟨3780344,4045677⟩,
  ⟨3780246,4045585⟩,
  ⟨3780149,4045493⟩,
  ⟨3780051,4045401⟩,
  ⟨3779953,4045309⟩,
  ⟨3779855,4045217⟩,
  ⟨3779757,4045125⟩,
  ⟨3779659,4045033⟩,
  ⟨3779562,4044941⟩,
  ⟨3779464,4044849⟩,
  ⟨3779366,4044757⟩,
  ⟨3779268,4044665⟩,
  ⟨3779171,4044574⟩,
  ⟨3779073,4044482⟩,
  ⟨3778975,4044390⟩,
  ⟨3778878,4044298⟩,
  ⟨3778780,4044206⟩,
  ⟨3778683,4044114⟩,
  ⟨3778585,4044023⟩,
  ⟨3778487,4043931⟩,
  ⟨3778390,4043839⟩,
  ⟨3778292,4043747⟩,
  ⟨3778195,4043656⟩,
  ⟨3778097,4043564⟩,
  ⟨3778000,4043472⟩,
  ⟨3777902,4043381⟩,
  ⟨3777805,4043289⟩,
  ⟨3777707,4043197⟩,
  ⟨3777610,4043106⟩,
  ⟨3777512,4043014⟩,
  ⟨3777415,4042923⟩
]

theorem screenA175400Block05088_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05088 screenA175400Boundary05120 screenA175400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5088 screenA175400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04608_04672 : List CellEndpoint := screenA175400Rows04608_04640++screenA175400Rows04640_04672
theorem screenA175400Block04608_04672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04608 screenA175400Boundary04672 screenA175400Rows04608_04672 :=
  screenA175400Block04608_04640.append screenA175400Block04640_04672

def screenA175400Rows04672_04736 : List CellEndpoint := screenA175400Rows04672_04704++screenA175400Rows04704_04736
theorem screenA175400Block04672_04736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04672 screenA175400Boundary04736 screenA175400Rows04672_04736 :=
  screenA175400Block04672_04704.append screenA175400Block04704_04736

def screenA175400Rows04608_04736 : List CellEndpoint := screenA175400Rows04608_04672++screenA175400Rows04672_04736
theorem screenA175400Block04608_04736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04608 screenA175400Boundary04736 screenA175400Rows04608_04736 :=
  screenA175400Block04608_04672.append screenA175400Block04672_04736

def screenA175400Rows04736_04800 : List CellEndpoint := screenA175400Rows04736_04768++screenA175400Rows04768_04800
theorem screenA175400Block04736_04800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04736 screenA175400Boundary04800 screenA175400Rows04736_04800 :=
  screenA175400Block04736_04768.append screenA175400Block04768_04800

def screenA175400Rows04800_04864 : List CellEndpoint := screenA175400Rows04800_04832++screenA175400Rows04832_04864
theorem screenA175400Block04800_04864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04800 screenA175400Boundary04864 screenA175400Rows04800_04864 :=
  screenA175400Block04800_04832.append screenA175400Block04832_04864

def screenA175400Rows04736_04864 : List CellEndpoint := screenA175400Rows04736_04800++screenA175400Rows04800_04864
theorem screenA175400Block04736_04864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04736 screenA175400Boundary04864 screenA175400Rows04736_04864 :=
  screenA175400Block04736_04800.append screenA175400Block04800_04864

def screenA175400Rows04608_04864 : List CellEndpoint := screenA175400Rows04608_04736++screenA175400Rows04736_04864
theorem screenA175400Block04608_04864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04608 screenA175400Boundary04864 screenA175400Rows04608_04864 :=
  screenA175400Block04608_04736.append screenA175400Block04736_04864

def screenA175400Rows04864_04928 : List CellEndpoint := screenA175400Rows04864_04896++screenA175400Rows04896_04928
theorem screenA175400Block04864_04928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04864 screenA175400Boundary04928 screenA175400Rows04864_04928 :=
  screenA175400Block04864_04896.append screenA175400Block04896_04928

def screenA175400Rows04928_04992 : List CellEndpoint := screenA175400Rows04928_04960++screenA175400Rows04960_04992
theorem screenA175400Block04928_04992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04928 screenA175400Boundary04992 screenA175400Rows04928_04992 :=
  screenA175400Block04928_04960.append screenA175400Block04960_04992

def screenA175400Rows04864_04992 : List CellEndpoint := screenA175400Rows04864_04928++screenA175400Rows04928_04992
theorem screenA175400Block04864_04992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04864 screenA175400Boundary04992 screenA175400Rows04864_04992 :=
  screenA175400Block04864_04928.append screenA175400Block04928_04992

def screenA175400Rows04992_05056 : List CellEndpoint := screenA175400Rows04992_05024++screenA175400Rows05024_05056
theorem screenA175400Block04992_05056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04992 screenA175400Boundary05056 screenA175400Rows04992_05056 :=
  screenA175400Block04992_05024.append screenA175400Block05024_05056

def screenA175400Rows05056_05120 : List CellEndpoint := screenA175400Rows05056_05088++screenA175400Rows05088_05120
theorem screenA175400Block05056_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05056 screenA175400Boundary05120 screenA175400Rows05056_05120 :=
  screenA175400Block05056_05088.append screenA175400Block05088_05120

def screenA175400Rows04992_05120 : List CellEndpoint := screenA175400Rows04992_05056++screenA175400Rows05056_05120
theorem screenA175400Block04992_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04992 screenA175400Boundary05120 screenA175400Rows04992_05120 :=
  screenA175400Block04992_05056.append screenA175400Block05056_05120

def screenA175400Rows04864_05120 : List CellEndpoint := screenA175400Rows04864_04992++screenA175400Rows04992_05120
theorem screenA175400Block04864_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04864 screenA175400Boundary05120 screenA175400Rows04864_05120 :=
  screenA175400Block04864_04992.append screenA175400Block04992_05120

def screenA175400Rows04608_05120 : List CellEndpoint := screenA175400Rows04608_04864++screenA175400Rows04864_05120
theorem screenA175400Block04608_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04608 screenA175400Boundary05120 screenA175400Rows04608_05120 :=
  screenA175400Block04608_04864.append screenA175400Block04864_05120

end V8.RealModel.ScreenGrid
