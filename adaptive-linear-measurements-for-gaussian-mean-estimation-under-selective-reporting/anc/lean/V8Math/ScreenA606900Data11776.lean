import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows11776_11808 : List CellEndpoint := [
  ⟨3685388,3958819⟩,
  ⟨3685343,3958779⟩,
  ⟨3685299,3958738⟩,
  ⟨3685255,3958697⟩,
  ⟨3685211,3958657⟩,
  ⟨3685166,3958616⟩,
  ⟨3685122,3958576⟩,
  ⟨3685078,3958535⟩,
  ⟨3685034,3958495⟩,
  ⟨3684990,3958454⟩,
  ⟨3684945,3958414⟩,
  ⟨3684901,3958373⟩,
  ⟨3684857,3958333⟩,
  ⟨3684813,3958292⟩,
  ⟨3684768,3958251⟩,
  ⟨3684724,3958211⟩,
  ⟨3684680,3958170⟩,
  ⟨3684636,3958130⟩,
  ⟨3684591,3958089⟩,
  ⟨3684547,3958049⟩,
  ⟨3684503,3958008⟩,
  ⟨3684459,3957968⟩,
  ⟨3684415,3957927⟩,
  ⟨3684370,3957887⟩,
  ⟨3684326,3957846⟩,
  ⟨3684282,3957806⟩,
  ⟨3684238,3957765⟩,
  ⟨3684194,3957725⟩,
  ⟨3684150,3957684⟩,
  ⟨3684105,3957644⟩,
  ⟨3684061,3957603⟩,
  ⟨3684017,3957563⟩
]

theorem screenA606900Block11776_11808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11776 screenA606900Boundary11808 screenA606900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11776 screenA606900Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11808_11840 : List CellEndpoint := [
  ⟨3683973,3957522⟩,
  ⟨3683929,3957482⟩,
  ⟨3683884,3957442⟩,
  ⟨3683840,3957401⟩,
  ⟨3683796,3957361⟩,
  ⟨3683752,3957320⟩,
  ⟨3683708,3957280⟩,
  ⟨3683664,3957239⟩,
  ⟨3683620,3957199⟩,
  ⟨3683575,3957158⟩,
  ⟨3683531,3957118⟩,
  ⟨3683487,3957077⟩,
  ⟨3683443,3957037⟩,
  ⟨3683399,3956997⟩,
  ⟨3683355,3956956⟩,
  ⟨3683311,3956916⟩,
  ⟨3683267,3956875⟩,
  ⟨3683222,3956835⟩,
  ⟨3683178,3956795⟩,
  ⟨3683134,3956754⟩,
  ⟨3683090,3956714⟩,
  ⟨3683046,3956673⟩,
  ⟨3683002,3956633⟩,
  ⟨3682958,3956592⟩,
  ⟨3682914,3956552⟩,
  ⟨3682870,3956512⟩,
  ⟨3682825,3956471⟩,
  ⟨3682781,3956431⟩,
  ⟨3682737,3956390⟩,
  ⟨3682693,3956350⟩,
  ⟨3682649,3956310⟩,
  ⟨3682605,3956269⟩
]

theorem screenA606900Block11808_11840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11808 screenA606900Boundary11840 screenA606900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11808 screenA606900Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11840_11872 : List CellEndpoint := [
  ⟨3682561,3956229⟩,
  ⟨3682517,3956189⟩,
  ⟨3682473,3956148⟩,
  ⟨3682429,3956108⟩,
  ⟨3682385,3956068⟩,
  ⟨3682341,3956027⟩,
  ⟨3682297,3955987⟩,
  ⟨3682253,3955946⟩,
  ⟨3682209,3955906⟩,
  ⟨3682164,3955866⟩,
  ⟨3682120,3955825⟩,
  ⟨3682076,3955785⟩,
  ⟨3682032,3955745⟩,
  ⟨3681988,3955704⟩,
  ⟨3681944,3955664⟩,
  ⟨3681900,3955624⟩,
  ⟨3681856,3955583⟩,
  ⟨3681812,3955543⟩,
  ⟨3681768,3955503⟩,
  ⟨3681724,3955462⟩,
  ⟨3681680,3955422⟩,
  ⟨3681636,3955382⟩,
  ⟨3681592,3955341⟩,
  ⟨3681548,3955301⟩,
  ⟨3681504,3955261⟩,
  ⟨3681460,3955221⟩,
  ⟨3681416,3955180⟩,
  ⟨3681372,3955140⟩,
  ⟨3681328,3955100⟩,
  ⟨3681284,3955059⟩,
  ⟨3681240,3955019⟩,
  ⟨3681196,3954979⟩
]

theorem screenA606900Block11840_11872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11840 screenA606900Boundary11872 screenA606900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11840 screenA606900Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11872_11904 : List CellEndpoint := [
  ⟨3681152,3954939⟩,
  ⟨3681108,3954898⟩,
  ⟨3681064,3954858⟩,
  ⟨3681020,3954818⟩,
  ⟨3680976,3954777⟩,
  ⟨3680932,3954737⟩,
  ⟨3680888,3954697⟩,
  ⟨3680844,3954657⟩,
  ⟨3680800,3954616⟩,
  ⟨3680756,3954576⟩,
  ⟨3680712,3954536⟩,
  ⟨3680669,3954496⟩,
  ⟨3680625,3954455⟩,
  ⟨3680581,3954415⟩,
  ⟨3680537,3954375⟩,
  ⟨3680493,3954335⟩,
  ⟨3680449,3954295⟩,
  ⟨3680405,3954254⟩,
  ⟨3680361,3954214⟩,
  ⟨3680317,3954174⟩,
  ⟨3680273,3954134⟩,
  ⟨3680229,3954093⟩,
  ⟨3680185,3954053⟩,
  ⟨3680141,3954013⟩,
  ⟨3680097,3953973⟩,
  ⟨3680054,3953933⟩,
  ⟨3680010,3953892⟩,
  ⟨3679966,3953852⟩,
  ⟨3679922,3953812⟩,
  ⟨3679878,3953772⟩,
  ⟨3679834,3953732⟩,
  ⟨3679790,3953691⟩
]

theorem screenA606900Block11872_11904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11872 screenA606900Boundary11904 screenA606900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11872 screenA606900Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11904_11936 : List CellEndpoint := [
  ⟨3679746,3953651⟩,
  ⟨3679702,3953611⟩,
  ⟨3679658,3953571⟩,
  ⟨3679615,3953531⟩,
  ⟨3679571,3953491⟩,
  ⟨3679527,3953450⟩,
  ⟨3679483,3953410⟩,
  ⟨3679439,3953370⟩,
  ⟨3679395,3953330⟩,
  ⟨3679351,3953290⟩,
  ⟨3679308,3953250⟩,
  ⟨3679264,3953209⟩,
  ⟨3679220,3953169⟩,
  ⟨3679176,3953129⟩,
  ⟨3679132,3953089⟩,
  ⟨3679088,3953049⟩,
  ⟨3679044,3953009⟩,
  ⟨3679001,3952969⟩,
  ⟨3678957,3952929⟩,
  ⟨3678913,3952888⟩,
  ⟨3678869,3952848⟩,
  ⟨3678825,3952808⟩,
  ⟨3678782,3952768⟩,
  ⟨3678738,3952728⟩,
  ⟨3678694,3952688⟩,
  ⟨3678650,3952648⟩,
  ⟨3678606,3952608⟩,
  ⟨3678563,3952567⟩,
  ⟨3678519,3952527⟩,
  ⟨3678475,3952487⟩,
  ⟨3678431,3952447⟩,
  ⟨3678387,3952407⟩
]

theorem screenA606900Block11904_11936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11904 screenA606900Boundary11936 screenA606900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11904 screenA606900Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11936_11968 : List CellEndpoint := [
  ⟨3678344,3952367⟩,
  ⟨3678300,3952327⟩,
  ⟨3678256,3952287⟩,
  ⟨3678212,3952247⟩,
  ⟨3678168,3952207⟩,
  ⟨3678125,3952167⟩,
  ⟨3678081,3952127⟩,
  ⟨3678037,3952087⟩,
  ⟨3677993,3952046⟩,
  ⟨3677950,3952006⟩,
  ⟨3677906,3951966⟩,
  ⟨3677862,3951926⟩,
  ⟨3677818,3951886⟩,
  ⟨3677775,3951846⟩,
  ⟨3677731,3951806⟩,
  ⟨3677687,3951766⟩,
  ⟨3677643,3951726⟩,
  ⟨3677600,3951686⟩,
  ⟨3677556,3951646⟩,
  ⟨3677512,3951606⟩,
  ⟨3677468,3951566⟩,
  ⟨3677425,3951526⟩,
  ⟨3677381,3951486⟩,
  ⟨3677337,3951446⟩,
  ⟨3677293,3951406⟩,
  ⟨3677250,3951366⟩,
  ⟨3677206,3951326⟩,
  ⟨3677162,3951286⟩,
  ⟨3677119,3951246⟩,
  ⟨3677075,3951206⟩,
  ⟨3677031,3951166⟩,
  ⟨3676988,3951126⟩
]

theorem screenA606900Block11936_11968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11936 screenA606900Boundary11968 screenA606900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11936 screenA606900Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11968_12000 : List CellEndpoint := [
  ⟨3676944,3951086⟩,
  ⟨3676900,3951046⟩,
  ⟨3676856,3951006⟩,
  ⟨3676813,3950966⟩,
  ⟨3676769,3950926⟩,
  ⟨3676725,3950886⟩,
  ⟨3676682,3950846⟩,
  ⟨3676638,3950806⟩,
  ⟨3676594,3950766⟩,
  ⟨3676551,3950726⟩,
  ⟨3676507,3950686⟩,
  ⟨3676463,3950646⟩,
  ⟨3676420,3950606⟩,
  ⟨3676376,3950566⟩,
  ⟨3676332,3950526⟩,
  ⟨3676289,3950486⟩,
  ⟨3676245,3950446⟩,
  ⟨3676201,3950406⟩,
  ⟨3676158,3950367⟩,
  ⟨3676114,3950327⟩,
  ⟨3676071,3950287⟩,
  ⟨3676027,3950247⟩,
  ⟨3675983,3950207⟩,
  ⟨3675940,3950167⟩,
  ⟨3675896,3950127⟩,
  ⟨3675852,3950087⟩,
  ⟨3675809,3950047⟩,
  ⟨3675765,3950007⟩,
  ⟨3675722,3949967⟩,
  ⟨3675678,3949927⟩,
  ⟨3675634,3949888⟩,
  ⟨3675591,3949848⟩
]

theorem screenA606900Block11968_12000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11968 screenA606900Boundary12000 screenA606900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11968 screenA606900Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12000_12032 : List CellEndpoint := [
  ⟨3675547,3949808⟩,
  ⟨3675503,3949768⟩,
  ⟨3675460,3949728⟩,
  ⟨3675416,3949688⟩,
  ⟨3675373,3949648⟩,
  ⟨3675329,3949608⟩,
  ⟨3675285,3949568⟩,
  ⟨3675242,3949529⟩,
  ⟨3675198,3949489⟩,
  ⟨3675155,3949449⟩,
  ⟨3675111,3949409⟩,
  ⟨3675068,3949369⟩,
  ⟨3675024,3949329⟩,
  ⟨3674980,3949289⟩,
  ⟨3674937,3949250⟩,
  ⟨3674893,3949210⟩,
  ⟨3674850,3949170⟩,
  ⟨3674806,3949130⟩,
  ⟨3674763,3949090⟩,
  ⟨3674719,3949050⟩,
  ⟨3674675,3949010⟩,
  ⟨3674632,3948971⟩,
  ⟨3674588,3948931⟩,
  ⟨3674545,3948891⟩,
  ⟨3674501,3948851⟩,
  ⟨3674458,3948811⟩,
  ⟨3674414,3948772⟩,
  ⟨3674371,3948732⟩,
  ⟨3674327,3948692⟩,
  ⟨3674284,3948652⟩,
  ⟨3674240,3948612⟩,
  ⟨3674197,3948572⟩
]

theorem screenA606900Block12000_12032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12000 screenA606900Boundary12032 screenA606900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12000 screenA606900Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12032_12064 : List CellEndpoint := [
  ⟨3674153,3948533⟩,
  ⟨3674110,3948493⟩,
  ⟨3674066,3948453⟩,
  ⟨3674023,3948413⟩,
  ⟨3673979,3948374⟩,
  ⟨3673936,3948334⟩,
  ⟨3673892,3948294⟩,
  ⟨3673849,3948254⟩,
  ⟨3673805,3948214⟩,
  ⟨3673762,3948175⟩,
  ⟨3673718,3948135⟩,
  ⟨3673675,3948095⟩,
  ⟨3673631,3948055⟩,
  ⟨3673588,3948016⟩,
  ⟨3673544,3947976⟩,
  ⟨3673501,3947936⟩,
  ⟨3673457,3947896⟩,
  ⟨3673414,3947857⟩,
  ⟨3673370,3947817⟩,
  ⟨3673327,3947777⟩,
  ⟨3673283,3947737⟩,
  ⟨3673240,3947698⟩,
  ⟨3673197,3947658⟩,
  ⟨3673153,3947618⟩,
  ⟨3673110,3947578⟩,
  ⟨3673066,3947539⟩,
  ⟨3673023,3947499⟩,
  ⟨3672979,3947459⟩,
  ⟨3672936,3947419⟩,
  ⟨3672893,3947380⟩,
  ⟨3672849,3947340⟩,
  ⟨3672806,3947300⟩
]

theorem screenA606900Block12032_12064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12032 screenA606900Boundary12064 screenA606900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12032 screenA606900Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12064_12096 : List CellEndpoint := [
  ⟨3672762,3947261⟩,
  ⟨3672719,3947221⟩,
  ⟨3672675,3947181⟩,
  ⟨3672632,3947142⟩,
  ⟨3672589,3947102⟩,
  ⟨3672545,3947062⟩,
  ⟨3672502,3947022⟩,
  ⟨3672458,3946983⟩,
  ⟨3672415,3946943⟩,
  ⟨3672372,3946903⟩,
  ⟨3672328,3946864⟩,
  ⟨3672285,3946824⟩,
  ⟨3672242,3946784⟩,
  ⟨3672198,3946745⟩,
  ⟨3672155,3946705⟩,
  ⟨3672111,3946665⟩,
  ⟨3672068,3946626⟩,
  ⟨3672025,3946586⟩,
  ⟨3671981,3946546⟩,
  ⟨3671938,3946507⟩,
  ⟨3671895,3946467⟩,
  ⟨3671851,3946427⟩,
  ⟨3671808,3946388⟩,
  ⟨3671765,3946348⟩,
  ⟨3671721,3946309⟩,
  ⟨3671678,3946269⟩,
  ⟨3671635,3946229⟩,
  ⟨3671591,3946190⟩,
  ⟨3671548,3946150⟩,
  ⟨3671505,3946110⟩,
  ⟨3671461,3946071⟩,
  ⟨3671418,3946031⟩
]

theorem screenA606900Block12064_12096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12064 screenA606900Boundary12096 screenA606900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12064 screenA606900Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12096_12128 : List CellEndpoint := [
  ⟨3671375,3945992⟩,
  ⟨3671331,3945952⟩,
  ⟨3671288,3945912⟩,
  ⟨3671245,3945873⟩,
  ⟨3671201,3945833⟩,
  ⟨3671158,3945794⟩,
  ⟨3671115,3945754⟩,
  ⟨3671071,3945714⟩,
  ⟨3671028,3945675⟩,
  ⟨3670985,3945635⟩,
  ⟨3670941,3945596⟩,
  ⟨3670898,3945556⟩,
  ⟨3670855,3945516⟩,
  ⟨3670812,3945477⟩,
  ⟨3670768,3945437⟩,
  ⟨3670725,3945398⟩,
  ⟨3670682,3945358⟩,
  ⟨3670638,3945319⟩,
  ⟨3670595,3945279⟩,
  ⟨3670552,3945239⟩,
  ⟨3670509,3945200⟩,
  ⟨3670465,3945160⟩,
  ⟨3670422,3945121⟩,
  ⟨3670379,3945081⟩,
  ⟨3670335,3945042⟩,
  ⟨3670292,3945002⟩,
  ⟨3670249,3944963⟩,
  ⟨3670206,3944923⟩,
  ⟨3670162,3944884⟩,
  ⟨3670119,3944844⟩,
  ⟨3670076,3944805⟩,
  ⟨3670033,3944765⟩
]

theorem screenA606900Block12096_12128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12096 screenA606900Boundary12128 screenA606900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12096 screenA606900Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12128_12160 : List CellEndpoint := [
  ⟨3669989,3944725⟩,
  ⟨3669946,3944686⟩,
  ⟨3669903,3944646⟩,
  ⟨3669860,3944607⟩,
  ⟨3669817,3944567⟩,
  ⟨3669773,3944528⟩,
  ⟨3669730,3944488⟩,
  ⟨3669687,3944449⟩,
  ⟨3669644,3944409⟩,
  ⟨3669600,3944370⟩,
  ⟨3669557,3944330⟩,
  ⟨3669514,3944291⟩,
  ⟨3669471,3944251⟩,
  ⟨3669428,3944212⟩,
  ⟨3669384,3944173⟩,
  ⟨3669341,3944133⟩,
  ⟨3669298,3944094⟩,
  ⟨3669255,3944054⟩,
  ⟨3669212,3944015⟩,
  ⟨3669168,3943975⟩,
  ⟨3669125,3943936⟩,
  ⟨3669082,3943896⟩,
  ⟨3669039,3943857⟩,
  ⟨3668996,3943817⟩,
  ⟨3668953,3943778⟩,
  ⟨3668909,3943738⟩,
  ⟨3668866,3943699⟩,
  ⟨3668823,3943660⟩,
  ⟨3668780,3943620⟩,
  ⟨3668737,3943581⟩,
  ⟨3668694,3943541⟩,
  ⟨3668650,3943502⟩
]

theorem screenA606900Block12128_12160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12128 screenA606900Boundary12160 screenA606900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12128 screenA606900Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12160_12192 : List CellEndpoint := [
  ⟨3668607,3943462⟩,
  ⟨3668564,3943423⟩,
  ⟨3668521,3943384⟩,
  ⟨3668478,3943344⟩,
  ⟨3668435,3943305⟩,
  ⟨3668392,3943265⟩,
  ⟨3668349,3943226⟩,
  ⟨3668305,3943186⟩,
  ⟨3668262,3943147⟩,
  ⟨3668219,3943108⟩,
  ⟨3668176,3943068⟩,
  ⟨3668133,3943029⟩,
  ⟨3668090,3942989⟩,
  ⟨3668047,3942950⟩,
  ⟨3668004,3942911⟩,
  ⟨3667961,3942871⟩,
  ⟨3667917,3942832⟩,
  ⟨3667874,3942793⟩,
  ⟨3667831,3942753⟩,
  ⟨3667788,3942714⟩,
  ⟨3667745,3942674⟩,
  ⟨3667702,3942635⟩,
  ⟨3667659,3942596⟩,
  ⟨3667616,3942556⟩,
  ⟨3667573,3942517⟩,
  ⟨3667530,3942478⟩,
  ⟨3667487,3942438⟩,
  ⟨3667444,3942399⟩,
  ⟨3667400,3942360⟩,
  ⟨3667357,3942320⟩,
  ⟨3667314,3942281⟩,
  ⟨3667271,3942242⟩
]

theorem screenA606900Block12160_12192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12160 screenA606900Boundary12192 screenA606900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12160 screenA606900Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12192_12224 : List CellEndpoint := [
  ⟨3667228,3942202⟩,
  ⟨3667185,3942163⟩,
  ⟨3667142,3942124⟩,
  ⟨3667099,3942084⟩,
  ⟨3667056,3942045⟩,
  ⟨3667013,3942006⟩,
  ⟨3666970,3941966⟩,
  ⟨3666927,3941927⟩,
  ⟨3666884,3941888⟩,
  ⟨3666841,3941848⟩,
  ⟨3666798,3941809⟩,
  ⟨3666755,3941770⟩,
  ⟨3666712,3941730⟩,
  ⟨3666669,3941691⟩,
  ⟨3666626,3941652⟩,
  ⟨3666583,3941613⟩,
  ⟨3666540,3941573⟩,
  ⟨3666497,3941534⟩,
  ⟨3666454,3941495⟩,
  ⟨3666411,3941455⟩,
  ⟨3666368,3941416⟩,
  ⟨3666325,3941377⟩,
  ⟨3666282,3941338⟩,
  ⟨3666239,3941298⟩,
  ⟨3666196,3941259⟩,
  ⟨3666153,3941220⟩,
  ⟨3666110,3941181⟩,
  ⟨3666067,3941141⟩,
  ⟨3666024,3941102⟩,
  ⟨3665981,3941063⟩,
  ⟨3665938,3941024⟩,
  ⟨3665895,3940984⟩
]

theorem screenA606900Block12192_12224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12192 screenA606900Boundary12224 screenA606900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12192 screenA606900Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12224_12256 : List CellEndpoint := [
  ⟨3665852,3940945⟩,
  ⟨3665809,3940906⟩,
  ⟨3665766,3940867⟩,
  ⟨3665723,3940827⟩,
  ⟨3665680,3940788⟩,
  ⟨3665637,3940749⟩,
  ⟨3665594,3940710⟩,
  ⟨3665551,3940670⟩,
  ⟨3665508,3940631⟩,
  ⟨3665465,3940592⟩,
  ⟨3665423,3940553⟩,
  ⟨3665380,3940514⟩,
  ⟨3665337,3940474⟩,
  ⟨3665294,3940435⟩,
  ⟨3665251,3940396⟩,
  ⟨3665208,3940357⟩,
  ⟨3665165,3940318⟩,
  ⟨3665122,3940278⟩,
  ⟨3665079,3940239⟩,
  ⟨3665036,3940200⟩,
  ⟨3664993,3940161⟩,
  ⟨3664950,3940122⟩,
  ⟨3664907,3940082⟩,
  ⟨3664865,3940043⟩,
  ⟨3664822,3940004⟩,
  ⟨3664779,3939965⟩,
  ⟨3664736,3939926⟩,
  ⟨3664693,3939887⟩,
  ⟨3664650,3939847⟩,
  ⟨3664607,3939808⟩,
  ⟨3664564,3939769⟩,
  ⟨3664521,3939730⟩
]

theorem screenA606900Block12224_12256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12224 screenA606900Boundary12256 screenA606900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12224 screenA606900Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12256_12288 : List CellEndpoint := [
  ⟨3664479,3939691⟩,
  ⟨3664436,3939652⟩,
  ⟨3664393,3939612⟩,
  ⟨3664350,3939573⟩,
  ⟨3664307,3939534⟩,
  ⟨3664264,3939495⟩,
  ⟨3664221,3939456⟩,
  ⟨3664178,3939417⟩,
  ⟨3664136,3939378⟩,
  ⟨3664093,3939339⟩,
  ⟨3664050,3939299⟩,
  ⟨3664007,3939260⟩,
  ⟨3663964,3939221⟩,
  ⟨3663921,3939182⟩,
  ⟨3663878,3939143⟩,
  ⟨3663836,3939104⟩,
  ⟨3663793,3939065⟩,
  ⟨3663750,3939026⟩,
  ⟨3663707,3938986⟩,
  ⟨3663664,3938947⟩,
  ⟨3663621,3938908⟩,
  ⟨3663579,3938869⟩,
  ⟨3663536,3938830⟩,
  ⟨3663493,3938791⟩,
  ⟨3663450,3938752⟩,
  ⟨3663407,3938713⟩,
  ⟨3663365,3938674⟩,
  ⟨3663322,3938635⟩,
  ⟨3663279,3938596⟩,
  ⟨3663236,3938557⟩,
  ⟨3663193,3938518⟩,
  ⟨3663151,3938478⟩
]

theorem screenA606900Block12256_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12256 screenA606900Boundary12288 screenA606900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12256 screenA606900Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11776_11840 : List CellEndpoint := screenA606900Rows11776_11808++screenA606900Rows11808_11840
theorem screenA606900Block11776_11840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11776 screenA606900Boundary11840 screenA606900Rows11776_11840 :=
  screenA606900Block11776_11808.append screenA606900Block11808_11840

def screenA606900Rows11840_11904 : List CellEndpoint := screenA606900Rows11840_11872++screenA606900Rows11872_11904
theorem screenA606900Block11840_11904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11840 screenA606900Boundary11904 screenA606900Rows11840_11904 :=
  screenA606900Block11840_11872.append screenA606900Block11872_11904

def screenA606900Rows11776_11904 : List CellEndpoint := screenA606900Rows11776_11840++screenA606900Rows11840_11904
theorem screenA606900Block11776_11904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11776 screenA606900Boundary11904 screenA606900Rows11776_11904 :=
  screenA606900Block11776_11840.append screenA606900Block11840_11904

def screenA606900Rows11904_11968 : List CellEndpoint := screenA606900Rows11904_11936++screenA606900Rows11936_11968
theorem screenA606900Block11904_11968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11904 screenA606900Boundary11968 screenA606900Rows11904_11968 :=
  screenA606900Block11904_11936.append screenA606900Block11936_11968

def screenA606900Rows11968_12032 : List CellEndpoint := screenA606900Rows11968_12000++screenA606900Rows12000_12032
theorem screenA606900Block11968_12032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11968 screenA606900Boundary12032 screenA606900Rows11968_12032 :=
  screenA606900Block11968_12000.append screenA606900Block12000_12032

def screenA606900Rows11904_12032 : List CellEndpoint := screenA606900Rows11904_11968++screenA606900Rows11968_12032
theorem screenA606900Block11904_12032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11904 screenA606900Boundary12032 screenA606900Rows11904_12032 :=
  screenA606900Block11904_11968.append screenA606900Block11968_12032

def screenA606900Rows11776_12032 : List CellEndpoint := screenA606900Rows11776_11904++screenA606900Rows11904_12032
theorem screenA606900Block11776_12032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11776 screenA606900Boundary12032 screenA606900Rows11776_12032 :=
  screenA606900Block11776_11904.append screenA606900Block11904_12032

def screenA606900Rows12032_12096 : List CellEndpoint := screenA606900Rows12032_12064++screenA606900Rows12064_12096
theorem screenA606900Block12032_12096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12032 screenA606900Boundary12096 screenA606900Rows12032_12096 :=
  screenA606900Block12032_12064.append screenA606900Block12064_12096

def screenA606900Rows12096_12160 : List CellEndpoint := screenA606900Rows12096_12128++screenA606900Rows12128_12160
theorem screenA606900Block12096_12160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12096 screenA606900Boundary12160 screenA606900Rows12096_12160 :=
  screenA606900Block12096_12128.append screenA606900Block12128_12160

def screenA606900Rows12032_12160 : List CellEndpoint := screenA606900Rows12032_12096++screenA606900Rows12096_12160
theorem screenA606900Block12032_12160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12032 screenA606900Boundary12160 screenA606900Rows12032_12160 :=
  screenA606900Block12032_12096.append screenA606900Block12096_12160

def screenA606900Rows12160_12224 : List CellEndpoint := screenA606900Rows12160_12192++screenA606900Rows12192_12224
theorem screenA606900Block12160_12224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12160 screenA606900Boundary12224 screenA606900Rows12160_12224 :=
  screenA606900Block12160_12192.append screenA606900Block12192_12224

def screenA606900Rows12224_12288 : List CellEndpoint := screenA606900Rows12224_12256++screenA606900Rows12256_12288
theorem screenA606900Block12224_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12224 screenA606900Boundary12288 screenA606900Rows12224_12288 :=
  screenA606900Block12224_12256.append screenA606900Block12256_12288

def screenA606900Rows12160_12288 : List CellEndpoint := screenA606900Rows12160_12224++screenA606900Rows12224_12288
theorem screenA606900Block12160_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12160 screenA606900Boundary12288 screenA606900Rows12160_12288 :=
  screenA606900Block12160_12224.append screenA606900Block12224_12288

def screenA606900Rows12032_12288 : List CellEndpoint := screenA606900Rows12032_12160++screenA606900Rows12160_12288
theorem screenA606900Block12032_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12032 screenA606900Boundary12288 screenA606900Rows12032_12288 :=
  screenA606900Block12032_12160.append screenA606900Block12160_12288

def screenA606900Rows11776_12288 : List CellEndpoint := screenA606900Rows11776_12032++screenA606900Rows12032_12288
theorem screenA606900Block11776_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11776 screenA606900Boundary12288 screenA606900Rows11776_12288 :=
  screenA606900Block11776_12032.append screenA606900Block12032_12288

end V8.RealModel.ScreenGrid
