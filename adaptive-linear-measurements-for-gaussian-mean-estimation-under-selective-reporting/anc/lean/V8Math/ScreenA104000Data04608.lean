import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows04608_04640 : List CellEndpoint := [
  ⟨3690901,3961626⟩,
  ⟨3690790,3961522⟩,
  ⟨3690680,3961419⟩,
  ⟨3690569,3961315⟩,
  ⟨3690459,3961212⟩,
  ⟨3690349,3961108⟩,
  ⟨3690238,3961005⟩,
  ⟨3690128,3960901⟩,
  ⟨3690018,3960798⟩,
  ⟨3689908,3960694⟩,
  ⟨3689797,3960591⟩,
  ⟨3689687,3960488⟩,
  ⟨3689577,3960384⟩,
  ⟨3689467,3960281⟩,
  ⟨3689357,3960177⟩,
  ⟨3689246,3960074⟩,
  ⟨3689136,3959971⟩,
  ⟨3689026,3959868⟩,
  ⟨3688916,3959764⟩,
  ⟨3688806,3959661⟩,
  ⟨3688696,3959558⟩,
  ⟨3688586,3959455⟩,
  ⟨3688476,3959351⟩,
  ⟨3688366,3959248⟩,
  ⟨3688256,3959145⟩,
  ⟨3688146,3959042⟩,
  ⟨3688036,3958939⟩,
  ⟨3687927,3958836⟩,
  ⟨3687817,3958733⟩,
  ⟨3687707,3958630⟩,
  ⟨3687597,3958527⟩,
  ⟨3687487,3958424⟩
]

theorem screenA104000Block04608_04640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04608 screenA104000Boundary04640 screenA104000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4608 screenA104000Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04640_04672 : List CellEndpoint := [
  ⟨3687377,3958321⟩,
  ⟨3687268,3958218⟩,
  ⟨3687158,3958115⟩,
  ⟨3687048,3958012⟩,
  ⟨3686939,3957909⟩,
  ⟨3686829,3957806⟩,
  ⟨3686719,3957703⟩,
  ⟨3686610,3957600⟩,
  ⟨3686500,3957498⟩,
  ⟨3686390,3957395⟩,
  ⟨3686281,3957292⟩,
  ⟨3686171,3957189⟩,
  ⟨3686062,3957087⟩,
  ⟨3685952,3956984⟩,
  ⟨3685843,3956881⟩,
  ⟨3685733,3956778⟩,
  ⟨3685624,3956676⟩,
  ⟨3685514,3956573⟩,
  ⟨3685405,3956470⟩,
  ⟨3685296,3956368⟩,
  ⟨3685186,3956265⟩,
  ⟨3685077,3956163⟩,
  ⟨3684968,3956060⟩,
  ⟨3684858,3955958⟩,
  ⟨3684749,3955855⟩,
  ⟨3684640,3955753⟩,
  ⟨3684530,3955650⟩,
  ⟨3684421,3955548⟩,
  ⟨3684312,3955445⟩,
  ⟨3684203,3955343⟩,
  ⟨3684094,3955240⟩,
  ⟨3683985,3955138⟩
]

theorem screenA104000Block04640_04672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04640 screenA104000Boundary04672 screenA104000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4640 screenA104000Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04672_04704 : List CellEndpoint := [
  ⟨3683875,3955036⟩,
  ⟨3683766,3954933⟩,
  ⟨3683657,3954831⟩,
  ⟨3683548,3954729⟩,
  ⟨3683439,3954626⟩,
  ⟨3683330,3954524⟩,
  ⟨3683221,3954422⟩,
  ⟨3683112,3954320⟩,
  ⟨3683003,3954218⟩,
  ⟨3682894,3954115⟩,
  ⟨3682785,3954013⟩,
  ⟨3682676,3953911⟩,
  ⟨3682568,3953809⟩,
  ⟨3682459,3953707⟩,
  ⟨3682350,3953605⟩,
  ⟨3682241,3953503⟩,
  ⟨3682132,3953401⟩,
  ⟨3682024,3953299⟩,
  ⟨3681915,3953197⟩,
  ⟨3681806,3953095⟩,
  ⟨3681697,3952993⟩,
  ⟨3681589,3952891⟩,
  ⟨3681480,3952789⟩,
  ⟨3681371,3952687⟩,
  ⟨3681263,3952585⟩,
  ⟨3681154,3952483⟩,
  ⟨3681045,3952381⟩,
  ⟨3680937,3952279⟩,
  ⟨3680828,3952178⟩,
  ⟨3680720,3952076⟩,
  ⟨3680611,3951974⟩,
  ⟨3680503,3951872⟩
]

theorem screenA104000Block04672_04704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04672 screenA104000Boundary04704 screenA104000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4672 screenA104000Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04704_04736 : List CellEndpoint := [
  ⟨3680394,3951771⟩,
  ⟨3680286,3951669⟩,
  ⟨3680177,3951567⟩,
  ⟨3680069,3951466⟩,
  ⟨3679961,3951364⟩,
  ⟨3679852,3951262⟩,
  ⟨3679744,3951161⟩,
  ⟨3679636,3951059⟩,
  ⟨3679527,3950957⟩,
  ⟨3679419,3950856⟩,
  ⟨3679311,3950754⟩,
  ⟨3679202,3950653⟩,
  ⟨3679094,3950551⟩,
  ⟨3678986,3950450⟩,
  ⟨3678878,3950348⟩,
  ⟨3678770,3950247⟩,
  ⟨3678661,3950146⟩,
  ⟨3678553,3950044⟩,
  ⟨3678445,3949943⟩,
  ⟨3678337,3949841⟩,
  ⟨3678229,3949740⟩,
  ⟨3678121,3949639⟩,
  ⟨3678013,3949537⟩,
  ⟨3677905,3949436⟩,
  ⟨3677797,3949335⟩,
  ⟨3677689,3949234⟩,
  ⟨3677581,3949132⟩,
  ⟨3677473,3949031⟩,
  ⟨3677365,3948930⟩,
  ⟨3677257,3948829⟩,
  ⟨3677149,3948728⟩,
  ⟨3677042,3948626⟩
]

theorem screenA104000Block04704_04736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04704 screenA104000Boundary04736 screenA104000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4704 screenA104000Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04736_04768 : List CellEndpoint := [
  ⟨3676934,3948525⟩,
  ⟨3676826,3948424⟩,
  ⟨3676718,3948323⟩,
  ⟨3676610,3948222⟩,
  ⟨3676503,3948121⟩,
  ⟨3676395,3948020⟩,
  ⟨3676287,3947919⟩,
  ⟨3676179,3947818⟩,
  ⟨3676072,3947717⟩,
  ⟨3675964,3947616⟩,
  ⟨3675857,3947515⟩,
  ⟨3675749,3947414⟩,
  ⟨3675641,3947313⟩,
  ⟨3675534,3947212⟩,
  ⟨3675426,3947112⟩,
  ⟨3675319,3947011⟩,
  ⟨3675211,3946910⟩,
  ⟨3675104,3946809⟩,
  ⟨3674996,3946708⟩,
  ⟨3674889,3946608⟩,
  ⟨3674781,3946507⟩,
  ⟨3674674,3946406⟩,
  ⟨3674566,3946305⟩,
  ⟨3674459,3946205⟩,
  ⟨3674352,3946104⟩,
  ⟨3674244,3946003⟩,
  ⟨3674137,3945903⟩,
  ⟨3674030,3945802⟩,
  ⟨3673922,3945702⟩,
  ⟨3673815,3945601⟩,
  ⟨3673708,3945500⟩,
  ⟨3673601,3945400⟩
]

theorem screenA104000Block04736_04768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04736 screenA104000Boundary04768 screenA104000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4736 screenA104000Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04768_04800 : List CellEndpoint := [
  ⟨3673494,3945299⟩,
  ⟨3673386,3945199⟩,
  ⟨3673279,3945098⟩,
  ⟨3673172,3944998⟩,
  ⟨3673065,3944898⟩,
  ⟨3672958,3944797⟩,
  ⟨3672851,3944697⟩,
  ⟨3672744,3944596⟩,
  ⟨3672637,3944496⟩,
  ⟨3672530,3944396⟩,
  ⟨3672423,3944295⟩,
  ⟨3672316,3944195⟩,
  ⟨3672209,3944095⟩,
  ⟨3672102,3943994⟩,
  ⟨3671995,3943894⟩,
  ⟨3671888,3943794⟩,
  ⟨3671781,3943694⟩,
  ⟨3671674,3943594⟩,
  ⟨3671567,3943493⟩,
  ⟨3671460,3943393⟩,
  ⟨3671354,3943293⟩,
  ⟨3671247,3943193⟩,
  ⟨3671140,3943093⟩,
  ⟨3671033,3942993⟩,
  ⟨3670927,3942893⟩,
  ⟨3670820,3942793⟩,
  ⟨3670713,3942693⟩,
  ⟨3670607,3942593⟩,
  ⟨3670500,3942493⟩,
  ⟨3670393,3942393⟩,
  ⟨3670287,3942293⟩,
  ⟨3670180,3942193⟩
]

theorem screenA104000Block04768_04800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04768 screenA104000Boundary04800 screenA104000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4768 screenA104000Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04800_04832 : List CellEndpoint := [
  ⟨3670073,3942093⟩,
  ⟨3669967,3941993⟩,
  ⟨3669860,3941893⟩,
  ⟨3669754,3941793⟩,
  ⟨3669647,3941693⟩,
  ⟨3669541,3941593⟩,
  ⟨3669434,3941494⟩,
  ⟨3669328,3941394⟩,
  ⟨3669221,3941294⟩,
  ⟨3669115,3941194⟩,
  ⟨3669009,3941095⟩,
  ⟨3668902,3940995⟩,
  ⟨3668796,3940895⟩,
  ⟨3668690,3940796⟩,
  ⟨3668583,3940696⟩,
  ⟨3668477,3940596⟩,
  ⟨3668371,3940497⟩,
  ⟨3668265,3940397⟩,
  ⟨3668158,3940297⟩,
  ⟨3668052,3940198⟩,
  ⟨3667946,3940098⟩,
  ⟨3667840,3939999⟩,
  ⟨3667734,3939899⟩,
  ⟨3667627,3939800⟩,
  ⟨3667521,3939700⟩,
  ⟨3667415,3939601⟩,
  ⟨3667309,3939501⟩,
  ⟨3667203,3939402⟩,
  ⟨3667097,3939303⟩,
  ⟨3666991,3939203⟩,
  ⟨3666885,3939104⟩,
  ⟨3666779,3939004⟩
]

theorem screenA104000Block04800_04832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04800 screenA104000Boundary04832 screenA104000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4800 screenA104000Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04832_04864 : List CellEndpoint := [
  ⟨3666673,3938905⟩,
  ⟨3666567,3938806⟩,
  ⟨3666461,3938707⟩,
  ⟨3666355,3938607⟩,
  ⟨3666249,3938508⟩,
  ⟨3666143,3938409⟩,
  ⟨3666038,3938310⟩,
  ⟨3665932,3938210⟩,
  ⟨3665826,3938111⟩,
  ⟨3665720,3938012⟩,
  ⟨3665614,3937913⟩,
  ⟨3665509,3937814⟩,
  ⟨3665403,3937715⟩,
  ⟨3665297,3937615⟩,
  ⟨3665192,3937516⟩,
  ⟨3665086,3937417⟩,
  ⟨3664980,3937318⟩,
  ⟨3664875,3937219⟩,
  ⟨3664769,3937120⟩,
  ⟨3664663,3937021⟩,
  ⟨3664558,3936922⟩,
  ⟨3664452,3936823⟩,
  ⟨3664347,3936724⟩,
  ⟨3664241,3936626⟩,
  ⟨3664136,3936527⟩,
  ⟨3664030,3936428⟩,
  ⟨3663925,3936329⟩,
  ⟨3663819,3936230⟩,
  ⟨3663714,3936131⟩,
  ⟨3663608,3936032⟩,
  ⟨3663503,3935934⟩,
  ⟨3663398,3935835⟩
]

theorem screenA104000Block04832_04864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04832 screenA104000Boundary04864 screenA104000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4832 screenA104000Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04864_04896 : List CellEndpoint := [
  ⟨3663292,3935736⟩,
  ⟨3663187,3935637⟩,
  ⟨3663082,3935539⟩,
  ⟨3662976,3935440⟩,
  ⟨3662871,3935341⟩,
  ⟨3662766,3935243⟩,
  ⟨3662660,3935144⟩,
  ⟨3662555,3935045⟩,
  ⟨3662450,3934947⟩,
  ⟨3662345,3934848⟩,
  ⟨3662240,3934750⟩,
  ⟨3662135,3934651⟩,
  ⟨3662029,3934553⟩,
  ⟨3661924,3934454⟩,
  ⟨3661819,3934356⟩,
  ⟨3661714,3934257⟩,
  ⟨3661609,3934159⟩,
  ⟨3661504,3934060⟩,
  ⟨3661399,3933962⟩,
  ⟨3661294,3933863⟩,
  ⟨3661189,3933765⟩,
  ⟨3661084,3933667⟩,
  ⟨3660979,3933568⟩,
  ⟨3660874,3933470⟩,
  ⟨3660769,3933372⟩,
  ⟨3660664,3933273⟩,
  ⟨3660560,3933175⟩,
  ⟨3660455,3933077⟩,
  ⟨3660350,3932979⟩,
  ⟨3660245,3932880⟩,
  ⟨3660140,3932782⟩,
  ⟨3660035,3932684⟩
]

theorem screenA104000Block04864_04896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04864 screenA104000Boundary04896 screenA104000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4864 screenA104000Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04896_04928 : List CellEndpoint := [
  ⟨3659931,3932586⟩,
  ⟨3659826,3932488⟩,
  ⟨3659721,3932389⟩,
  ⟨3659617,3932291⟩,
  ⟨3659512,3932193⟩,
  ⟨3659407,3932095⟩,
  ⟨3659303,3931997⟩,
  ⟨3659198,3931899⟩,
  ⟨3659093,3931801⟩,
  ⟨3658989,3931703⟩,
  ⟨3658884,3931605⟩,
  ⟨3658780,3931507⟩,
  ⟨3658675,3931409⟩,
  ⟨3658571,3931311⟩,
  ⟨3658466,3931213⟩,
  ⟨3658362,3931115⟩,
  ⟨3658257,3931017⟩,
  ⟨3658153,3930920⟩,
  ⟨3658048,3930822⟩,
  ⟨3657944,3930724⟩,
  ⟨3657839,3930626⟩,
  ⟨3657735,3930528⟩,
  ⟨3657631,3930430⟩,
  ⟨3657526,3930333⟩,
  ⟨3657422,3930235⟩,
  ⟨3657318,3930137⟩,
  ⟨3657213,3930040⟩,
  ⟨3657109,3929942⟩,
  ⟨3657005,3929844⟩,
  ⟨3656901,3929747⟩,
  ⟨3656797,3929649⟩,
  ⟨3656692,3929551⟩
]

theorem screenA104000Block04896_04928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04896 screenA104000Boundary04928 screenA104000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4896 screenA104000Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04928_04960 : List CellEndpoint := [
  ⟨3656588,3929454⟩,
  ⟨3656484,3929356⟩,
  ⟨3656380,3929258⟩,
  ⟨3656276,3929161⟩,
  ⟨3656172,3929063⟩,
  ⟨3656068,3928966⟩,
  ⟨3655964,3928868⟩,
  ⟨3655860,3928771⟩,
  ⟨3655756,3928673⟩,
  ⟨3655652,3928576⟩,
  ⟨3655548,3928479⟩,
  ⟨3655444,3928381⟩,
  ⟨3655340,3928284⟩,
  ⟨3655236,3928186⟩,
  ⟨3655132,3928089⟩,
  ⟨3655028,3927992⟩,
  ⟨3654924,3927894⟩,
  ⟨3654820,3927797⟩,
  ⟨3654716,3927700⟩,
  ⟨3654613,3927602⟩,
  ⟨3654509,3927505⟩,
  ⟨3654405,3927408⟩,
  ⟨3654301,3927311⟩,
  ⟨3654197,3927214⟩,
  ⟨3654094,3927116⟩,
  ⟨3653990,3927019⟩,
  ⟨3653886,3926922⟩,
  ⟨3653783,3926825⟩,
  ⟨3653679,3926728⟩,
  ⟨3653575,3926631⟩,
  ⟨3653472,3926534⟩,
  ⟨3653368,3926437⟩
]

theorem screenA104000Block04928_04960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04928 screenA104000Boundary04960 screenA104000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4928 screenA104000Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04960_04992 : List CellEndpoint := [
  ⟨3653265,3926340⟩,
  ⟨3653161,3926243⟩,
  ⟨3653057,3926146⟩,
  ⟨3652954,3926049⟩,
  ⟨3652850,3925952⟩,
  ⟨3652747,3925855⟩,
  ⟨3652643,3925758⟩,
  ⟨3652540,3925661⟩,
  ⟨3652437,3925564⟩,
  ⟨3652333,3925467⟩,
  ⟨3652230,3925370⟩,
  ⟨3652126,3925273⟩,
  ⟨3652023,3925176⟩,
  ⟨3651920,3925080⟩,
  ⟨3651816,3924983⟩,
  ⟨3651713,3924886⟩,
  ⟨3651610,3924789⟩,
  ⟨3651506,3924692⟩,
  ⟨3651403,3924596⟩,
  ⟨3651300,3924499⟩,
  ⟨3651197,3924402⟩,
  ⟨3651094,3924306⟩,
  ⟨3650990,3924209⟩,
  ⟨3650887,3924112⟩,
  ⟨3650784,3924016⟩,
  ⟨3650681,3923919⟩,
  ⟨3650578,3923822⟩,
  ⟨3650475,3923726⟩,
  ⟨3650372,3923629⟩,
  ⟨3650269,3923533⟩,
  ⟨3650166,3923436⟩,
  ⟨3650062,3923340⟩
]

theorem screenA104000Block04960_04992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04960 screenA104000Boundary04992 screenA104000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4960 screenA104000Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04992_05024 : List CellEndpoint := [
  ⟨3649959,3923243⟩,
  ⟨3649856,3923147⟩,
  ⟨3649754,3923050⟩,
  ⟨3649651,3922954⟩,
  ⟨3649548,3922857⟩,
  ⟨3649445,3922761⟩,
  ⟨3649342,3922665⟩,
  ⟨3649239,3922568⟩,
  ⟨3649136,3922472⟩,
  ⟨3649033,3922376⟩,
  ⟨3648930,3922279⟩,
  ⟨3648828,3922183⟩,
  ⟨3648725,3922087⟩,
  ⟨3648622,3921990⟩,
  ⟨3648519,3921894⟩,
  ⟨3648417,3921798⟩,
  ⟨3648314,3921702⟩,
  ⟨3648211,3921606⟩,
  ⟨3648108,3921509⟩,
  ⟨3648006,3921413⟩,
  ⟨3647903,3921317⟩,
  ⟨3647800,3921221⟩,
  ⟨3647698,3921125⟩,
  ⟨3647595,3921029⟩,
  ⟨3647493,3920933⟩,
  ⟨3647390,3920837⟩,
  ⟨3647288,3920741⟩,
  ⟨3647185,3920644⟩,
  ⟨3647083,3920548⟩,
  ⟨3646980,3920452⟩,
  ⟨3646878,3920357⟩,
  ⟨3646775,3920261⟩
]

theorem screenA104000Block04992_05024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04992 screenA104000Boundary05024 screenA104000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4992 screenA104000Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05024_05056 : List CellEndpoint := [
  ⟨3646673,3920165⟩,
  ⟨3646570,3920069⟩,
  ⟨3646468,3919973⟩,
  ⟨3646365,3919877⟩,
  ⟨3646263,3919781⟩,
  ⟨3646161,3919685⟩,
  ⟨3646058,3919589⟩,
  ⟨3645956,3919493⟩,
  ⟨3645854,3919398⟩,
  ⟨3645752,3919302⟩,
  ⟨3645649,3919206⟩,
  ⟨3645547,3919110⟩,
  ⟨3645445,3919015⟩,
  ⟨3645343,3918919⟩,
  ⟨3645240,3918823⟩,
  ⟨3645138,3918727⟩,
  ⟨3645036,3918632⟩,
  ⟨3644934,3918536⟩,
  ⟨3644832,3918441⟩,
  ⟨3644730,3918345⟩,
  ⟨3644628,3918249⟩,
  ⟨3644526,3918154⟩,
  ⟨3644424,3918058⟩,
  ⟨3644322,3917963⟩,
  ⟨3644220,3917867⟩,
  ⟨3644118,3917772⟩,
  ⟨3644016,3917676⟩,
  ⟨3643914,3917581⟩,
  ⟨3643812,3917485⟩,
  ⟨3643710,3917390⟩,
  ⟨3643608,3917294⟩,
  ⟨3643506,3917199⟩
]

theorem screenA104000Block05024_05056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05024 screenA104000Boundary05056 screenA104000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5024 screenA104000Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05056_05088 : List CellEndpoint := [
  ⟨3643404,3917103⟩,
  ⟨3643302,3917008⟩,
  ⟨3643200,3916913⟩,
  ⟨3643099,3916817⟩,
  ⟨3642997,3916722⟩,
  ⟨3642895,3916627⟩,
  ⟨3642793,3916531⟩,
  ⟨3642692,3916436⟩,
  ⟨3642590,3916341⟩,
  ⟨3642488,3916245⟩,
  ⟨3642386,3916150⟩,
  ⟨3642285,3916055⟩,
  ⟨3642183,3915960⟩,
  ⟨3642081,3915865⟩,
  ⟨3641980,3915769⟩,
  ⟨3641878,3915674⟩,
  ⟨3641777,3915579⟩,
  ⟨3641675,3915484⟩,
  ⟨3641573,3915389⟩,
  ⟨3641472,3915294⟩,
  ⟨3641370,3915199⟩,
  ⟨3641269,3915104⟩,
  ⟨3641167,3915009⟩,
  ⟨3641066,3914914⟩,
  ⟨3640964,3914819⟩,
  ⟨3640863,3914724⟩,
  ⟨3640762,3914629⟩,
  ⟨3640660,3914534⟩,
  ⟨3640559,3914439⟩,
  ⟨3640457,3914344⟩,
  ⟨3640356,3914249⟩,
  ⟨3640255,3914154⟩
]

theorem screenA104000Block05056_05088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05056 screenA104000Boundary05088 screenA104000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5056 screenA104000Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05088_05120 : List CellEndpoint := [
  ⟨3640153,3914059⟩,
  ⟨3640052,3913964⟩,
  ⟨3639951,3913870⟩,
  ⟨3639850,3913775⟩,
  ⟨3639748,3913680⟩,
  ⟨3639647,3913585⟩,
  ⟨3639546,3913490⟩,
  ⟨3639445,3913396⟩,
  ⟨3639343,3913301⟩,
  ⟨3639242,3913206⟩,
  ⟨3639141,3913111⟩,
  ⟨3639040,3913017⟩,
  ⟨3638939,3912922⟩,
  ⟨3638838,3912827⟩,
  ⟨3638737,3912733⟩,
  ⟨3638636,3912638⟩,
  ⟨3638535,3912544⟩,
  ⟨3638434,3912449⟩,
  ⟨3638333,3912354⟩,
  ⟨3638232,3912260⟩,
  ⟨3638131,3912165⟩,
  ⟨3638030,3912071⟩,
  ⟨3637929,3911976⟩,
  ⟨3637828,3911882⟩,
  ⟨3637727,3911787⟩,
  ⟨3637626,3911693⟩,
  ⟨3637525,3911598⟩,
  ⟨3637424,3911504⟩,
  ⟨3637323,3911410⟩,
  ⟨3637223,3911315⟩,
  ⟨3637122,3911221⟩,
  ⟨3637021,3911126⟩
]

theorem screenA104000Block05088_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05088 screenA104000Boundary05120 screenA104000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5088 screenA104000Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04608_04672 : List CellEndpoint := screenA104000Rows04608_04640++screenA104000Rows04640_04672
theorem screenA104000Block04608_04672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04608 screenA104000Boundary04672 screenA104000Rows04608_04672 :=
  screenA104000Block04608_04640.append screenA104000Block04640_04672

def screenA104000Rows04672_04736 : List CellEndpoint := screenA104000Rows04672_04704++screenA104000Rows04704_04736
theorem screenA104000Block04672_04736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04672 screenA104000Boundary04736 screenA104000Rows04672_04736 :=
  screenA104000Block04672_04704.append screenA104000Block04704_04736

def screenA104000Rows04608_04736 : List CellEndpoint := screenA104000Rows04608_04672++screenA104000Rows04672_04736
theorem screenA104000Block04608_04736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04608 screenA104000Boundary04736 screenA104000Rows04608_04736 :=
  screenA104000Block04608_04672.append screenA104000Block04672_04736

def screenA104000Rows04736_04800 : List CellEndpoint := screenA104000Rows04736_04768++screenA104000Rows04768_04800
theorem screenA104000Block04736_04800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04736 screenA104000Boundary04800 screenA104000Rows04736_04800 :=
  screenA104000Block04736_04768.append screenA104000Block04768_04800

def screenA104000Rows04800_04864 : List CellEndpoint := screenA104000Rows04800_04832++screenA104000Rows04832_04864
theorem screenA104000Block04800_04864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04800 screenA104000Boundary04864 screenA104000Rows04800_04864 :=
  screenA104000Block04800_04832.append screenA104000Block04832_04864

def screenA104000Rows04736_04864 : List CellEndpoint := screenA104000Rows04736_04800++screenA104000Rows04800_04864
theorem screenA104000Block04736_04864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04736 screenA104000Boundary04864 screenA104000Rows04736_04864 :=
  screenA104000Block04736_04800.append screenA104000Block04800_04864

def screenA104000Rows04608_04864 : List CellEndpoint := screenA104000Rows04608_04736++screenA104000Rows04736_04864
theorem screenA104000Block04608_04864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04608 screenA104000Boundary04864 screenA104000Rows04608_04864 :=
  screenA104000Block04608_04736.append screenA104000Block04736_04864

def screenA104000Rows04864_04928 : List CellEndpoint := screenA104000Rows04864_04896++screenA104000Rows04896_04928
theorem screenA104000Block04864_04928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04864 screenA104000Boundary04928 screenA104000Rows04864_04928 :=
  screenA104000Block04864_04896.append screenA104000Block04896_04928

def screenA104000Rows04928_04992 : List CellEndpoint := screenA104000Rows04928_04960++screenA104000Rows04960_04992
theorem screenA104000Block04928_04992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04928 screenA104000Boundary04992 screenA104000Rows04928_04992 :=
  screenA104000Block04928_04960.append screenA104000Block04960_04992

def screenA104000Rows04864_04992 : List CellEndpoint := screenA104000Rows04864_04928++screenA104000Rows04928_04992
theorem screenA104000Block04864_04992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04864 screenA104000Boundary04992 screenA104000Rows04864_04992 :=
  screenA104000Block04864_04928.append screenA104000Block04928_04992

def screenA104000Rows04992_05056 : List CellEndpoint := screenA104000Rows04992_05024++screenA104000Rows05024_05056
theorem screenA104000Block04992_05056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04992 screenA104000Boundary05056 screenA104000Rows04992_05056 :=
  screenA104000Block04992_05024.append screenA104000Block05024_05056

def screenA104000Rows05056_05120 : List CellEndpoint := screenA104000Rows05056_05088++screenA104000Rows05088_05120
theorem screenA104000Block05056_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05056 screenA104000Boundary05120 screenA104000Rows05056_05120 :=
  screenA104000Block05056_05088.append screenA104000Block05088_05120

def screenA104000Rows04992_05120 : List CellEndpoint := screenA104000Rows04992_05056++screenA104000Rows05056_05120
theorem screenA104000Block04992_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04992 screenA104000Boundary05120 screenA104000Rows04992_05120 :=
  screenA104000Block04992_05056.append screenA104000Block05056_05120

def screenA104000Rows04864_05120 : List CellEndpoint := screenA104000Rows04864_04992++screenA104000Rows04992_05120
theorem screenA104000Block04864_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04864 screenA104000Boundary05120 screenA104000Rows04864_05120 :=
  screenA104000Block04864_04992.append screenA104000Block04992_05120

def screenA104000Rows04608_05120 : List CellEndpoint := screenA104000Rows04608_04864++screenA104000Rows04864_05120
theorem screenA104000Block04608_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04608 screenA104000Boundary05120 screenA104000Rows04608_05120 :=
  screenA104000Block04608_04864.append screenA104000Block04864_05120

end V8.RealModel.ScreenGrid
