import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows04608_04640 : List CellEndpoint := [
  ⟨3960480,4215509⟩,
  ⟨3960376,4215411⟩,
  ⟨3960272,4215313⟩,
  ⟨3960169,4215215⟩,
  ⟨3960065,4215117⟩,
  ⟨3959962,4215019⟩,
  ⟨3959858,4214922⟩,
  ⟨3959755,4214824⟩,
  ⟨3959651,4214726⟩,
  ⟨3959548,4214628⟩,
  ⟨3959444,4214530⟩,
  ⟨3959341,4214433⟩,
  ⟨3959238,4214335⟩,
  ⟨3959134,4214237⟩,
  ⟨3959031,4214140⟩,
  ⟨3958928,4214042⟩,
  ⟨3958824,4213944⟩,
  ⟨3958721,4213847⟩,
  ⟨3958618,4213749⟩,
  ⟨3958514,4213651⟩,
  ⟨3958411,4213554⟩,
  ⟨3958308,4213456⟩,
  ⟨3958205,4213359⟩,
  ⟨3958102,4213261⟩,
  ⟨3957998,4213164⟩,
  ⟨3957895,4213066⟩,
  ⟨3957792,4212969⟩,
  ⟨3957689,4212871⟩,
  ⟨3957586,4212774⟩,
  ⟨3957483,4212677⟩,
  ⟨3957380,4212579⟩,
  ⟨3957277,4212482⟩
]

theorem screenA294200Block04608_04640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04608 screenA294200Boundary04640 screenA294200Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4608 screenA294200Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04640_04672 : List CellEndpoint := [
  ⟨3957174,4212384⟩,
  ⟨3957071,4212287⟩,
  ⟨3956968,4212190⟩,
  ⟨3956865,4212093⟩,
  ⟨3956762,4211995⟩,
  ⟨3956659,4211898⟩,
  ⟨3956556,4211801⟩,
  ⟨3956454,4211704⟩,
  ⟨3956351,4211606⟩,
  ⟨3956248,4211509⟩,
  ⟨3956145,4211412⟩,
  ⟨3956042,4211315⟩,
  ⟨3955940,4211218⟩,
  ⟨3955837,4211121⟩,
  ⟨3955734,4211024⟩,
  ⟨3955631,4210927⟩,
  ⟨3955529,4210830⟩,
  ⟨3955426,4210733⟩,
  ⟨3955323,4210636⟩,
  ⟨3955221,4210539⟩,
  ⟨3955118,4210442⟩,
  ⟨3955016,4210345⟩,
  ⟨3954913,4210248⟩,
  ⟨3954811,4210151⟩,
  ⟨3954708,4210054⟩,
  ⟨3954606,4209957⟩,
  ⟨3954503,4209860⟩,
  ⟨3954401,4209763⟩,
  ⟨3954298,4209667⟩,
  ⟨3954196,4209570⟩,
  ⟨3954093,4209473⟩,
  ⟨3953991,4209376⟩
]

theorem screenA294200Block04640_04672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04640 screenA294200Boundary04672 screenA294200Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4640 screenA294200Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04672_04704 : List CellEndpoint := [
  ⟨3953889,4209279⟩,
  ⟨3953786,4209183⟩,
  ⟨3953684,4209086⟩,
  ⟨3953582,4208989⟩,
  ⟨3953479,4208893⟩,
  ⟨3953377,4208796⟩,
  ⟨3953275,4208699⟩,
  ⟨3953173,4208603⟩,
  ⟨3953070,4208506⟩,
  ⟨3952968,4208410⟩,
  ⟨3952866,4208313⟩,
  ⟨3952764,4208217⟩,
  ⟨3952662,4208120⟩,
  ⟨3952560,4208024⟩,
  ⟨3952457,4207927⟩,
  ⟨3952355,4207831⟩,
  ⟨3952253,4207734⟩,
  ⟨3952151,4207638⟩,
  ⟨3952049,4207541⟩,
  ⟨3951947,4207445⟩,
  ⟨3951845,4207349⟩,
  ⟨3951743,4207252⟩,
  ⟨3951641,4207156⟩,
  ⟨3951539,4207060⟩,
  ⟨3951438,4206963⟩,
  ⟨3951336,4206867⟩,
  ⟨3951234,4206771⟩,
  ⟨3951132,4206675⟩,
  ⟨3951030,4206578⟩,
  ⟨3950928,4206482⟩,
  ⟨3950827,4206386⟩,
  ⟨3950725,4206290⟩
]

theorem screenA294200Block04672_04704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04672 screenA294200Boundary04704 screenA294200Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4672 screenA294200Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04704_04736 : List CellEndpoint := [
  ⟨3950623,4206194⟩,
  ⟨3950521,4206097⟩,
  ⟨3950420,4206001⟩,
  ⟨3950318,4205905⟩,
  ⟨3950216,4205809⟩,
  ⟨3950115,4205713⟩,
  ⟨3950013,4205617⟩,
  ⟨3949911,4205521⟩,
  ⟨3949810,4205425⟩,
  ⟨3949708,4205329⟩,
  ⟨3949607,4205233⟩,
  ⟨3949505,4205137⟩,
  ⟨3949404,4205041⟩,
  ⟨3949302,4204945⟩,
  ⟨3949201,4204849⟩,
  ⟨3949099,4204754⟩,
  ⟨3948998,4204658⟩,
  ⟨3948896,4204562⟩,
  ⟨3948795,4204466⟩,
  ⟨3948694,4204370⟩,
  ⟨3948592,4204275⟩,
  ⟨3948491,4204179⟩,
  ⟨3948390,4204083⟩,
  ⟨3948288,4203987⟩,
  ⟨3948187,4203892⟩,
  ⟨3948086,4203796⟩,
  ⟨3947984,4203700⟩,
  ⟨3947883,4203605⟩,
  ⟨3947782,4203509⟩,
  ⟨3947681,4203413⟩,
  ⟨3947580,4203318⟩,
  ⟨3947478,4203222⟩
]

theorem screenA294200Block04704_04736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04704 screenA294200Boundary04736 screenA294200Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4704 screenA294200Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04736_04768 : List CellEndpoint := [
  ⟨3947377,4203127⟩,
  ⟨3947276,4203031⟩,
  ⟨3947175,4202936⟩,
  ⟨3947074,4202840⟩,
  ⟨3946973,4202745⟩,
  ⟨3946872,4202649⟩,
  ⟨3946771,4202554⟩,
  ⟨3946670,4202458⟩,
  ⟨3946569,4202363⟩,
  ⟨3946468,4202267⟩,
  ⟨3946367,4202172⟩,
  ⟨3946266,4202077⟩,
  ⟨3946165,4201981⟩,
  ⟨3946064,4201886⟩,
  ⟨3945963,4201791⟩,
  ⟨3945863,4201695⟩,
  ⟨3945762,4201600⟩,
  ⟨3945661,4201505⟩,
  ⟨3945560,4201410⟩,
  ⟨3945459,4201314⟩,
  ⟨3945359,4201219⟩,
  ⟨3945258,4201124⟩,
  ⟨3945157,4201029⟩,
  ⟨3945056,4200934⟩,
  ⟨3944956,4200839⟩,
  ⟨3944855,4200744⟩,
  ⟨3944754,4200648⟩,
  ⟨3944654,4200553⟩,
  ⟨3944553,4200458⟩,
  ⟨3944453,4200363⟩,
  ⟨3944352,4200268⟩,
  ⟨3944252,4200173⟩
]

theorem screenA294200Block04736_04768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04736 screenA294200Boundary04768 screenA294200Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4736 screenA294200Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04768_04800 : List CellEndpoint := [
  ⟨3944151,4200078⟩,
  ⟨3944050,4199983⟩,
  ⟨3943950,4199888⟩,
  ⟨3943850,4199793⟩,
  ⟨3943749,4199699⟩,
  ⟨3943649,4199604⟩,
  ⟨3943548,4199509⟩,
  ⟨3943448,4199414⟩,
  ⟨3943347,4199319⟩,
  ⟨3943247,4199224⟩,
  ⟨3943147,4199129⟩,
  ⟨3943046,4199035⟩,
  ⟨3942946,4198940⟩,
  ⟨3942846,4198845⟩,
  ⟨3942746,4198750⟩,
  ⟨3942645,4198656⟩,
  ⟨3942545,4198561⟩,
  ⟨3942445,4198466⟩,
  ⟨3942345,4198372⟩,
  ⟨3942244,4198277⟩,
  ⟨3942144,4198182⟩,
  ⟨3942044,4198088⟩,
  ⟨3941944,4197993⟩,
  ⟨3941844,4197899⟩,
  ⟨3941744,4197804⟩,
  ⟨3941644,4197710⟩,
  ⟨3941544,4197615⟩,
  ⟨3941444,4197521⟩,
  ⟨3941344,4197426⟩,
  ⟨3941244,4197332⟩,
  ⟨3941144,4197237⟩,
  ⟨3941044,4197143⟩
]

theorem screenA294200Block04768_04800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04768 screenA294200Boundary04800 screenA294200Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4768 screenA294200Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04800_04832 : List CellEndpoint := [
  ⟨3940944,4197048⟩,
  ⟨3940844,4196954⟩,
  ⟨3940744,4196860⟩,
  ⟨3940644,4196765⟩,
  ⟨3940544,4196671⟩,
  ⟨3940445,4196577⟩,
  ⟨3940345,4196482⟩,
  ⟨3940245,4196388⟩,
  ⟨3940145,4196294⟩,
  ⟨3940045,4196199⟩,
  ⟨3939946,4196105⟩,
  ⟨3939846,4196011⟩,
  ⟨3939746,4195917⟩,
  ⟨3939646,4195823⟩,
  ⟨3939547,4195728⟩,
  ⟨3939447,4195634⟩,
  ⟨3939347,4195540⟩,
  ⟨3939248,4195446⟩,
  ⟨3939148,4195352⟩,
  ⟨3939049,4195258⟩,
  ⟨3938949,4195164⟩,
  ⟨3938850,4195070⟩,
  ⟨3938750,4194976⟩,
  ⟨3938651,4194882⟩,
  ⟨3938551,4194788⟩,
  ⟨3938452,4194694⟩,
  ⟨3938352,4194600⟩,
  ⟨3938253,4194506⟩,
  ⟨3938153,4194412⟩,
  ⟨3938054,4194318⟩,
  ⟨3937954,4194224⟩,
  ⟨3937855,4194130⟩
]

theorem screenA294200Block04800_04832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04800 screenA294200Boundary04832 screenA294200Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4800 screenA294200Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04832_04864 : List CellEndpoint := [
  ⟨3937756,4194037⟩,
  ⟨3937656,4193943⟩,
  ⟨3937557,4193849⟩,
  ⟨3937458,4193755⟩,
  ⟨3937359,4193661⟩,
  ⟨3937259,4193568⟩,
  ⟨3937160,4193474⟩,
  ⟨3937061,4193380⟩,
  ⟨3936962,4193286⟩,
  ⟨3936862,4193193⟩,
  ⟨3936763,4193099⟩,
  ⟨3936664,4193005⟩,
  ⟨3936565,4192912⟩,
  ⟨3936466,4192818⟩,
  ⟨3936367,4192725⟩,
  ⟨3936268,4192631⟩,
  ⟨3936169,4192537⟩,
  ⟨3936070,4192444⟩,
  ⟨3935971,4192350⟩,
  ⟨3935872,4192257⟩,
  ⟨3935773,4192163⟩,
  ⟨3935674,4192070⟩,
  ⟨3935575,4191976⟩,
  ⟨3935476,4191883⟩,
  ⟨3935377,4191789⟩,
  ⟨3935278,4191696⟩,
  ⟨3935179,4191603⟩,
  ⟨3935080,4191509⟩,
  ⟨3934982,4191416⟩,
  ⟨3934883,4191323⟩,
  ⟨3934784,4191229⟩,
  ⟨3934685,4191136⟩
]

theorem screenA294200Block04832_04864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04832 screenA294200Boundary04864 screenA294200Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4832 screenA294200Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04864_04896 : List CellEndpoint := [
  ⟨3934586,4191043⟩,
  ⟨3934488,4190949⟩,
  ⟨3934389,4190856⟩,
  ⟨3934290,4190763⟩,
  ⟨3934191,4190670⟩,
  ⟨3934093,4190576⟩,
  ⟨3933994,4190483⟩,
  ⟨3933896,4190390⟩,
  ⟨3933797,4190297⟩,
  ⟨3933698,4190204⟩,
  ⟨3933600,4190111⟩,
  ⟨3933501,4190018⟩,
  ⟨3933403,4189925⟩,
  ⟨3933304,4189831⟩,
  ⟨3933206,4189738⟩,
  ⟨3933107,4189645⟩,
  ⟨3933009,4189552⟩,
  ⟨3932910,4189459⟩,
  ⟨3932812,4189366⟩,
  ⟨3932713,4189273⟩,
  ⟨3932615,4189181⟩,
  ⟨3932516,4189088⟩,
  ⟨3932418,4188995⟩,
  ⟨3932320,4188902⟩,
  ⟨3932221,4188809⟩,
  ⟨3932123,4188716⟩,
  ⟨3932025,4188623⟩,
  ⟨3931927,4188530⟩,
  ⟨3931828,4188438⟩,
  ⟨3931730,4188345⟩,
  ⟨3931632,4188252⟩,
  ⟨3931534,4188159⟩
]

theorem screenA294200Block04864_04896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04864 screenA294200Boundary04896 screenA294200Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4864 screenA294200Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04896_04928 : List CellEndpoint := [
  ⟨3931435,4188067⟩,
  ⟨3931337,4187974⟩,
  ⟨3931239,4187881⟩,
  ⟨3931141,4187788⟩,
  ⟨3931043,4187696⟩,
  ⟨3930945,4187603⟩,
  ⟨3930847,4187510⟩,
  ⟨3930749,4187418⟩,
  ⟨3930651,4187325⟩,
  ⟨3930553,4187233⟩,
  ⟨3930454,4187140⟩,
  ⟨3930357,4187048⟩,
  ⟨3930259,4186955⟩,
  ⟨3930161,4186862⟩,
  ⟨3930063,4186770⟩,
  ⟨3929965,4186677⟩,
  ⟨3929867,4186585⟩,
  ⟨3929769,4186493⟩,
  ⟨3929671,4186400⟩,
  ⟨3929573,4186308⟩,
  ⟨3929475,4186215⟩,
  ⟨3929378,4186123⟩,
  ⟨3929280,4186031⟩,
  ⟨3929182,4185938⟩,
  ⟨3929084,4185846⟩,
  ⟨3928986,4185754⟩,
  ⟨3928889,4185661⟩,
  ⟨3928791,4185569⟩,
  ⟨3928693,4185477⟩,
  ⟨3928596,4185384⟩,
  ⟨3928498,4185292⟩,
  ⟨3928400,4185200⟩
]

theorem screenA294200Block04896_04928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04896 screenA294200Boundary04928 screenA294200Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4896 screenA294200Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04928_04960 : List CellEndpoint := [
  ⟨3928303,4185108⟩,
  ⟨3928205,4185016⟩,
  ⟨3928108,4184923⟩,
  ⟨3928010,4184831⟩,
  ⟨3927912,4184739⟩,
  ⟨3927815,4184647⟩,
  ⟨3927717,4184555⟩,
  ⟨3927620,4184463⟩,
  ⟨3927522,4184371⟩,
  ⟨3927425,4184279⟩,
  ⟨3927327,4184187⟩,
  ⟨3927230,4184095⟩,
  ⟨3927133,4184003⟩,
  ⟨3927035,4183911⟩,
  ⟨3926938,4183819⟩,
  ⟨3926840,4183727⟩,
  ⟨3926743,4183635⟩,
  ⟨3926646,4183543⟩,
  ⟨3926549,4183451⟩,
  ⟨3926451,4183359⟩,
  ⟨3926354,4183267⟩,
  ⟨3926257,4183176⟩,
  ⟨3926159,4183084⟩,
  ⟨3926062,4182992⟩,
  ⟨3925965,4182900⟩,
  ⟨3925868,4182808⟩,
  ⟨3925771,4182717⟩,
  ⟨3925674,4182625⟩,
  ⟨3925576,4182533⟩,
  ⟨3925479,4182441⟩,
  ⟨3925382,4182350⟩,
  ⟨3925285,4182258⟩
]

theorem screenA294200Block04928_04960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04928 screenA294200Boundary04960 screenA294200Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4928 screenA294200Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04960_04992 : List CellEndpoint := [
  ⟨3925188,4182166⟩,
  ⟨3925091,4182075⟩,
  ⟨3924994,4181983⟩,
  ⟨3924897,4181892⟩,
  ⟨3924800,4181800⟩,
  ⟨3924703,4181708⟩,
  ⟨3924606,4181617⟩,
  ⟨3924509,4181525⟩,
  ⟨3924412,4181434⟩,
  ⟨3924315,4181342⟩,
  ⟨3924218,4181251⟩,
  ⟨3924122,4181159⟩,
  ⟨3924025,4181068⟩,
  ⟨3923928,4180976⟩,
  ⟨3923831,4180885⟩,
  ⟨3923734,4180794⟩,
  ⟨3923637,4180702⟩,
  ⟨3923541,4180611⟩,
  ⟨3923444,4180519⟩,
  ⟨3923347,4180428⟩,
  ⟨3923250,4180337⟩,
  ⟨3923154,4180245⟩,
  ⟨3923057,4180154⟩,
  ⟨3922960,4180063⟩,
  ⟨3922864,4179972⟩,
  ⟨3922767,4179880⟩,
  ⟨3922671,4179789⟩,
  ⟨3922574,4179698⟩,
  ⟨3922477,4179607⟩,
  ⟨3922381,4179516⟩,
  ⟨3922284,4179424⟩,
  ⟨3922188,4179333⟩
]

theorem screenA294200Block04960_04992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04960 screenA294200Boundary04992 screenA294200Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4960 screenA294200Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04992_05024 : List CellEndpoint := [
  ⟨3922091,4179242⟩,
  ⟨3921995,4179151⟩,
  ⟨3921898,4179060⟩,
  ⟨3921802,4178969⟩,
  ⟨3921705,4178878⟩,
  ⟨3921609,4178787⟩,
  ⟨3921513,4178696⟩,
  ⟨3921416,4178605⟩,
  ⟨3921320,4178514⟩,
  ⟨3921223,4178423⟩,
  ⟨3921127,4178332⟩,
  ⟨3921031,4178241⟩,
  ⟨3920934,4178150⟩,
  ⟨3920838,4178059⟩,
  ⟨3920742,4177968⟩,
  ⟨3920646,4177877⟩,
  ⟨3920549,4177786⟩,
  ⟨3920453,4177695⟩,
  ⟨3920357,4177605⟩,
  ⟨3920261,4177514⟩,
  ⟨3920165,4177423⟩,
  ⟨3920068,4177332⟩,
  ⟨3919972,4177241⟩,
  ⟨3919876,4177151⟩,
  ⟨3919780,4177060⟩,
  ⟨3919684,4176969⟩,
  ⟨3919588,4176878⟩,
  ⟨3919492,4176788⟩,
  ⟨3919396,4176697⟩,
  ⟨3919300,4176606⟩,
  ⟨3919204,4176516⟩,
  ⟨3919108,4176425⟩
]

theorem screenA294200Block04992_05024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04992 screenA294200Boundary05024 screenA294200Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4992 screenA294200Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05024_05056 : List CellEndpoint := [
  ⟨3919012,4176335⟩,
  ⟨3918916,4176244⟩,
  ⟨3918820,4176153⟩,
  ⟨3918724,4176063⟩,
  ⟨3918628,4175972⟩,
  ⟨3918532,4175882⟩,
  ⟨3918436,4175791⟩,
  ⟨3918341,4175701⟩,
  ⟨3918245,4175610⟩,
  ⟨3918149,4175520⟩,
  ⟨3918053,4175429⟩,
  ⟨3917957,4175339⟩,
  ⟨3917862,4175249⟩,
  ⟨3917766,4175158⟩,
  ⟨3917670,4175068⟩,
  ⟨3917574,4174977⟩,
  ⟨3917479,4174887⟩,
  ⟨3917383,4174797⟩,
  ⟨3917287,4174706⟩,
  ⟨3917192,4174616⟩,
  ⟨3917096,4174526⟩,
  ⟨3917001,4174436⟩,
  ⟨3916905,4174345⟩,
  ⟨3916809,4174255⟩,
  ⟨3916714,4174165⟩,
  ⟨3916618,4174075⟩,
  ⟨3916523,4173984⟩,
  ⟨3916427,4173894⟩,
  ⟨3916332,4173804⟩,
  ⟨3916236,4173714⟩,
  ⟨3916141,4173624⟩,
  ⟨3916045,4173534⟩
]

theorem screenA294200Block05024_05056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05024 screenA294200Boundary05056 screenA294200Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5024 screenA294200Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05056_05088 : List CellEndpoint := [
  ⟨3915950,4173444⟩,
  ⟨3915855,4173354⟩,
  ⟨3915759,4173264⟩,
  ⟨3915664,4173174⟩,
  ⟨3915568,4173083⟩,
  ⟨3915473,4172993⟩,
  ⟨3915378,4172903⟩,
  ⟨3915283,4172813⟩,
  ⟨3915187,4172724⟩,
  ⟨3915092,4172634⟩,
  ⟨3914997,4172544⟩,
  ⟨3914901,4172454⟩,
  ⟨3914806,4172364⟩,
  ⟨3914711,4172274⟩,
  ⟨3914616,4172184⟩,
  ⟨3914521,4172094⟩,
  ⟨3914426,4172004⟩,
  ⟨3914330,4171915⟩,
  ⟨3914235,4171825⟩,
  ⟨3914140,4171735⟩,
  ⟨3914045,4171645⟩,
  ⟨3913950,4171555⟩,
  ⟨3913855,4171466⟩,
  ⟨3913760,4171376⟩,
  ⟨3913665,4171286⟩,
  ⟨3913570,4171197⟩,
  ⟨3913475,4171107⟩,
  ⟨3913380,4171017⟩,
  ⟨3913285,4170928⟩,
  ⟨3913190,4170838⟩,
  ⟨3913095,4170748⟩,
  ⟨3913000,4170659⟩
]

theorem screenA294200Block05056_05088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05056 screenA294200Boundary05088 screenA294200Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5056 screenA294200Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05088_05120 : List CellEndpoint := [
  ⟨3912905,4170569⟩,
  ⟨3912810,4170480⟩,
  ⟨3912716,4170390⟩,
  ⟨3912621,4170301⟩,
  ⟨3912526,4170211⟩,
  ⟨3912431,4170122⟩,
  ⟨3912336,4170032⟩,
  ⟨3912241,4169943⟩,
  ⟨3912147,4169853⟩,
  ⟨3912052,4169764⟩,
  ⟨3911957,4169674⟩,
  ⟨3911863,4169585⟩,
  ⟨3911768,4169496⟩,
  ⟨3911673,4169406⟩,
  ⟨3911579,4169317⟩,
  ⟨3911484,4169227⟩,
  ⟨3911389,4169138⟩,
  ⟨3911295,4169049⟩,
  ⟨3911200,4168960⟩,
  ⟨3911105,4168870⟩,
  ⟨3911011,4168781⟩,
  ⟨3910916,4168692⟩,
  ⟨3910822,4168602⟩,
  ⟨3910727,4168513⟩,
  ⟨3910633,4168424⟩,
  ⟨3910538,4168335⟩,
  ⟨3910444,4168246⟩,
  ⟨3910349,4168157⟩,
  ⟨3910255,4168067⟩,
  ⟨3910161,4167978⟩,
  ⟨3910066,4167889⟩,
  ⟨3909972,4167800⟩
]

theorem screenA294200Block05088_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05088 screenA294200Boundary05120 screenA294200Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5088 screenA294200Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04608_04672 : List CellEndpoint := screenA294200Rows04608_04640++screenA294200Rows04640_04672
theorem screenA294200Block04608_04672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04608 screenA294200Boundary04672 screenA294200Rows04608_04672 :=
  screenA294200Block04608_04640.append screenA294200Block04640_04672

def screenA294200Rows04672_04736 : List CellEndpoint := screenA294200Rows04672_04704++screenA294200Rows04704_04736
theorem screenA294200Block04672_04736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04672 screenA294200Boundary04736 screenA294200Rows04672_04736 :=
  screenA294200Block04672_04704.append screenA294200Block04704_04736

def screenA294200Rows04608_04736 : List CellEndpoint := screenA294200Rows04608_04672++screenA294200Rows04672_04736
theorem screenA294200Block04608_04736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04608 screenA294200Boundary04736 screenA294200Rows04608_04736 :=
  screenA294200Block04608_04672.append screenA294200Block04672_04736

def screenA294200Rows04736_04800 : List CellEndpoint := screenA294200Rows04736_04768++screenA294200Rows04768_04800
theorem screenA294200Block04736_04800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04736 screenA294200Boundary04800 screenA294200Rows04736_04800 :=
  screenA294200Block04736_04768.append screenA294200Block04768_04800

def screenA294200Rows04800_04864 : List CellEndpoint := screenA294200Rows04800_04832++screenA294200Rows04832_04864
theorem screenA294200Block04800_04864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04800 screenA294200Boundary04864 screenA294200Rows04800_04864 :=
  screenA294200Block04800_04832.append screenA294200Block04832_04864

def screenA294200Rows04736_04864 : List CellEndpoint := screenA294200Rows04736_04800++screenA294200Rows04800_04864
theorem screenA294200Block04736_04864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04736 screenA294200Boundary04864 screenA294200Rows04736_04864 :=
  screenA294200Block04736_04800.append screenA294200Block04800_04864

def screenA294200Rows04608_04864 : List CellEndpoint := screenA294200Rows04608_04736++screenA294200Rows04736_04864
theorem screenA294200Block04608_04864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04608 screenA294200Boundary04864 screenA294200Rows04608_04864 :=
  screenA294200Block04608_04736.append screenA294200Block04736_04864

def screenA294200Rows04864_04928 : List CellEndpoint := screenA294200Rows04864_04896++screenA294200Rows04896_04928
theorem screenA294200Block04864_04928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04864 screenA294200Boundary04928 screenA294200Rows04864_04928 :=
  screenA294200Block04864_04896.append screenA294200Block04896_04928

def screenA294200Rows04928_04992 : List CellEndpoint := screenA294200Rows04928_04960++screenA294200Rows04960_04992
theorem screenA294200Block04928_04992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04928 screenA294200Boundary04992 screenA294200Rows04928_04992 :=
  screenA294200Block04928_04960.append screenA294200Block04960_04992

def screenA294200Rows04864_04992 : List CellEndpoint := screenA294200Rows04864_04928++screenA294200Rows04928_04992
theorem screenA294200Block04864_04992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04864 screenA294200Boundary04992 screenA294200Rows04864_04992 :=
  screenA294200Block04864_04928.append screenA294200Block04928_04992

def screenA294200Rows04992_05056 : List CellEndpoint := screenA294200Rows04992_05024++screenA294200Rows05024_05056
theorem screenA294200Block04992_05056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04992 screenA294200Boundary05056 screenA294200Rows04992_05056 :=
  screenA294200Block04992_05024.append screenA294200Block05024_05056

def screenA294200Rows05056_05120 : List CellEndpoint := screenA294200Rows05056_05088++screenA294200Rows05088_05120
theorem screenA294200Block05056_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05056 screenA294200Boundary05120 screenA294200Rows05056_05120 :=
  screenA294200Block05056_05088.append screenA294200Block05088_05120

def screenA294200Rows04992_05120 : List CellEndpoint := screenA294200Rows04992_05056++screenA294200Rows05056_05120
theorem screenA294200Block04992_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04992 screenA294200Boundary05120 screenA294200Rows04992_05120 :=
  screenA294200Block04992_05056.append screenA294200Block05056_05120

def screenA294200Rows04864_05120 : List CellEndpoint := screenA294200Rows04864_04992++screenA294200Rows04992_05120
theorem screenA294200Block04864_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04864 screenA294200Boundary05120 screenA294200Rows04864_05120 :=
  screenA294200Block04864_04992.append screenA294200Block04992_05120

def screenA294200Rows04608_05120 : List CellEndpoint := screenA294200Rows04608_04864++screenA294200Rows04864_05120
theorem screenA294200Block04608_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04608 screenA294200Boundary05120 screenA294200Rows04608_05120 :=
  screenA294200Block04608_04864.append screenA294200Block04864_05120

end V8.RealModel.ScreenGrid
