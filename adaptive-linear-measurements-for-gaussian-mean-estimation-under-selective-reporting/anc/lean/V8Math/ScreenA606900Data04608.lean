import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows04608_04640 : List CellEndpoint := [
  ⟨4140764,4386232⟩,
  ⟨4140664,4386137⟩,
  ⟨4140565,4386043⟩,
  ⟨4140465,4385949⟩,
  ⟨4140366,4385854⟩,
  ⟨4140266,4385760⟩,
  ⟨4140167,4385666⟩,
  ⟨4140067,4385571⟩,
  ⟨4139968,4385477⟩,
  ⟨4139869,4385383⟩,
  ⟨4139769,4385288⟩,
  ⟨4139670,4385194⟩,
  ⟨4139571,4385100⟩,
  ⟨4139471,4385006⟩,
  ⟨4139372,4384911⟩,
  ⟨4139273,4384817⟩,
  ⟨4139174,4384723⟩,
  ⟨4139074,4384629⟩,
  ⟨4138975,4384535⟩,
  ⟨4138876,4384441⟩,
  ⟨4138777,4384347⟩,
  ⟨4138678,4384252⟩,
  ⟨4138579,4384158⟩,
  ⟨4138480,4384064⟩,
  ⟨4138380,4383970⟩,
  ⟨4138281,4383876⟩,
  ⟨4138182,4383782⟩,
  ⟨4138083,4383688⟩,
  ⟨4137984,4383594⟩,
  ⟨4137885,4383501⟩,
  ⟨4137786,4383407⟩,
  ⟨4137687,4383313⟩
]

theorem screenA606900Block04608_04640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04608 screenA606900Boundary04640 screenA606900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4608 screenA606900Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04640_04672 : List CellEndpoint := [
  ⟨4137589,4383219⟩,
  ⟨4137490,4383125⟩,
  ⟨4137391,4383031⟩,
  ⟨4137292,4382937⟩,
  ⟨4137193,4382844⟩,
  ⟨4137094,4382750⟩,
  ⟨4136995,4382656⟩,
  ⟨4136897,4382562⟩,
  ⟨4136798,4382469⟩,
  ⟨4136699,4382375⟩,
  ⟨4136600,4382281⟩,
  ⟨4136502,4382187⟩,
  ⟨4136403,4382094⟩,
  ⟨4136304,4382000⟩,
  ⟨4136206,4381907⟩,
  ⟨4136107,4381813⟩,
  ⟨4136008,4381719⟩,
  ⟨4135910,4381626⟩,
  ⟨4135811,4381532⟩,
  ⟨4135713,4381439⟩,
  ⟨4135614,4381345⟩,
  ⟨4135516,4381252⟩,
  ⟨4135417,4381158⟩,
  ⟨4135319,4381065⟩,
  ⟨4135220,4380971⟩,
  ⟨4135122,4380878⟩,
  ⟨4135023,4380785⟩,
  ⟨4134925,4380691⟩,
  ⟨4134826,4380598⟩,
  ⟨4134728,4380505⟩,
  ⟨4134630,4380411⟩,
  ⟨4134531,4380318⟩
]

theorem screenA606900Block04640_04672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04640 screenA606900Boundary04672 screenA606900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4640 screenA606900Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04672_04704 : List CellEndpoint := [
  ⟨4134433,4380225⟩,
  ⟨4134335,4380131⟩,
  ⟨4134237,4380038⟩,
  ⟨4134138,4379945⟩,
  ⟨4134040,4379852⟩,
  ⟨4133942,4379758⟩,
  ⟨4133844,4379665⟩,
  ⟨4133745,4379572⟩,
  ⟨4133647,4379479⟩,
  ⟨4133549,4379386⟩,
  ⟨4133451,4379293⟩,
  ⟨4133353,4379200⟩,
  ⟨4133255,4379107⟩,
  ⟨4133157,4379014⟩,
  ⟨4133059,4378920⟩,
  ⟨4132961,4378827⟩,
  ⟨4132863,4378734⟩,
  ⟨4132765,4378642⟩,
  ⟨4132667,4378549⟩,
  ⟨4132569,4378456⟩,
  ⟨4132471,4378363⟩,
  ⟨4132373,4378270⟩,
  ⟨4132275,4378177⟩,
  ⟨4132177,4378084⟩,
  ⟨4132079,4377991⟩,
  ⟨4131981,4377898⟩,
  ⟨4131884,4377805⟩,
  ⟨4131786,4377713⟩,
  ⟨4131688,4377620⟩,
  ⟨4131590,4377527⟩,
  ⟨4131492,4377434⟩,
  ⟨4131395,4377342⟩
]

theorem screenA606900Block04672_04704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04672 screenA606900Boundary04704 screenA606900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4672 screenA606900Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04704_04736 : List CellEndpoint := [
  ⟨4131297,4377249⟩,
  ⟨4131199,4377156⟩,
  ⟨4131102,4377064⟩,
  ⟨4131004,4376971⟩,
  ⟨4130906,4376878⟩,
  ⟨4130809,4376786⟩,
  ⟨4130711,4376693⟩,
  ⟨4130614,4376600⟩,
  ⟨4130516,4376508⟩,
  ⟨4130418,4376415⟩,
  ⟨4130321,4376323⟩,
  ⟨4130223,4376230⟩,
  ⟨4130126,4376138⟩,
  ⟨4130028,4376045⟩,
  ⟨4129931,4375953⟩,
  ⟨4129834,4375860⟩,
  ⟨4129736,4375768⟩,
  ⟨4129639,4375676⟩,
  ⟨4129541,4375583⟩,
  ⟨4129444,4375491⟩,
  ⟨4129347,4375399⟩,
  ⟨4129249,4375306⟩,
  ⟨4129152,4375214⟩,
  ⟨4129055,4375122⟩,
  ⟨4128958,4375029⟩,
  ⟨4128860,4374937⟩,
  ⟨4128763,4374845⟩,
  ⟨4128666,4374753⟩,
  ⟨4128569,4374660⟩,
  ⟨4128471,4374568⟩,
  ⟨4128374,4374476⟩,
  ⟨4128277,4374384⟩
]

theorem screenA606900Block04704_04736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04704 screenA606900Boundary04736 screenA606900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4704 screenA606900Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04736_04768 : List CellEndpoint := [
  ⟨4128180,4374292⟩,
  ⟨4128083,4374200⟩,
  ⟨4127986,4374107⟩,
  ⟨4127889,4374015⟩,
  ⟨4127792,4373923⟩,
  ⟨4127695,4373831⟩,
  ⟨4127598,4373739⟩,
  ⟨4127501,4373647⟩,
  ⟨4127404,4373555⟩,
  ⟨4127307,4373463⟩,
  ⟨4127210,4373371⟩,
  ⟨4127113,4373279⟩,
  ⟨4127016,4373187⟩,
  ⟨4126919,4373095⟩,
  ⟨4126822,4373004⟩,
  ⟨4126725,4372912⟩,
  ⟨4126629,4372820⟩,
  ⟨4126532,4372728⟩,
  ⟨4126435,4372636⟩,
  ⟨4126338,4372544⟩,
  ⟨4126242,4372453⟩,
  ⟨4126145,4372361⟩,
  ⟨4126048,4372269⟩,
  ⟨4125951,4372177⟩,
  ⟨4125855,4372086⟩,
  ⟨4125758,4371994⟩,
  ⟨4125661,4371902⟩,
  ⟨4125565,4371810⟩,
  ⟨4125468,4371719⟩,
  ⟨4125372,4371627⟩,
  ⟨4125275,4371536⟩,
  ⟨4125178,4371444⟩
]

theorem screenA606900Block04736_04768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04736 screenA606900Boundary04768 screenA606900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4736 screenA606900Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04768_04800 : List CellEndpoint := [
  ⟨4125082,4371352⟩,
  ⟨4124985,4371261⟩,
  ⟨4124889,4371169⟩,
  ⟨4124792,4371078⟩,
  ⟨4124696,4370986⟩,
  ⟨4124600,4370895⟩,
  ⟨4124503,4370803⟩,
  ⟨4124407,4370712⟩,
  ⟨4124310,4370620⟩,
  ⟨4124214,4370529⟩,
  ⟨4124118,4370438⟩,
  ⟨4124021,4370346⟩,
  ⟨4123925,4370255⟩,
  ⟨4123829,4370163⟩,
  ⟨4123732,4370072⟩,
  ⟨4123636,4369981⟩,
  ⟨4123540,4369890⟩,
  ⟨4123444,4369798⟩,
  ⟨4123347,4369707⟩,
  ⟨4123251,4369616⟩,
  ⟨4123155,4369524⟩,
  ⟨4123059,4369433⟩,
  ⟨4122963,4369342⟩,
  ⟨4122867,4369251⟩,
  ⟨4122771,4369160⟩,
  ⟨4122675,4369069⟩,
  ⟨4122578,4368977⟩,
  ⟨4122482,4368886⟩,
  ⟨4122386,4368795⟩,
  ⟨4122290,4368704⟩,
  ⟨4122194,4368613⟩,
  ⟨4122098,4368522⟩
]

theorem screenA606900Block04768_04800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04768 screenA606900Boundary04800 screenA606900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4768 screenA606900Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04800_04832 : List CellEndpoint := [
  ⟨4122002,4368431⟩,
  ⟨4121907,4368340⟩,
  ⟨4121811,4368249⟩,
  ⟨4121715,4368158⟩,
  ⟨4121619,4368067⟩,
  ⟨4121523,4367976⟩,
  ⟨4121427,4367885⟩,
  ⟨4121331,4367794⟩,
  ⟨4121235,4367703⟩,
  ⟨4121140,4367613⟩,
  ⟨4121044,4367522⟩,
  ⟨4120948,4367431⟩,
  ⟨4120852,4367340⟩,
  ⟨4120757,4367249⟩,
  ⟨4120661,4367159⟩,
  ⟨4120565,4367068⟩,
  ⟨4120470,4366977⟩,
  ⟨4120374,4366886⟩,
  ⟨4120278,4366796⟩,
  ⟨4120183,4366705⟩,
  ⟨4120087,4366614⟩,
  ⟨4119992,4366524⟩,
  ⟨4119896,4366433⟩,
  ⟨4119800,4366342⟩,
  ⟨4119705,4366252⟩,
  ⟨4119609,4366161⟩,
  ⟨4119514,4366070⟩,
  ⟨4119418,4365980⟩,
  ⟨4119323,4365889⟩,
  ⟨4119228,4365799⟩,
  ⟨4119132,4365708⟩,
  ⟨4119037,4365618⟩
]

theorem screenA606900Block04800_04832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04800 screenA606900Boundary04832 screenA606900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4800 screenA606900Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04832_04864 : List CellEndpoint := [
  ⟨4118941,4365527⟩,
  ⟨4118846,4365437⟩,
  ⟨4118751,4365346⟩,
  ⟨4118655,4365256⟩,
  ⟨4118560,4365166⟩,
  ⟨4118465,4365075⟩,
  ⟨4118369,4364985⟩,
  ⟨4118274,4364894⟩,
  ⟨4118179,4364804⟩,
  ⟨4118084,4364714⟩,
  ⟨4117988,4364624⟩,
  ⟨4117893,4364533⟩,
  ⟨4117798,4364443⟩,
  ⟨4117703,4364353⟩,
  ⟨4117608,4364262⟩,
  ⟨4117513,4364172⟩,
  ⟨4117418,4364082⟩,
  ⟨4117323,4363992⟩,
  ⟨4117227,4363902⟩,
  ⟨4117132,4363812⟩,
  ⟨4117037,4363721⟩,
  ⟨4116942,4363631⟩,
  ⟨4116847,4363541⟩,
  ⟨4116752,4363451⟩,
  ⟨4116657,4363361⟩,
  ⟨4116563,4363271⟩,
  ⟨4116468,4363181⟩,
  ⟨4116373,4363091⟩,
  ⟨4116278,4363001⟩,
  ⟨4116183,4362911⟩,
  ⟨4116088,4362821⟩,
  ⟨4115993,4362731⟩
]

theorem screenA606900Block04832_04864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04832 screenA606900Boundary04864 screenA606900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4832 screenA606900Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04864_04896 : List CellEndpoint := [
  ⟨4115898,4362641⟩,
  ⟨4115804,4362551⟩,
  ⟨4115709,4362461⟩,
  ⟨4115614,4362371⟩,
  ⟨4115519,4362281⟩,
  ⟨4115425,4362192⟩,
  ⟨4115330,4362102⟩,
  ⟨4115235,4362012⟩,
  ⟨4115140,4361922⟩,
  ⟨4115046,4361832⟩,
  ⟨4114951,4361743⟩,
  ⟨4114857,4361653⟩,
  ⟨4114762,4361563⟩,
  ⟨4114667,4361473⟩,
  ⟨4114573,4361384⟩,
  ⟨4114478,4361294⟩,
  ⟨4114384,4361204⟩,
  ⟨4114289,4361115⟩,
  ⟨4114195,4361025⟩,
  ⟨4114100,4360935⟩,
  ⟨4114006,4360846⟩,
  ⟨4113911,4360756⟩,
  ⟨4113817,4360667⟩,
  ⟨4113722,4360577⟩,
  ⟨4113628,4360488⟩,
  ⟨4113534,4360398⟩,
  ⟨4113439,4360309⟩,
  ⟨4113345,4360219⟩,
  ⟨4113251,4360130⟩,
  ⟨4113156,4360040⟩,
  ⟨4113062,4359951⟩,
  ⟨4112968,4359861⟩
]

theorem screenA606900Block04864_04896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04864 screenA606900Boundary04896 screenA606900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4864 screenA606900Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04896_04928 : List CellEndpoint := [
  ⟨4112873,4359772⟩,
  ⟨4112779,4359683⟩,
  ⟨4112685,4359593⟩,
  ⟨4112591,4359504⟩,
  ⟨4112496,4359415⟩,
  ⟨4112402,4359325⟩,
  ⟨4112308,4359236⟩,
  ⟨4112214,4359147⟩,
  ⟨4112120,4359057⟩,
  ⟨4112026,4358968⟩,
  ⟨4111932,4358879⟩,
  ⟨4111838,4358790⟩,
  ⟨4111744,4358700⟩,
  ⟨4111650,4358611⟩,
  ⟨4111555,4358522⟩,
  ⟨4111461,4358433⟩,
  ⟨4111367,4358344⟩,
  ⟨4111274,4358255⟩,
  ⟨4111180,4358166⟩,
  ⟨4111086,4358076⟩,
  ⟨4110992,4357987⟩,
  ⟨4110898,4357898⟩,
  ⟨4110804,4357809⟩,
  ⟨4110710,4357720⟩,
  ⟨4110616,4357631⟩,
  ⟨4110522,4357542⟩,
  ⟨4110429,4357453⟩,
  ⟨4110335,4357364⟩,
  ⟨4110241,4357275⟩,
  ⟨4110147,4357187⟩,
  ⟨4110053,4357098⟩,
  ⟨4109960,4357009⟩
]

theorem screenA606900Block04896_04928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04896 screenA606900Boundary04928 screenA606900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4896 screenA606900Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04928_04960 : List CellEndpoint := [
  ⟨4109866,4356920⟩,
  ⟨4109772,4356831⟩,
  ⟨4109679,4356742⟩,
  ⟨4109585,4356653⟩,
  ⟨4109491,4356565⟩,
  ⟨4109398,4356476⟩,
  ⟨4109304,4356387⟩,
  ⟨4109210,4356298⟩,
  ⟨4109117,4356209⟩,
  ⟨4109023,4356121⟩,
  ⟨4108930,4356032⟩,
  ⟨4108836,4355943⟩,
  ⟨4108743,4355855⟩,
  ⟨4108649,4355766⟩,
  ⟨4108556,4355677⟩,
  ⟨4108462,4355589⟩,
  ⟨4108369,4355500⟩,
  ⟨4108275,4355411⟩,
  ⟨4108182,4355323⟩,
  ⟨4108089,4355234⟩,
  ⟨4107995,4355146⟩,
  ⟨4107902,4355057⟩,
  ⟨4107809,4354969⟩,
  ⟨4107715,4354880⟩,
  ⟨4107622,4354792⟩,
  ⟨4107529,4354703⟩,
  ⟨4107435,4354615⟩,
  ⟨4107342,4354526⟩,
  ⟨4107249,4354438⟩,
  ⟨4107156,4354350⟩,
  ⟨4107062,4354261⟩,
  ⟨4106969,4354173⟩
]

theorem screenA606900Block04928_04960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04928 screenA606900Boundary04960 screenA606900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4928 screenA606900Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04960_04992 : List CellEndpoint := [
  ⟨4106876,4354084⟩,
  ⟨4106783,4353996⟩,
  ⟨4106690,4353908⟩,
  ⟨4106597,4353820⟩,
  ⟨4106504,4353731⟩,
  ⟨4106411,4353643⟩,
  ⟨4106317,4353555⟩,
  ⟨4106224,4353466⟩,
  ⟨4106131,4353378⟩,
  ⟨4106038,4353290⟩,
  ⟨4105945,4353202⟩,
  ⟨4105852,4353114⟩,
  ⟨4105759,4353026⟩,
  ⟨4105666,4352937⟩,
  ⟨4105573,4352849⟩,
  ⟨4105481,4352761⟩,
  ⟨4105388,4352673⟩,
  ⟨4105295,4352585⟩,
  ⟨4105202,4352497⟩,
  ⟨4105109,4352409⟩,
  ⟨4105016,4352321⟩,
  ⟨4104923,4352233⟩,
  ⟨4104831,4352145⟩,
  ⟨4104738,4352057⟩,
  ⟨4104645,4351969⟩,
  ⟨4104552,4351881⟩,
  ⟨4104460,4351793⟩,
  ⟨4104367,4351705⟩,
  ⟨4104274,4351617⟩,
  ⟨4104181,4351529⟩,
  ⟨4104089,4351441⟩,
  ⟨4103996,4351354⟩
]

theorem screenA606900Block04960_04992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04960 screenA606900Boundary04992 screenA606900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4960 screenA606900Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04992_05024 : List CellEndpoint := [
  ⟨4103903,4351266⟩,
  ⟨4103811,4351178⟩,
  ⟨4103718,4351090⟩,
  ⟨4103626,4351002⟩,
  ⟨4103533,4350914⟩,
  ⟨4103441,4350827⟩,
  ⟨4103348,4350739⟩,
  ⟨4103256,4350651⟩,
  ⟨4103163,4350564⟩,
  ⟨4103071,4350476⟩,
  ⟨4102978,4350388⟩,
  ⟨4102886,4350301⟩,
  ⟨4102793,4350213⟩,
  ⟨4102701,4350125⟩,
  ⟨4102608,4350038⟩,
  ⟨4102516,4349950⟩,
  ⟨4102424,4349862⟩,
  ⟨4102331,4349775⟩,
  ⟨4102239,4349687⟩,
  ⟨4102147,4349600⟩,
  ⟨4102054,4349512⟩,
  ⟨4101962,4349425⟩,
  ⟨4101870,4349337⟩,
  ⟨4101777,4349250⟩,
  ⟨4101685,4349162⟩,
  ⟨4101593,4349075⟩,
  ⟨4101501,4348987⟩,
  ⟨4101409,4348900⟩,
  ⟨4101316,4348813⟩,
  ⟨4101224,4348725⟩,
  ⟨4101132,4348638⟩,
  ⟨4101040,4348551⟩
]

theorem screenA606900Block04992_05024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04992 screenA606900Boundary05024 screenA606900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4992 screenA606900Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05024_05056 : List CellEndpoint := [
  ⟨4100948,4348463⟩,
  ⟨4100856,4348376⟩,
  ⟨4100764,4348289⟩,
  ⟨4100672,4348201⟩,
  ⟨4100580,4348114⟩,
  ⟨4100488,4348027⟩,
  ⟨4100396,4347940⟩,
  ⟨4100304,4347852⟩,
  ⟨4100212,4347765⟩,
  ⟨4100120,4347678⟩,
  ⟨4100028,4347591⟩,
  ⟨4099936,4347504⟩,
  ⟨4099844,4347417⟩,
  ⟨4099752,4347329⟩,
  ⟨4099660,4347242⟩,
  ⟨4099568,4347155⟩,
  ⟨4099476,4347068⟩,
  ⟨4099385,4346981⟩,
  ⟨4099293,4346894⟩,
  ⟨4099201,4346807⟩,
  ⟨4099109,4346720⟩,
  ⟨4099017,4346633⟩,
  ⟨4098926,4346546⟩,
  ⟨4098834,4346459⟩,
  ⟨4098742,4346372⟩,
  ⟨4098651,4346285⟩,
  ⟨4098559,4346198⟩,
  ⟨4098467,4346111⟩,
  ⟨4098376,4346024⟩,
  ⟨4098284,4345937⟩,
  ⟨4098192,4345851⟩,
  ⟨4098101,4345764⟩
]

theorem screenA606900Block05024_05056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05024 screenA606900Boundary05056 screenA606900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5024 screenA606900Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05056_05088 : List CellEndpoint := [
  ⟨4098009,4345677⟩,
  ⟨4097918,4345590⟩,
  ⟨4097826,4345503⟩,
  ⟨4097735,4345417⟩,
  ⟨4097643,4345330⟩,
  ⟨4097551,4345243⟩,
  ⟨4097460,4345156⟩,
  ⟨4097369,4345070⟩,
  ⟨4097277,4344983⟩,
  ⟨4097186,4344896⟩,
  ⟨4097094,4344810⟩,
  ⟨4097003,4344723⟩,
  ⟨4096911,4344636⟩,
  ⟨4096820,4344550⟩,
  ⟨4096729,4344463⟩,
  ⟨4096637,4344376⟩,
  ⟨4096546,4344290⟩,
  ⟨4096455,4344203⟩,
  ⟨4096363,4344117⟩,
  ⟨4096272,4344030⟩,
  ⟨4096181,4343944⟩,
  ⟨4096090,4343857⟩,
  ⟨4095998,4343771⟩,
  ⟨4095907,4343684⟩,
  ⟨4095816,4343598⟩,
  ⟨4095725,4343511⟩,
  ⟨4095634,4343425⟩,
  ⟨4095543,4343338⟩,
  ⟨4095451,4343252⟩,
  ⟨4095360,4343166⟩,
  ⟨4095269,4343079⟩,
  ⟨4095178,4342993⟩
]

theorem screenA606900Block05056_05088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05056 screenA606900Boundary05088 screenA606900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5056 screenA606900Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05088_05120 : List CellEndpoint := [
  ⟨4095087,4342907⟩,
  ⟨4094996,4342820⟩,
  ⟨4094905,4342734⟩,
  ⟨4094814,4342648⟩,
  ⟨4094723,4342561⟩,
  ⟨4094632,4342475⟩,
  ⟨4094541,4342389⟩,
  ⟨4094450,4342303⟩,
  ⟨4094359,4342217⟩,
  ⟨4094268,4342130⟩,
  ⟨4094177,4342044⟩,
  ⟨4094086,4341958⟩,
  ⟨4093995,4341872⟩,
  ⟨4093905,4341786⟩,
  ⟨4093814,4341700⟩,
  ⟨4093723,4341613⟩,
  ⟨4093632,4341527⟩,
  ⟨4093541,4341441⟩,
  ⟨4093451,4341355⟩,
  ⟨4093360,4341269⟩,
  ⟨4093269,4341183⟩,
  ⟨4093178,4341097⟩,
  ⟨4093088,4341011⟩,
  ⟨4092997,4340925⟩,
  ⟨4092906,4340839⟩,
  ⟨4092816,4340753⟩,
  ⟨4092725,4340667⟩,
  ⟨4092634,4340581⟩,
  ⟨4092544,4340496⟩,
  ⟨4092453,4340410⟩,
  ⟨4092362,4340324⟩,
  ⟨4092272,4340238⟩
]

theorem screenA606900Block05088_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05088 screenA606900Boundary05120 screenA606900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5088 screenA606900Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04608_04672 : List CellEndpoint := screenA606900Rows04608_04640++screenA606900Rows04640_04672
theorem screenA606900Block04608_04672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04608 screenA606900Boundary04672 screenA606900Rows04608_04672 :=
  screenA606900Block04608_04640.append screenA606900Block04640_04672

def screenA606900Rows04672_04736 : List CellEndpoint := screenA606900Rows04672_04704++screenA606900Rows04704_04736
theorem screenA606900Block04672_04736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04672 screenA606900Boundary04736 screenA606900Rows04672_04736 :=
  screenA606900Block04672_04704.append screenA606900Block04704_04736

def screenA606900Rows04608_04736 : List CellEndpoint := screenA606900Rows04608_04672++screenA606900Rows04672_04736
theorem screenA606900Block04608_04736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04608 screenA606900Boundary04736 screenA606900Rows04608_04736 :=
  screenA606900Block04608_04672.append screenA606900Block04672_04736

def screenA606900Rows04736_04800 : List CellEndpoint := screenA606900Rows04736_04768++screenA606900Rows04768_04800
theorem screenA606900Block04736_04800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04736 screenA606900Boundary04800 screenA606900Rows04736_04800 :=
  screenA606900Block04736_04768.append screenA606900Block04768_04800

def screenA606900Rows04800_04864 : List CellEndpoint := screenA606900Rows04800_04832++screenA606900Rows04832_04864
theorem screenA606900Block04800_04864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04800 screenA606900Boundary04864 screenA606900Rows04800_04864 :=
  screenA606900Block04800_04832.append screenA606900Block04832_04864

def screenA606900Rows04736_04864 : List CellEndpoint := screenA606900Rows04736_04800++screenA606900Rows04800_04864
theorem screenA606900Block04736_04864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04736 screenA606900Boundary04864 screenA606900Rows04736_04864 :=
  screenA606900Block04736_04800.append screenA606900Block04800_04864

def screenA606900Rows04608_04864 : List CellEndpoint := screenA606900Rows04608_04736++screenA606900Rows04736_04864
theorem screenA606900Block04608_04864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04608 screenA606900Boundary04864 screenA606900Rows04608_04864 :=
  screenA606900Block04608_04736.append screenA606900Block04736_04864

def screenA606900Rows04864_04928 : List CellEndpoint := screenA606900Rows04864_04896++screenA606900Rows04896_04928
theorem screenA606900Block04864_04928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04864 screenA606900Boundary04928 screenA606900Rows04864_04928 :=
  screenA606900Block04864_04896.append screenA606900Block04896_04928

def screenA606900Rows04928_04992 : List CellEndpoint := screenA606900Rows04928_04960++screenA606900Rows04960_04992
theorem screenA606900Block04928_04992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04928 screenA606900Boundary04992 screenA606900Rows04928_04992 :=
  screenA606900Block04928_04960.append screenA606900Block04960_04992

def screenA606900Rows04864_04992 : List CellEndpoint := screenA606900Rows04864_04928++screenA606900Rows04928_04992
theorem screenA606900Block04864_04992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04864 screenA606900Boundary04992 screenA606900Rows04864_04992 :=
  screenA606900Block04864_04928.append screenA606900Block04928_04992

def screenA606900Rows04992_05056 : List CellEndpoint := screenA606900Rows04992_05024++screenA606900Rows05024_05056
theorem screenA606900Block04992_05056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04992 screenA606900Boundary05056 screenA606900Rows04992_05056 :=
  screenA606900Block04992_05024.append screenA606900Block05024_05056

def screenA606900Rows05056_05120 : List CellEndpoint := screenA606900Rows05056_05088++screenA606900Rows05088_05120
theorem screenA606900Block05056_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05056 screenA606900Boundary05120 screenA606900Rows05056_05120 :=
  screenA606900Block05056_05088.append screenA606900Block05088_05120

def screenA606900Rows04992_05120 : List CellEndpoint := screenA606900Rows04992_05056++screenA606900Rows05056_05120
theorem screenA606900Block04992_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04992 screenA606900Boundary05120 screenA606900Rows04992_05120 :=
  screenA606900Block04992_05056.append screenA606900Block05056_05120

def screenA606900Rows04864_05120 : List CellEndpoint := screenA606900Rows04864_04992++screenA606900Rows04992_05120
theorem screenA606900Block04864_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04864 screenA606900Boundary05120 screenA606900Rows04864_05120 :=
  screenA606900Block04864_04992.append screenA606900Block04992_05120

def screenA606900Rows04608_05120 : List CellEndpoint := screenA606900Rows04608_04864++screenA606900Rows04864_05120
theorem screenA606900Block04608_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04608 screenA606900Boundary05120 screenA606900Rows04608_05120 :=
  screenA606900Block04608_04864.append screenA606900Block04864_05120

end V8.RealModel.ScreenGrid
