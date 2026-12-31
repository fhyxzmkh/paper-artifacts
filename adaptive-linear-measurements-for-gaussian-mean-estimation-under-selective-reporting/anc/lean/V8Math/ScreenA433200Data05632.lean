import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows05632_05664 : List CellEndpoint := [
  ⟨3964897,4219684⟩,
  ⟨3964812,4219604⟩,
  ⟨3964728,4219524⟩,
  ⟨3964643,4219444⟩,
  ⟨3964558,4219364⟩,
  ⟨3964474,4219284⟩,
  ⟨3964389,4219204⟩,
  ⟨3964304,4219124⟩,
  ⟨3964220,4219044⟩,
  ⟨3964135,4218964⟩,
  ⟨3964050,4218884⟩,
  ⟨3963966,4218805⟩,
  ⟨3963881,4218725⟩,
  ⟨3963797,4218645⟩,
  ⟨3963712,4218565⟩,
  ⟨3963628,4218485⟩,
  ⟨3963543,4218405⟩,
  ⟨3963459,4218325⟩,
  ⟨3963374,4218245⟩,
  ⟨3963290,4218166⟩,
  ⟨3963205,4218086⟩,
  ⟨3963121,4218006⟩,
  ⟨3963036,4217926⟩,
  ⟨3962952,4217846⟩,
  ⟨3962867,4217767⟩,
  ⟨3962783,4217687⟩,
  ⟨3962699,4217607⟩,
  ⟨3962614,4217527⟩,
  ⟨3962530,4217448⟩,
  ⟨3962445,4217368⟩,
  ⟨3962361,4217288⟩,
  ⟨3962277,4217209⟩
]

theorem screenA433200Block05632_05664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05632 screenA433200Boundary05664 screenA433200Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5632 screenA433200Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05664_05696 : List CellEndpoint := [
  ⟨3962192,4217129⟩,
  ⟨3962108,4217049⟩,
  ⟨3962024,4216970⟩,
  ⟨3961940,4216890⟩,
  ⟨3961855,4216811⟩,
  ⟨3961771,4216731⟩,
  ⟨3961687,4216651⟩,
  ⟨3961603,4216572⟩,
  ⟨3961518,4216492⟩,
  ⟨3961434,4216413⟩,
  ⟨3961350,4216333⟩,
  ⟨3961266,4216254⟩,
  ⟨3961182,4216174⟩,
  ⟨3961098,4216095⟩,
  ⟨3961013,4216015⟩,
  ⟨3960929,4215936⟩,
  ⟨3960845,4215856⟩,
  ⟨3960761,4215777⟩,
  ⟨3960677,4215697⟩,
  ⟨3960593,4215618⟩,
  ⟨3960509,4215538⟩,
  ⟨3960425,4215459⟩,
  ⟨3960341,4215380⟩,
  ⟨3960257,4215300⟩,
  ⟨3960173,4215221⟩,
  ⟨3960089,4215142⟩,
  ⟨3960005,4215062⟩,
  ⟨3959921,4214983⟩,
  ⟨3959837,4214904⟩,
  ⟨3959753,4214824⟩,
  ⟨3959669,4214745⟩,
  ⟨3959585,4214666⟩
]

theorem screenA433200Block05664_05696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05664 screenA433200Boundary05696 screenA433200Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5664 screenA433200Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05696_05728 : List CellEndpoint := [
  ⟨3959501,4214587⟩,
  ⟨3959417,4214507⟩,
  ⟨3959334,4214428⟩,
  ⟨3959250,4214349⟩,
  ⟨3959166,4214270⟩,
  ⟨3959082,4214190⟩,
  ⟨3958998,4214111⟩,
  ⟨3958914,4214032⟩,
  ⟨3958831,4213953⟩,
  ⟨3958747,4213874⟩,
  ⟨3958663,4213795⟩,
  ⟨3958579,4213716⟩,
  ⟨3958496,4213636⟩,
  ⟨3958412,4213557⟩,
  ⟨3958328,4213478⟩,
  ⟨3958244,4213399⟩,
  ⟨3958161,4213320⟩,
  ⟨3958077,4213241⟩,
  ⟨3957993,4213162⟩,
  ⟨3957910,4213083⟩,
  ⟨3957826,4213004⟩,
  ⟨3957743,4212925⟩,
  ⟨3957659,4212846⟩,
  ⟨3957575,4212767⟩,
  ⟨3957492,4212688⟩,
  ⟨3957408,4212609⟩,
  ⟨3957325,4212530⟩,
  ⟨3957241,4212451⟩,
  ⟨3957158,4212372⟩,
  ⟨3957074,4212294⟩,
  ⟨3956990,4212215⟩,
  ⟨3956907,4212136⟩
]

theorem screenA433200Block05696_05728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05696 screenA433200Boundary05728 screenA433200Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5696 screenA433200Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05728_05760 : List CellEndpoint := [
  ⟨3956824,4212057⟩,
  ⟨3956740,4211978⟩,
  ⟨3956657,4211899⟩,
  ⟨3956573,4211820⟩,
  ⟨3956490,4211742⟩,
  ⟨3956406,4211663⟩,
  ⟨3956323,4211584⟩,
  ⟨3956240,4211505⟩,
  ⟨3956156,4211427⟩,
  ⟨3956073,4211348⟩,
  ⟨3955989,4211269⟩,
  ⟨3955906,4211190⟩,
  ⟨3955823,4211112⟩,
  ⟨3955739,4211033⟩,
  ⟨3955656,4210954⟩,
  ⟨3955573,4210876⟩,
  ⟨3955490,4210797⟩,
  ⟨3955406,4210718⟩,
  ⟨3955323,4210640⟩,
  ⟨3955240,4210561⟩,
  ⟨3955157,4210482⟩,
  ⟨3955073,4210404⟩,
  ⟨3954990,4210325⟩,
  ⟨3954907,4210247⟩,
  ⟨3954824,4210168⟩,
  ⟨3954741,4210090⟩,
  ⟨3954658,4210011⟩,
  ⟨3954574,4209933⟩,
  ⟨3954491,4209854⟩,
  ⟨3954408,4209776⟩,
  ⟨3954325,4209697⟩,
  ⟨3954242,4209619⟩
]

theorem screenA433200Block05728_05760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05728 screenA433200Boundary05760 screenA433200Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5728 screenA433200Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05760_05792 : List CellEndpoint := [
  ⟨3954159,4209540⟩,
  ⟨3954076,4209462⟩,
  ⟨3953993,4209383⟩,
  ⟨3953910,4209305⟩,
  ⟨3953827,4209226⟩,
  ⟨3953744,4209148⟩,
  ⟨3953661,4209070⟩,
  ⟨3953578,4208991⟩,
  ⟨3953495,4208913⟩,
  ⟨3953412,4208834⟩,
  ⟨3953329,4208756⟩,
  ⟨3953246,4208678⟩,
  ⟨3953163,4208600⟩,
  ⟨3953080,4208521⟩,
  ⟨3952997,4208443⟩,
  ⟨3952914,4208365⟩,
  ⟨3952832,4208286⟩,
  ⟨3952749,4208208⟩,
  ⟨3952666,4208130⟩,
  ⟨3952583,4208052⟩,
  ⟨3952500,4207973⟩,
  ⟨3952417,4207895⟩,
  ⟨3952335,4207817⟩,
  ⟨3952252,4207739⟩,
  ⟨3952169,4207661⟩,
  ⟨3952086,4207583⟩,
  ⟨3952004,4207504⟩,
  ⟨3951921,4207426⟩,
  ⟨3951838,4207348⟩,
  ⟨3951756,4207270⟩,
  ⟨3951673,4207192⟩,
  ⟨3951590,4207114⟩
]

theorem screenA433200Block05760_05792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05760 screenA433200Boundary05792 screenA433200Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5760 screenA433200Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05792_05824 : List CellEndpoint := [
  ⟨3951508,4207036⟩,
  ⟨3951425,4206958⟩,
  ⟨3951342,4206880⟩,
  ⟨3951260,4206802⟩,
  ⟨3951177,4206724⟩,
  ⟨3951094,4206646⟩,
  ⟨3951012,4206568⟩,
  ⟨3950929,4206490⟩,
  ⟨3950847,4206412⟩,
  ⟨3950764,4206334⟩,
  ⟨3950682,4206256⟩,
  ⟨3950599,4206178⟩,
  ⟨3950517,4206100⟩,
  ⟨3950434,4206022⟩,
  ⟨3950352,4205944⟩,
  ⟨3950269,4205866⟩,
  ⟨3950187,4205788⟩,
  ⟨3950104,4205710⟩,
  ⟨3950022,4205633⟩,
  ⟨3949939,4205555⟩,
  ⟨3949857,4205477⟩,
  ⟨3949775,4205399⟩,
  ⟨3949692,4205321⟩,
  ⟨3949610,4205244⟩,
  ⟨3949527,4205166⟩,
  ⟨3949445,4205088⟩,
  ⟨3949363,4205010⟩,
  ⟨3949280,4204932⟩,
  ⟨3949198,4204855⟩,
  ⟨3949116,4204777⟩,
  ⟨3949034,4204699⟩,
  ⟨3948951,4204622⟩
]

theorem screenA433200Block05792_05824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05792 screenA433200Boundary05824 screenA433200Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5792 screenA433200Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05824_05856 : List CellEndpoint := [
  ⟨3948869,4204544⟩,
  ⟨3948787,4204466⟩,
  ⟨3948705,4204389⟩,
  ⟨3948622,4204311⟩,
  ⟨3948540,4204233⟩,
  ⟨3948458,4204156⟩,
  ⟨3948376,4204078⟩,
  ⟨3948294,4204001⟩,
  ⟨3948211,4203923⟩,
  ⟨3948129,4203845⟩,
  ⟨3948047,4203768⟩,
  ⟨3947965,4203690⟩,
  ⟨3947883,4203613⟩,
  ⟨3947801,4203535⟩,
  ⟨3947719,4203458⟩,
  ⟨3947637,4203380⟩,
  ⟨3947555,4203303⟩,
  ⟨3947472,4203225⟩,
  ⟨3947390,4203148⟩,
  ⟨3947308,4203070⟩,
  ⟨3947226,4202993⟩,
  ⟨3947144,4202915⟩,
  ⟨3947062,4202838⟩,
  ⟨3946980,4202761⟩,
  ⟨3946898,4202683⟩,
  ⟨3946817,4202606⟩,
  ⟨3946735,4202528⟩,
  ⟨3946653,4202451⟩,
  ⟨3946571,4202374⟩,
  ⟨3946489,4202296⟩,
  ⟨3946407,4202219⟩,
  ⟨3946325,4202142⟩
]

theorem screenA433200Block05824_05856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05824 screenA433200Boundary05856 screenA433200Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5824 screenA433200Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05856_05888 : List CellEndpoint := [
  ⟨3946243,4202064⟩,
  ⟨3946161,4201987⟩,
  ⟨3946080,4201910⟩,
  ⟨3945998,4201833⟩,
  ⟨3945916,4201755⟩,
  ⟨3945834,4201678⟩,
  ⟨3945752,4201601⟩,
  ⟨3945671,4201524⟩,
  ⟨3945589,4201446⟩,
  ⟨3945507,4201369⟩,
  ⟨3945425,4201292⟩,
  ⟨3945344,4201215⟩,
  ⟨3945262,4201138⟩,
  ⟨3945180,4201061⟩,
  ⟨3945098,4200983⟩,
  ⟨3945017,4200906⟩,
  ⟨3944935,4200829⟩,
  ⟨3944854,4200752⟩,
  ⟨3944772,4200675⟩,
  ⟨3944690,4200598⟩,
  ⟨3944609,4200521⟩,
  ⟨3944527,4200444⟩,
  ⟨3944445,4200367⟩,
  ⟨3944364,4200290⟩,
  ⟨3944282,4200213⟩,
  ⟨3944201,4200136⟩,
  ⟨3944119,4200059⟩,
  ⟨3944038,4199982⟩,
  ⟨3943956,4199905⟩,
  ⟨3943875,4199828⟩,
  ⟨3943793,4199751⟩,
  ⟨3943712,4199674⟩
]

theorem screenA433200Block05856_05888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05856 screenA433200Boundary05888 screenA433200Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5856 screenA433200Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05888_05920 : List CellEndpoint := [
  ⟨3943630,4199597⟩,
  ⟨3943549,4199520⟩,
  ⟨3943467,4199443⟩,
  ⟨3943386,4199366⟩,
  ⟨3943304,4199290⟩,
  ⟨3943223,4199213⟩,
  ⟨3943142,4199136⟩,
  ⟨3943060,4199059⟩,
  ⟨3942979,4198982⟩,
  ⟨3942898,4198905⟩,
  ⟨3942816,4198829⟩,
  ⟨3942735,4198752⟩,
  ⟨3942654,4198675⟩,
  ⟨3942572,4198598⟩,
  ⟨3942491,4198521⟩,
  ⟨3942410,4198445⟩,
  ⟨3942328,4198368⟩,
  ⟨3942247,4198291⟩,
  ⟨3942166,4198215⟩,
  ⟨3942085,4198138⟩,
  ⟨3942003,4198061⟩,
  ⟨3941922,4197984⟩,
  ⟨3941841,4197908⟩,
  ⟨3941760,4197831⟩,
  ⟨3941679,4197755⟩,
  ⟨3941598,4197678⟩,
  ⟨3941516,4197601⟩,
  ⟨3941435,4197525⟩,
  ⟨3941354,4197448⟩,
  ⟨3941273,4197372⟩,
  ⟨3941192,4197295⟩,
  ⟨3941111,4197218⟩
]

theorem screenA433200Block05888_05920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05888 screenA433200Boundary05920 screenA433200Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5888 screenA433200Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05920_05952 : List CellEndpoint := [
  ⟨3941030,4197142⟩,
  ⟨3940949,4197065⟩,
  ⟨3940868,4196989⟩,
  ⟨3940787,4196912⟩,
  ⟨3940706,4196836⟩,
  ⟨3940625,4196759⟩,
  ⟨3940544,4196683⟩,
  ⟨3940463,4196606⟩,
  ⟨3940382,4196530⟩,
  ⟨3940301,4196453⟩,
  ⟨3940220,4196377⟩,
  ⟨3940139,4196301⟩,
  ⟨3940058,4196224⟩,
  ⟨3939977,4196148⟩,
  ⟨3939896,4196071⟩,
  ⟨3939815,4195995⟩,
  ⟨3939734,4195919⟩,
  ⟨3939653,4195842⟩,
  ⟨3939572,4195766⟩,
  ⟨3939492,4195690⟩,
  ⟨3939411,4195613⟩,
  ⟨3939330,4195537⟩,
  ⟨3939249,4195461⟩,
  ⟨3939168,4195384⟩,
  ⟨3939087,4195308⟩,
  ⟨3939007,4195232⟩,
  ⟨3938926,4195156⟩,
  ⟨3938845,4195079⟩,
  ⟨3938764,4195003⟩,
  ⟨3938684,4194927⟩,
  ⟨3938603,4194851⟩,
  ⟨3938522,4194775⟩
]

theorem screenA433200Block05920_05952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05920 screenA433200Boundary05952 screenA433200Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5920 screenA433200Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05952_05984 : List CellEndpoint := [
  ⟨3938442,4194699⟩,
  ⟨3938361,4194622⟩,
  ⟨3938280,4194546⟩,
  ⟨3938200,4194470⟩,
  ⟨3938119,4194394⟩,
  ⟨3938038,4194318⟩,
  ⟨3937958,4194242⟩,
  ⟨3937877,4194166⟩,
  ⟨3937796,4194090⟩,
  ⟨3937716,4194013⟩,
  ⟨3937635,4193937⟩,
  ⟨3937555,4193861⟩,
  ⟨3937474,4193785⟩,
  ⟨3937394,4193709⟩,
  ⟨3937313,4193633⟩,
  ⟨3937233,4193557⟩,
  ⟨3937152,4193481⟩,
  ⟨3937072,4193405⟩,
  ⟨3936991,4193329⟩,
  ⟨3936911,4193253⟩,
  ⟨3936830,4193177⟩,
  ⟨3936750,4193102⟩,
  ⟨3936669,4193026⟩,
  ⟨3936589,4192950⟩,
  ⟨3936509,4192874⟩,
  ⟨3936428,4192798⟩,
  ⟨3936348,4192722⟩,
  ⟨3936267,4192646⟩,
  ⟨3936187,4192570⟩,
  ⟨3936107,4192494⟩,
  ⟨3936026,4192419⟩,
  ⟨3935946,4192343⟩
]

theorem screenA433200Block05952_05984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05952 screenA433200Boundary05984 screenA433200Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5952 screenA433200Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05984_06016 : List CellEndpoint := [
  ⟨3935866,4192267⟩,
  ⟨3935785,4192191⟩,
  ⟨3935705,4192115⟩,
  ⟨3935625,4192040⟩,
  ⟨3935545,4191964⟩,
  ⟨3935464,4191888⟩,
  ⟨3935384,4191812⟩,
  ⟨3935304,4191737⟩,
  ⟨3935224,4191661⟩,
  ⟨3935143,4191585⟩,
  ⟨3935063,4191510⟩,
  ⟨3934983,4191434⟩,
  ⟨3934903,4191358⟩,
  ⟨3934823,4191283⟩,
  ⟨3934743,4191207⟩,
  ⟨3934662,4191131⟩,
  ⟨3934582,4191056⟩,
  ⟨3934502,4190980⟩,
  ⟨3934422,4190904⟩,
  ⟨3934342,4190829⟩,
  ⟨3934262,4190753⟩,
  ⟨3934182,4190678⟩,
  ⟨3934102,4190602⟩,
  ⟨3934022,4190527⟩,
  ⟨3933942,4190451⟩,
  ⟨3933862,4190376⟩,
  ⟨3933782,4190300⟩,
  ⟨3933702,4190225⟩,
  ⟨3933622,4190149⟩,
  ⟨3933542,4190074⟩,
  ⟨3933462,4189998⟩,
  ⟨3933382,4189923⟩
]

theorem screenA433200Block05984_06016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05984 screenA433200Boundary06016 screenA433200Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 5984 screenA433200Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06016_06048 : List CellEndpoint := [
  ⟨3933302,4189847⟩,
  ⟨3933222,4189772⟩,
  ⟨3933142,4189696⟩,
  ⟨3933062,4189621⟩,
  ⟨3932982,4189546⟩,
  ⟨3932903,4189470⟩,
  ⟨3932823,4189395⟩,
  ⟨3932743,4189319⟩,
  ⟨3932663,4189244⟩,
  ⟨3932583,4189169⟩,
  ⟨3932503,4189093⟩,
  ⟨3932424,4189018⟩,
  ⟨3932344,4188943⟩,
  ⟨3932264,4188867⟩,
  ⟨3932184,4188792⟩,
  ⟨3932104,4188717⟩,
  ⟨3932025,4188642⟩,
  ⟨3931945,4188566⟩,
  ⟨3931865,4188491⟩,
  ⟨3931786,4188416⟩,
  ⟨3931706,4188341⟩,
  ⟨3931626,4188265⟩,
  ⟨3931546,4188190⟩,
  ⟨3931467,4188115⟩,
  ⟨3931387,4188040⟩,
  ⟨3931307,4187965⟩,
  ⟨3931228,4187890⟩,
  ⟨3931148,4187814⟩,
  ⟨3931069,4187739⟩,
  ⟨3930989,4187664⟩,
  ⟨3930909,4187589⟩,
  ⟨3930830,4187514⟩
]

theorem screenA433200Block06016_06048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06016 screenA433200Boundary06048 screenA433200Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6016 screenA433200Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06048_06080 : List CellEndpoint := [
  ⟨3930750,4187439⟩,
  ⟨3930671,4187364⟩,
  ⟨3930591,4187289⟩,
  ⟨3930512,4187214⟩,
  ⟨3930432,4187139⟩,
  ⟨3930353,4187064⟩,
  ⟨3930273,4186989⟩,
  ⟨3930194,4186914⟩,
  ⟨3930114,4186839⟩,
  ⟨3930035,4186764⟩,
  ⟨3929955,4186689⟩,
  ⟨3929876,4186614⟩,
  ⟨3929796,4186539⟩,
  ⟨3929717,4186464⟩,
  ⟨3929638,4186389⟩,
  ⟨3929558,4186314⟩,
  ⟨3929479,4186239⟩,
  ⟨3929400,4186164⟩,
  ⟨3929320,4186089⟩,
  ⟨3929241,4186014⟩,
  ⟨3929162,4185940⟩,
  ⟨3929082,4185865⟩,
  ⟨3929003,4185790⟩,
  ⟨3928924,4185715⟩,
  ⟨3928844,4185640⟩,
  ⟨3928765,4185565⟩,
  ⟨3928686,4185491⟩,
  ⟨3928607,4185416⟩,
  ⟨3928527,4185341⟩,
  ⟨3928448,4185266⟩,
  ⟨3928369,4185192⟩,
  ⟨3928290,4185117⟩
]

theorem screenA433200Block06048_06080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06048 screenA433200Boundary06080 screenA433200Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6048 screenA433200Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06080_06112 : List CellEndpoint := [
  ⟨3928210,4185042⟩,
  ⟨3928131,4184967⟩,
  ⟨3928052,4184893⟩,
  ⟨3927973,4184818⟩,
  ⟨3927894,4184743⟩,
  ⟨3927815,4184669⟩,
  ⟨3927736,4184594⟩,
  ⟨3927656,4184519⟩,
  ⟨3927577,4184445⟩,
  ⟨3927498,4184370⟩,
  ⟨3927419,4184296⟩,
  ⟨3927340,4184221⟩,
  ⟨3927261,4184146⟩,
  ⟨3927182,4184072⟩,
  ⟨3927103,4183997⟩,
  ⟨3927024,4183923⟩,
  ⟨3926945,4183848⟩,
  ⟨3926866,4183773⟩,
  ⟨3926787,4183699⟩,
  ⟨3926708,4183624⟩,
  ⟨3926629,4183550⟩,
  ⟨3926550,4183475⟩,
  ⟨3926471,4183401⟩,
  ⟨3926392,4183326⟩,
  ⟨3926313,4183252⟩,
  ⟨3926234,4183178⟩,
  ⟨3926156,4183103⟩,
  ⟨3926077,4183029⟩,
  ⟨3925998,4182954⟩,
  ⟨3925919,4182880⟩,
  ⟨3925840,4182805⟩,
  ⟨3925761,4182731⟩
]

theorem screenA433200Block06080_06112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06080 screenA433200Boundary06112 screenA433200Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6080 screenA433200Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows06112_06144 : List CellEndpoint := [
  ⟨3925682,4182657⟩,
  ⟨3925604,4182582⟩,
  ⟨3925525,4182508⟩,
  ⟨3925446,4182434⟩,
  ⟨3925367,4182359⟩,
  ⟨3925289,4182285⟩,
  ⟨3925210,4182211⟩,
  ⟨3925131,4182136⟩,
  ⟨3925052,4182062⟩,
  ⟨3924974,4181988⟩,
  ⟨3924895,4181914⟩,
  ⟨3924816,4181839⟩,
  ⟨3924737,4181765⟩,
  ⟨3924659,4181691⟩,
  ⟨3924580,4181617⟩,
  ⟨3924501,4181542⟩,
  ⟨3924423,4181468⟩,
  ⟨3924344,4181394⟩,
  ⟨3924266,4181320⟩,
  ⟨3924187,4181246⟩,
  ⟨3924108,4181172⟩,
  ⟨3924030,4181097⟩,
  ⟨3923951,4181023⟩,
  ⟨3923873,4180949⟩,
  ⟨3923794,4180875⟩,
  ⟨3923716,4180801⟩,
  ⟨3923637,4180727⟩,
  ⟨3923558,4180653⟩,
  ⟨3923480,4180579⟩,
  ⟨3923401,4180505⟩,
  ⟨3923323,4180431⟩,
  ⟨3923245,4180357⟩
]

theorem screenA433200Block06112_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06112 screenA433200Boundary06144 screenA433200Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 6112 screenA433200Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows05632_05696 : List CellEndpoint := screenA433200Rows05632_05664++screenA433200Rows05664_05696
theorem screenA433200Block05632_05696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05632 screenA433200Boundary05696 screenA433200Rows05632_05696 :=
  screenA433200Block05632_05664.append screenA433200Block05664_05696

def screenA433200Rows05696_05760 : List CellEndpoint := screenA433200Rows05696_05728++screenA433200Rows05728_05760
theorem screenA433200Block05696_05760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05696 screenA433200Boundary05760 screenA433200Rows05696_05760 :=
  screenA433200Block05696_05728.append screenA433200Block05728_05760

def screenA433200Rows05632_05760 : List CellEndpoint := screenA433200Rows05632_05696++screenA433200Rows05696_05760
theorem screenA433200Block05632_05760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05632 screenA433200Boundary05760 screenA433200Rows05632_05760 :=
  screenA433200Block05632_05696.append screenA433200Block05696_05760

def screenA433200Rows05760_05824 : List CellEndpoint := screenA433200Rows05760_05792++screenA433200Rows05792_05824
theorem screenA433200Block05760_05824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05760 screenA433200Boundary05824 screenA433200Rows05760_05824 :=
  screenA433200Block05760_05792.append screenA433200Block05792_05824

def screenA433200Rows05824_05888 : List CellEndpoint := screenA433200Rows05824_05856++screenA433200Rows05856_05888
theorem screenA433200Block05824_05888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05824 screenA433200Boundary05888 screenA433200Rows05824_05888 :=
  screenA433200Block05824_05856.append screenA433200Block05856_05888

def screenA433200Rows05760_05888 : List CellEndpoint := screenA433200Rows05760_05824++screenA433200Rows05824_05888
theorem screenA433200Block05760_05888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05760 screenA433200Boundary05888 screenA433200Rows05760_05888 :=
  screenA433200Block05760_05824.append screenA433200Block05824_05888

def screenA433200Rows05632_05888 : List CellEndpoint := screenA433200Rows05632_05760++screenA433200Rows05760_05888
theorem screenA433200Block05632_05888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05632 screenA433200Boundary05888 screenA433200Rows05632_05888 :=
  screenA433200Block05632_05760.append screenA433200Block05760_05888

def screenA433200Rows05888_05952 : List CellEndpoint := screenA433200Rows05888_05920++screenA433200Rows05920_05952
theorem screenA433200Block05888_05952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05888 screenA433200Boundary05952 screenA433200Rows05888_05952 :=
  screenA433200Block05888_05920.append screenA433200Block05920_05952

def screenA433200Rows05952_06016 : List CellEndpoint := screenA433200Rows05952_05984++screenA433200Rows05984_06016
theorem screenA433200Block05952_06016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05952 screenA433200Boundary06016 screenA433200Rows05952_06016 :=
  screenA433200Block05952_05984.append screenA433200Block05984_06016

def screenA433200Rows05888_06016 : List CellEndpoint := screenA433200Rows05888_05952++screenA433200Rows05952_06016
theorem screenA433200Block05888_06016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05888 screenA433200Boundary06016 screenA433200Rows05888_06016 :=
  screenA433200Block05888_05952.append screenA433200Block05952_06016

def screenA433200Rows06016_06080 : List CellEndpoint := screenA433200Rows06016_06048++screenA433200Rows06048_06080
theorem screenA433200Block06016_06080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06016 screenA433200Boundary06080 screenA433200Rows06016_06080 :=
  screenA433200Block06016_06048.append screenA433200Block06048_06080

def screenA433200Rows06080_06144 : List CellEndpoint := screenA433200Rows06080_06112++screenA433200Rows06112_06144
theorem screenA433200Block06080_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06080 screenA433200Boundary06144 screenA433200Rows06080_06144 :=
  screenA433200Block06080_06112.append screenA433200Block06112_06144

def screenA433200Rows06016_06144 : List CellEndpoint := screenA433200Rows06016_06080++screenA433200Rows06080_06144
theorem screenA433200Block06016_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06016 screenA433200Boundary06144 screenA433200Rows06016_06144 :=
  screenA433200Block06016_06080.append screenA433200Block06080_06144

def screenA433200Rows05888_06144 : List CellEndpoint := screenA433200Rows05888_06016++screenA433200Rows06016_06144
theorem screenA433200Block05888_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05888 screenA433200Boundary06144 screenA433200Rows05888_06144 :=
  screenA433200Block05888_06016.append screenA433200Block06016_06144

def screenA433200Rows05632_06144 : List CellEndpoint := screenA433200Rows05632_05888++screenA433200Rows05888_06144
theorem screenA433200Block05632_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05632 screenA433200Boundary06144 screenA433200Rows05632_06144 :=
  screenA433200Block05632_05888.append screenA433200Block05888_06144

end V8.RealModel.ScreenGrid
