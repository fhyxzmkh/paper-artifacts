import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows04608_04640 : List CellEndpoint := [
  ⟨3709951,3979502⟩,
  ⟨3709841,3979399⟩,
  ⟨3709731,3979296⟩,
  ⟨3709621,3979193⟩,
  ⟨3709512,3979089⟩,
  ⟨3709402,3978986⟩,
  ⟨3709292,3978883⟩,
  ⟨3709182,3978780⟩,
  ⟨3709072,3978677⟩,
  ⟨3708963,3978574⟩,
  ⟨3708853,3978471⟩,
  ⟨3708743,3978368⟩,
  ⟨3708634,3978265⟩,
  ⟨3708524,3978162⟩,
  ⟨3708414,3978059⟩,
  ⟨3708305,3977956⟩,
  ⟨3708195,3977854⟩,
  ⟨3708086,3977751⟩,
  ⟨3707976,3977648⟩,
  ⟨3707867,3977545⟩,
  ⟨3707757,3977442⟩,
  ⟨3707648,3977339⟩,
  ⟨3707538,3977237⟩,
  ⟨3707429,3977134⟩,
  ⟨3707319,3977031⟩,
  ⟨3707210,3976928⟩,
  ⟨3707100,3976826⟩,
  ⟨3706991,3976723⟩,
  ⟨3706882,3976620⟩,
  ⟨3706772,3976518⟩,
  ⟨3706663,3976415⟩,
  ⟨3706554,3976313⟩
]

theorem screenA111900Block04608_04640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04608 screenA111900Boundary04640 screenA111900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4608 screenA111900Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04640_04672 : List CellEndpoint := [
  ⟨3706445,3976210⟩,
  ⟨3706335,3976108⟩,
  ⟨3706226,3976005⟩,
  ⟨3706117,3975903⟩,
  ⟨3706008,3975800⟩,
  ⟨3705899,3975698⟩,
  ⟨3705789,3975595⟩,
  ⟨3705680,3975493⟩,
  ⟨3705571,3975390⟩,
  ⟨3705462,3975288⟩,
  ⟨3705353,3975186⟩,
  ⟨3705244,3975083⟩,
  ⟨3705135,3974981⟩,
  ⟨3705026,3974879⟩,
  ⟨3704917,3974776⟩,
  ⟨3704808,3974674⟩,
  ⟨3704699,3974572⟩,
  ⟨3704590,3974469⟩,
  ⟨3704481,3974367⟩,
  ⟨3704373,3974265⟩,
  ⟨3704264,3974163⟩,
  ⟨3704155,3974061⟩,
  ⟨3704046,3973959⟩,
  ⟨3703937,3973857⟩,
  ⟨3703829,3973754⟩,
  ⟨3703720,3973652⟩,
  ⟨3703611,3973550⟩,
  ⟨3703502,3973448⟩,
  ⟨3703394,3973346⟩,
  ⟨3703285,3973244⟩,
  ⟨3703176,3973142⟩,
  ⟨3703068,3973040⟩
]

theorem screenA111900Block04640_04672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04640 screenA111900Boundary04672 screenA111900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4640 screenA111900Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04672_04704 : List CellEndpoint := [
  ⟨3702959,3972938⟩,
  ⟨3702851,3972836⟩,
  ⟨3702742,3972735⟩,
  ⟨3702633,3972633⟩,
  ⟨3702525,3972531⟩,
  ⟨3702416,3972429⟩,
  ⟨3702308,3972327⟩,
  ⟨3702199,3972225⟩,
  ⟨3702091,3972124⟩,
  ⟨3701983,3972022⟩,
  ⟨3701874,3971920⟩,
  ⟨3701766,3971818⟩,
  ⟨3701657,3971717⟩,
  ⟨3701549,3971615⟩,
  ⟨3701441,3971513⟩,
  ⟨3701333,3971412⟩,
  ⟨3701224,3971310⟩,
  ⟨3701116,3971208⟩,
  ⟨3701008,3971107⟩,
  ⟨3700900,3971005⟩,
  ⟨3700791,3970904⟩,
  ⟨3700683,3970802⟩,
  ⟨3700575,3970701⟩,
  ⟨3700467,3970599⟩,
  ⟨3700359,3970498⟩,
  ⟨3700251,3970396⟩,
  ⟨3700143,3970295⟩,
  ⟨3700035,3970193⟩,
  ⟨3699926,3970092⟩,
  ⟨3699818,3969991⟩,
  ⟨3699710,3969889⟩,
  ⟨3699602,3969788⟩
]

theorem screenA111900Block04672_04704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04672 screenA111900Boundary04704 screenA111900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4672 screenA111900Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04704_04736 : List CellEndpoint := [
  ⟨3699495,3969687⟩,
  ⟨3699387,3969585⟩,
  ⟨3699279,3969484⟩,
  ⟨3699171,3969383⟩,
  ⟨3699063,3969281⟩,
  ⟨3698955,3969180⟩,
  ⟨3698847,3969079⟩,
  ⟨3698739,3968978⟩,
  ⟨3698632,3968877⟩,
  ⟨3698524,3968776⟩,
  ⟨3698416,3968674⟩,
  ⟨3698308,3968573⟩,
  ⟨3698201,3968472⟩,
  ⟨3698093,3968371⟩,
  ⟨3697985,3968270⟩,
  ⟨3697878,3968169⟩,
  ⟨3697770,3968068⟩,
  ⟨3697662,3967967⟩,
  ⟨3697555,3967866⟩,
  ⟨3697447,3967765⟩,
  ⟨3697340,3967664⟩,
  ⟨3697232,3967563⟩,
  ⟨3697124,3967462⟩,
  ⟨3697017,3967361⟩,
  ⟨3696910,3967261⟩,
  ⟨3696802,3967160⟩,
  ⟨3696695,3967059⟩,
  ⟨3696587,3966958⟩,
  ⟨3696480,3966857⟩,
  ⟨3696372,3966757⟩,
  ⟨3696265,3966656⟩,
  ⟨3696158,3966555⟩
]

theorem screenA111900Block04704_04736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04704 screenA111900Boundary04736 screenA111900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4704 screenA111900Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04736_04768 : List CellEndpoint := [
  ⟨3696050,3966454⟩,
  ⟨3695943,3966354⟩,
  ⟨3695836,3966253⟩,
  ⟨3695729,3966152⟩,
  ⟨3695621,3966052⟩,
  ⟨3695514,3965951⟩,
  ⟨3695407,3965851⟩,
  ⟨3695300,3965750⟩,
  ⟨3695193,3965649⟩,
  ⟨3695085,3965549⟩,
  ⟨3694978,3965448⟩,
  ⟨3694871,3965348⟩,
  ⟨3694764,3965247⟩,
  ⟨3694657,3965147⟩,
  ⟨3694550,3965046⟩,
  ⟨3694443,3964946⟩,
  ⟨3694336,3964846⟩,
  ⟨3694229,3964745⟩,
  ⟨3694122,3964645⟩,
  ⟨3694015,3964545⟩,
  ⟨3693908,3964444⟩,
  ⟨3693801,3964344⟩,
  ⟨3693694,3964244⟩,
  ⟨3693588,3964143⟩,
  ⟨3693481,3964043⟩,
  ⟨3693374,3963943⟩,
  ⟨3693267,3963843⟩,
  ⟨3693160,3963742⟩,
  ⟨3693053,3963642⟩,
  ⟨3692947,3963542⟩,
  ⟨3692840,3963442⟩,
  ⟨3692733,3963342⟩
]

theorem screenA111900Block04736_04768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04736 screenA111900Boundary04768 screenA111900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4736 screenA111900Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04768_04800 : List CellEndpoint := [
  ⟨3692627,3963242⟩,
  ⟨3692520,3963142⟩,
  ⟨3692413,3963042⟩,
  ⟨3692307,3962942⟩,
  ⟨3692200,3962841⟩,
  ⟨3692093,3962741⟩,
  ⟨3691987,3962641⟩,
  ⟨3691880,3962541⟩,
  ⟨3691774,3962442⟩,
  ⟨3691667,3962342⟩,
  ⟨3691561,3962242⟩,
  ⟨3691454,3962142⟩,
  ⟨3691348,3962042⟩,
  ⟨3691241,3961942⟩,
  ⟨3691135,3961842⟩,
  ⟨3691029,3961742⟩,
  ⟨3690922,3961643⟩,
  ⟨3690816,3961543⟩,
  ⟨3690710,3961443⟩,
  ⟨3690603,3961343⟩,
  ⟨3690497,3961244⟩,
  ⟨3690391,3961144⟩,
  ⟨3690284,3961044⟩,
  ⟨3690178,3960944⟩,
  ⟨3690072,3960845⟩,
  ⟨3689966,3960745⟩,
  ⟨3689859,3960645⟩,
  ⟨3689753,3960546⟩,
  ⟨3689647,3960446⟩,
  ⟨3689541,3960347⟩,
  ⟨3689435,3960247⟩,
  ⟨3689329,3960148⟩
]

theorem screenA111900Block04768_04800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04768 screenA111900Boundary04800 screenA111900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4768 screenA111900Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04800_04832 : List CellEndpoint := [
  ⟨3689223,3960048⟩,
  ⟨3689117,3959949⟩,
  ⟨3689011,3959849⟩,
  ⟨3688905,3959750⟩,
  ⟨3688799,3959650⟩,
  ⟨3688693,3959551⟩,
  ⟨3688587,3959451⟩,
  ⟨3688481,3959352⟩,
  ⟨3688375,3959253⟩,
  ⟨3688269,3959153⟩,
  ⟨3688163,3959054⟩,
  ⟨3688057,3958955⟩,
  ⟨3687951,3958855⟩,
  ⟨3687846,3958756⟩,
  ⟨3687740,3958657⟩,
  ⟨3687634,3958558⟩,
  ⟨3687528,3958458⟩,
  ⟨3687423,3958359⟩,
  ⟨3687317,3958260⟩,
  ⟨3687211,3958161⟩,
  ⟨3687105,3958062⟩,
  ⟨3687000,3957963⟩,
  ⟨3686894,3957864⟩,
  ⟨3686788,3957764⟩,
  ⟨3686683,3957665⟩,
  ⟨3686577,3957566⟩,
  ⟨3686472,3957467⟩,
  ⟨3686366,3957368⟩,
  ⟨3686261,3957269⟩,
  ⟨3686155,3957170⟩,
  ⟨3686050,3957071⟩,
  ⟨3685944,3956972⟩
]

theorem screenA111900Block04800_04832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04800 screenA111900Boundary04832 screenA111900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4800 screenA111900Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04832_04864 : List CellEndpoint := [
  ⟨3685839,3956874⟩,
  ⟨3685733,3956775⟩,
  ⟨3685628,3956676⟩,
  ⟨3685522,3956577⟩,
  ⟨3685417,3956478⟩,
  ⟨3685312,3956379⟩,
  ⟨3685206,3956280⟩,
  ⟨3685101,3956182⟩,
  ⟨3684996,3956083⟩,
  ⟨3684890,3955984⟩,
  ⟨3684785,3955885⟩,
  ⟨3684680,3955787⟩,
  ⟨3684575,3955688⟩,
  ⟨3684470,3955589⟩,
  ⟨3684364,3955491⟩,
  ⟨3684259,3955392⟩,
  ⟨3684154,3955293⟩,
  ⟨3684049,3955195⟩,
  ⟨3683944,3955096⟩,
  ⟨3683839,3954997⟩,
  ⟨3683734,3954899⟩,
  ⟨3683629,3954800⟩,
  ⟨3683523,3954702⟩,
  ⟨3683418,3954603⟩,
  ⟨3683313,3954505⟩,
  ⟨3683209,3954406⟩,
  ⟨3683104,3954308⟩,
  ⟨3682999,3954209⟩,
  ⟨3682894,3954111⟩,
  ⟨3682789,3954013⟩,
  ⟨3682684,3953914⟩,
  ⟨3682579,3953816⟩
]

theorem screenA111900Block04832_04864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04832 screenA111900Boundary04864 screenA111900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4832 screenA111900Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04864_04896 : List CellEndpoint := [
  ⟨3682474,3953718⟩,
  ⟨3682369,3953619⟩,
  ⟨3682265,3953521⟩,
  ⟨3682160,3953423⟩,
  ⟨3682055,3953324⟩,
  ⟨3681950,3953226⟩,
  ⟨3681845,3953128⟩,
  ⟨3681741,3953030⟩,
  ⟨3681636,3952931⟩,
  ⟨3681531,3952833⟩,
  ⟨3681427,3952735⟩,
  ⟨3681322,3952637⟩,
  ⟨3681217,3952539⟩,
  ⟨3681113,3952441⟩,
  ⟨3681008,3952343⟩,
  ⟨3680904,3952245⟩,
  ⟨3680799,3952147⟩,
  ⟨3680695,3952048⟩,
  ⟨3680590,3951950⟩,
  ⟨3680486,3951852⟩,
  ⟨3680381,3951754⟩,
  ⟨3680277,3951657⟩,
  ⟨3680172,3951559⟩,
  ⟨3680068,3951461⟩,
  ⟨3679963,3951363⟩,
  ⟨3679859,3951265⟩,
  ⟨3679755,3951167⟩,
  ⟨3679650,3951069⟩,
  ⟨3679546,3950971⟩,
  ⟨3679442,3950873⟩,
  ⟨3679337,3950776⟩,
  ⟨3679233,3950678⟩
]

theorem screenA111900Block04864_04896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04864 screenA111900Boundary04896 screenA111900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4864 screenA111900Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04896_04928 : List CellEndpoint := [
  ⟨3679129,3950580⟩,
  ⟨3679025,3950482⟩,
  ⟨3678920,3950385⟩,
  ⟨3678816,3950287⟩,
  ⟨3678712,3950189⟩,
  ⟨3678608,3950091⟩,
  ⟨3678504,3949994⟩,
  ⟨3678400,3949896⟩,
  ⟨3678295,3949799⟩,
  ⟨3678191,3949701⟩,
  ⟨3678087,3949603⟩,
  ⟨3677983,3949506⟩,
  ⟨3677879,3949408⟩,
  ⟨3677775,3949311⟩,
  ⟨3677671,3949213⟩,
  ⟨3677567,3949116⟩,
  ⟨3677463,3949018⟩,
  ⟨3677359,3948921⟩,
  ⟨3677255,3948823⟩,
  ⟨3677152,3948726⟩,
  ⟨3677048,3948628⟩,
  ⟨3676944,3948531⟩,
  ⟨3676840,3948434⟩,
  ⟨3676736,3948336⟩,
  ⟨3676632,3948239⟩,
  ⟨3676529,3948142⟩,
  ⟨3676425,3948044⟩,
  ⟨3676321,3947947⟩,
  ⟨3676217,3947850⟩,
  ⟨3676114,3947752⟩,
  ⟨3676010,3947655⟩,
  ⟨3675906,3947558⟩
]

theorem screenA111900Block04896_04928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04896 screenA111900Boundary04928 screenA111900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4896 screenA111900Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04928_04960 : List CellEndpoint := [
  ⟨3675803,3947461⟩,
  ⟨3675699,3947364⟩,
  ⟨3675595,3947266⟩,
  ⟨3675492,3947169⟩,
  ⟨3675388,3947072⟩,
  ⟨3675285,3946975⟩,
  ⟨3675181,3946878⟩,
  ⟨3675077,3946781⟩,
  ⟨3674974,3946684⟩,
  ⟨3674870,3946587⟩,
  ⟨3674767,3946490⟩,
  ⟨3674663,3946393⟩,
  ⟨3674560,3946296⟩,
  ⟨3674457,3946199⟩,
  ⟨3674353,3946102⟩,
  ⟨3674250,3946005⟩,
  ⟨3674146,3945908⟩,
  ⟨3674043,3945811⟩,
  ⟨3673940,3945714⟩,
  ⟨3673836,3945617⟩,
  ⟨3673733,3945520⟩,
  ⟨3673630,3945424⟩,
  ⟨3673527,3945327⟩,
  ⟨3673423,3945230⟩,
  ⟨3673320,3945133⟩,
  ⟨3673217,3945036⟩,
  ⟨3673114,3944940⟩,
  ⟨3673011,3944843⟩,
  ⟨3672907,3944746⟩,
  ⟨3672804,3944649⟩,
  ⟨3672701,3944553⟩,
  ⟨3672598,3944456⟩
]

theorem screenA111900Block04928_04960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04928 screenA111900Boundary04960 screenA111900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4928 screenA111900Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04960_04992 : List CellEndpoint := [
  ⟨3672495,3944359⟩,
  ⟨3672392,3944263⟩,
  ⟨3672289,3944166⟩,
  ⟨3672186,3944070⟩,
  ⟨3672083,3943973⟩,
  ⟨3671980,3943877⟩,
  ⟨3671877,3943780⟩,
  ⟨3671774,3943683⟩,
  ⟨3671671,3943587⟩,
  ⟨3671568,3943490⟩,
  ⟨3671465,3943394⟩,
  ⟨3671362,3943298⟩,
  ⟨3671260,3943201⟩,
  ⟨3671157,3943105⟩,
  ⟨3671054,3943008⟩,
  ⟨3670951,3942912⟩,
  ⟨3670848,3942816⟩,
  ⟨3670745,3942719⟩,
  ⟨3670643,3942623⟩,
  ⟨3670540,3942526⟩,
  ⟨3670437,3942430⟩,
  ⟨3670335,3942334⟩,
  ⟨3670232,3942238⟩,
  ⟨3670129,3942141⟩,
  ⟨3670027,3942045⟩,
  ⟨3669924,3941949⟩,
  ⟨3669821,3941853⟩,
  ⟨3669719,3941757⟩,
  ⟨3669616,3941660⟩,
  ⟨3669514,3941564⟩,
  ⟨3669411,3941468⟩,
  ⟨3669309,3941372⟩
]

theorem screenA111900Block04960_04992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04960 screenA111900Boundary04992 screenA111900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4960 screenA111900Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04992_05024 : List CellEndpoint := [
  ⟨3669206,3941276⟩,
  ⟨3669104,3941180⟩,
  ⟨3669001,3941084⟩,
  ⟨3668899,3940988⟩,
  ⟨3668796,3940892⟩,
  ⟨3668694,3940796⟩,
  ⟨3668591,3940700⟩,
  ⟨3668489,3940604⟩,
  ⟨3668387,3940508⟩,
  ⟨3668284,3940412⟩,
  ⟨3668182,3940316⟩,
  ⟨3668080,3940220⟩,
  ⟨3667977,3940124⟩,
  ⟨3667875,3940028⟩,
  ⟨3667773,3939932⟩,
  ⟨3667671,3939837⟩,
  ⟨3667568,3939741⟩,
  ⟨3667466,3939645⟩,
  ⟨3667364,3939549⟩,
  ⟨3667262,3939453⟩,
  ⟨3667160,3939358⟩,
  ⟨3667058,3939262⟩,
  ⟨3666955,3939166⟩,
  ⟨3666853,3939071⟩,
  ⟨3666751,3938975⟩,
  ⟨3666649,3938879⟩,
  ⟨3666547,3938784⟩,
  ⟨3666445,3938688⟩,
  ⟨3666343,3938592⟩,
  ⟨3666241,3938497⟩,
  ⟨3666139,3938401⟩,
  ⟨3666037,3938306⟩
]

theorem screenA111900Block04992_05024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04992 screenA111900Boundary05024 screenA111900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4992 screenA111900Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05024_05056 : List CellEndpoint := [
  ⟨3665935,3938210⟩,
  ⟨3665833,3938114⟩,
  ⟨3665732,3938019⟩,
  ⟨3665630,3937923⟩,
  ⟨3665528,3937828⟩,
  ⟨3665426,3937732⟩,
  ⟨3665324,3937637⟩,
  ⟨3665222,3937542⟩,
  ⟨3665120,3937446⟩,
  ⟨3665019,3937351⟩,
  ⟨3664917,3937255⟩,
  ⟨3664815,3937160⟩,
  ⟨3664713,3937065⟩,
  ⟨3664612,3936969⟩,
  ⟨3664510,3936874⟩,
  ⟨3664408,3936779⟩,
  ⟨3664307,3936683⟩,
  ⟨3664205,3936588⟩,
  ⟨3664104,3936493⟩,
  ⟨3664002,3936398⟩,
  ⟨3663900,3936303⟩,
  ⟨3663799,3936207⟩,
  ⟨3663697,3936112⟩,
  ⟨3663596,3936017⟩,
  ⟨3663494,3935922⟩,
  ⟨3663393,3935827⟩,
  ⟨3663291,3935732⟩,
  ⟨3663190,3935637⟩,
  ⟨3663088,3935541⟩,
  ⟨3662987,3935446⟩,
  ⟨3662886,3935351⟩,
  ⟨3662784,3935256⟩
]

theorem screenA111900Block05024_05056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05024 screenA111900Boundary05056 screenA111900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5024 screenA111900Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05056_05088 : List CellEndpoint := [
  ⟨3662683,3935161⟩,
  ⟨3662581,3935066⟩,
  ⟨3662480,3934971⟩,
  ⟨3662379,3934876⟩,
  ⟨3662277,3934781⟩,
  ⟨3662176,3934687⟩,
  ⟨3662075,3934592⟩,
  ⟨3661974,3934497⟩,
  ⟨3661872,3934402⟩,
  ⟨3661771,3934307⟩,
  ⟨3661670,3934212⟩,
  ⟨3661569,3934117⟩,
  ⟨3661468,3934023⟩,
  ⟨3661367,3933928⟩,
  ⟨3661265,3933833⟩,
  ⟨3661164,3933738⟩,
  ⟨3661063,3933643⟩,
  ⟨3660962,3933549⟩,
  ⟨3660861,3933454⟩,
  ⟨3660760,3933359⟩,
  ⟨3660659,3933265⟩,
  ⟨3660558,3933170⟩,
  ⟨3660457,3933075⟩,
  ⟨3660356,3932981⟩,
  ⟨3660255,3932886⟩,
  ⟨3660154,3932791⟩,
  ⟨3660053,3932697⟩,
  ⟨3659952,3932602⟩,
  ⟨3659851,3932508⟩,
  ⟨3659750,3932413⟩,
  ⟨3659650,3932319⟩,
  ⟨3659549,3932224⟩
]

theorem screenA111900Block05056_05088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05056 screenA111900Boundary05088 screenA111900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5056 screenA111900Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05088_05120 : List CellEndpoint := [
  ⟨3659448,3932130⟩,
  ⟨3659347,3932035⟩,
  ⟨3659246,3931941⟩,
  ⟨3659146,3931846⟩,
  ⟨3659045,3931752⟩,
  ⟨3658944,3931658⟩,
  ⟨3658843,3931563⟩,
  ⟨3658743,3931469⟩,
  ⟨3658642,3931375⟩,
  ⟨3658541,3931280⟩,
  ⟨3658441,3931186⟩,
  ⟨3658340,3931092⟩,
  ⟨3658239,3930997⟩,
  ⟨3658139,3930903⟩,
  ⟨3658038,3930809⟩,
  ⟨3657938,3930715⟩,
  ⟨3657837,3930620⟩,
  ⟨3657737,3930526⟩,
  ⟨3657636,3930432⟩,
  ⟨3657536,3930338⟩,
  ⟨3657435,3930244⟩,
  ⟨3657335,3930150⟩,
  ⟨3657234,3930055⟩,
  ⟨3657134,3929961⟩,
  ⟨3657033,3929867⟩,
  ⟨3656933,3929773⟩,
  ⟨3656833,3929679⟩,
  ⟨3656732,3929585⟩,
  ⟨3656632,3929491⟩,
  ⟨3656532,3929397⟩,
  ⟨3656431,3929303⟩,
  ⟨3656331,3929209⟩
]

theorem screenA111900Block05088_05120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05088 screenA111900Boundary05120 screenA111900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5088 screenA111900Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04608_04672 : List CellEndpoint := screenA111900Rows04608_04640++screenA111900Rows04640_04672
theorem screenA111900Block04608_04672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04608 screenA111900Boundary04672 screenA111900Rows04608_04672 :=
  screenA111900Block04608_04640.append screenA111900Block04640_04672

def screenA111900Rows04672_04736 : List CellEndpoint := screenA111900Rows04672_04704++screenA111900Rows04704_04736
theorem screenA111900Block04672_04736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04672 screenA111900Boundary04736 screenA111900Rows04672_04736 :=
  screenA111900Block04672_04704.append screenA111900Block04704_04736

def screenA111900Rows04608_04736 : List CellEndpoint := screenA111900Rows04608_04672++screenA111900Rows04672_04736
theorem screenA111900Block04608_04736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04608 screenA111900Boundary04736 screenA111900Rows04608_04736 :=
  screenA111900Block04608_04672.append screenA111900Block04672_04736

def screenA111900Rows04736_04800 : List CellEndpoint := screenA111900Rows04736_04768++screenA111900Rows04768_04800
theorem screenA111900Block04736_04800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04736 screenA111900Boundary04800 screenA111900Rows04736_04800 :=
  screenA111900Block04736_04768.append screenA111900Block04768_04800

def screenA111900Rows04800_04864 : List CellEndpoint := screenA111900Rows04800_04832++screenA111900Rows04832_04864
theorem screenA111900Block04800_04864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04800 screenA111900Boundary04864 screenA111900Rows04800_04864 :=
  screenA111900Block04800_04832.append screenA111900Block04832_04864

def screenA111900Rows04736_04864 : List CellEndpoint := screenA111900Rows04736_04800++screenA111900Rows04800_04864
theorem screenA111900Block04736_04864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04736 screenA111900Boundary04864 screenA111900Rows04736_04864 :=
  screenA111900Block04736_04800.append screenA111900Block04800_04864

def screenA111900Rows04608_04864 : List CellEndpoint := screenA111900Rows04608_04736++screenA111900Rows04736_04864
theorem screenA111900Block04608_04864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04608 screenA111900Boundary04864 screenA111900Rows04608_04864 :=
  screenA111900Block04608_04736.append screenA111900Block04736_04864

def screenA111900Rows04864_04928 : List CellEndpoint := screenA111900Rows04864_04896++screenA111900Rows04896_04928
theorem screenA111900Block04864_04928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04864 screenA111900Boundary04928 screenA111900Rows04864_04928 :=
  screenA111900Block04864_04896.append screenA111900Block04896_04928

def screenA111900Rows04928_04992 : List CellEndpoint := screenA111900Rows04928_04960++screenA111900Rows04960_04992
theorem screenA111900Block04928_04992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04928 screenA111900Boundary04992 screenA111900Rows04928_04992 :=
  screenA111900Block04928_04960.append screenA111900Block04960_04992

def screenA111900Rows04864_04992 : List CellEndpoint := screenA111900Rows04864_04928++screenA111900Rows04928_04992
theorem screenA111900Block04864_04992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04864 screenA111900Boundary04992 screenA111900Rows04864_04992 :=
  screenA111900Block04864_04928.append screenA111900Block04928_04992

def screenA111900Rows04992_05056 : List CellEndpoint := screenA111900Rows04992_05024++screenA111900Rows05024_05056
theorem screenA111900Block04992_05056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04992 screenA111900Boundary05056 screenA111900Rows04992_05056 :=
  screenA111900Block04992_05024.append screenA111900Block05024_05056

def screenA111900Rows05056_05120 : List CellEndpoint := screenA111900Rows05056_05088++screenA111900Rows05088_05120
theorem screenA111900Block05056_05120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05056 screenA111900Boundary05120 screenA111900Rows05056_05120 :=
  screenA111900Block05056_05088.append screenA111900Block05088_05120

def screenA111900Rows04992_05120 : List CellEndpoint := screenA111900Rows04992_05056++screenA111900Rows05056_05120
theorem screenA111900Block04992_05120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04992 screenA111900Boundary05120 screenA111900Rows04992_05120 :=
  screenA111900Block04992_05056.append screenA111900Block05056_05120

def screenA111900Rows04864_05120 : List CellEndpoint := screenA111900Rows04864_04992++screenA111900Rows04992_05120
theorem screenA111900Block04864_05120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04864 screenA111900Boundary05120 screenA111900Rows04864_05120 :=
  screenA111900Block04864_04992.append screenA111900Block04992_05120

def screenA111900Rows04608_05120 : List CellEndpoint := screenA111900Rows04608_04864++screenA111900Rows04864_05120
theorem screenA111900Block04608_05120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04608 screenA111900Boundary05120 screenA111900Rows04608_05120 :=
  screenA111900Block04608_04864.append screenA111900Block04864_05120

end V8.RealModel.ScreenGrid
