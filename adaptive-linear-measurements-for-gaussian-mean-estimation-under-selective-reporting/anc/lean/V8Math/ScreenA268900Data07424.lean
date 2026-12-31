import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows07424_07456 : List CellEndpoint := [
  ⟨3703274,3973416⟩,
  ⟨3703205,3973352⟩,
  ⟨3703136,3973288⟩,
  ⟨3703068,3973223⟩,
  ⟨3702999,3973159⟩,
  ⟨3702931,3973095⟩,
  ⟨3702862,3973031⟩,
  ⟨3702794,3972967⟩,
  ⟨3702725,3972903⟩,
  ⟨3702657,3972839⟩,
  ⟨3702588,3972775⟩,
  ⟨3702520,3972711⟩,
  ⟨3702452,3972647⟩,
  ⟨3702383,3972583⟩,
  ⟨3702315,3972519⟩,
  ⟨3702246,3972455⟩,
  ⟨3702178,3972391⟩,
  ⟨3702109,3972327⟩,
  ⟨3702041,3972263⟩,
  ⟨3701972,3972199⟩,
  ⟨3701904,3972135⟩,
  ⟨3701836,3972071⟩,
  ⟨3701767,3972007⟩,
  ⟨3701699,3971943⟩,
  ⟨3701631,3971879⟩,
  ⟨3701562,3971815⟩,
  ⟨3701494,3971751⟩,
  ⟨3701425,3971687⟩,
  ⟨3701357,3971623⟩,
  ⟨3701289,3971559⟩,
  ⟨3701221,3971495⟩,
  ⟨3701152,3971431⟩
]

theorem screenA268900Block07424_07456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07424 screenA268900Boundary07456 screenA268900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7424 screenA268900Rows07424_07456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07456_07488 : List CellEndpoint := [
  ⟨3701084,3971367⟩,
  ⟨3701016,3971303⟩,
  ⟨3700947,3971240⟩,
  ⟨3700879,3971176⟩,
  ⟨3700811,3971112⟩,
  ⟨3700742,3971048⟩,
  ⟨3700674,3970984⟩,
  ⟨3700606,3970920⟩,
  ⟨3700538,3970856⟩,
  ⟨3700469,3970793⟩,
  ⟨3700401,3970729⟩,
  ⟨3700333,3970665⟩,
  ⟨3700265,3970601⟩,
  ⟨3700197,3970537⟩,
  ⟨3700128,3970474⟩,
  ⟨3700060,3970410⟩,
  ⟨3699992,3970346⟩,
  ⟨3699924,3970282⟩,
  ⟨3699856,3970219⟩,
  ⟨3699788,3970155⟩,
  ⟨3699719,3970091⟩,
  ⟨3699651,3970027⟩,
  ⟨3699583,3969964⟩,
  ⟨3699515,3969900⟩,
  ⟨3699447,3969836⟩,
  ⟨3699379,3969772⟩,
  ⟨3699311,3969709⟩,
  ⟨3699243,3969645⟩,
  ⟨3699174,3969581⟩,
  ⟨3699106,3969518⟩,
  ⟨3699038,3969454⟩,
  ⟨3698970,3969390⟩
]

theorem screenA268900Block07456_07488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07456 screenA268900Boundary07488 screenA268900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7456 screenA268900Rows07456_07488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07488_07520 : List CellEndpoint := [
  ⟨3698902,3969327⟩,
  ⟨3698834,3969263⟩,
  ⟨3698766,3969199⟩,
  ⟨3698698,3969136⟩,
  ⟨3698630,3969072⟩,
  ⟨3698562,3969009⟩,
  ⟨3698494,3968945⟩,
  ⟨3698426,3968881⟩,
  ⟨3698358,3968818⟩,
  ⟨3698290,3968754⟩,
  ⟨3698222,3968691⟩,
  ⟨3698154,3968627⟩,
  ⟨3698086,3968563⟩,
  ⟨3698018,3968500⟩,
  ⟨3697950,3968436⟩,
  ⟨3697882,3968373⟩,
  ⟨3697814,3968309⟩,
  ⟨3697746,3968246⟩,
  ⟨3697678,3968182⟩,
  ⟨3697611,3968119⟩,
  ⟨3697543,3968055⟩,
  ⟨3697475,3967992⟩,
  ⟨3697407,3967928⟩,
  ⟨3697339,3967865⟩,
  ⟨3697271,3967801⟩,
  ⟨3697203,3967738⟩,
  ⟨3697135,3967674⟩,
  ⟨3697068,3967611⟩,
  ⟨3697000,3967548⟩,
  ⟨3696932,3967484⟩,
  ⟨3696864,3967421⟩,
  ⟨3696796,3967357⟩
]

theorem screenA268900Block07488_07520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07488 screenA268900Boundary07520 screenA268900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7488 screenA268900Rows07488_07520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07520_07552 : List CellEndpoint := [
  ⟨3696728,3967294⟩,
  ⟨3696661,3967230⟩,
  ⟨3696593,3967167⟩,
  ⟨3696525,3967104⟩,
  ⟨3696457,3967040⟩,
  ⟨3696389,3966977⟩,
  ⟨3696322,3966914⟩,
  ⟨3696254,3966850⟩,
  ⟨3696186,3966787⟩,
  ⟨3696118,3966723⟩,
  ⟨3696051,3966660⟩,
  ⟨3695983,3966597⟩,
  ⟨3695915,3966533⟩,
  ⟨3695848,3966470⟩,
  ⟨3695780,3966407⟩,
  ⟨3695712,3966344⟩,
  ⟨3695645,3966280⟩,
  ⟨3695577,3966217⟩,
  ⟨3695509,3966154⟩,
  ⟨3695442,3966090⟩,
  ⟨3695374,3966027⟩,
  ⟨3695306,3965964⟩,
  ⟨3695239,3965901⟩,
  ⟨3695171,3965837⟩,
  ⟨3695103,3965774⟩,
  ⟨3695036,3965711⟩,
  ⟨3694968,3965648⟩,
  ⟨3694900,3965585⟩,
  ⟨3694833,3965521⟩,
  ⟨3694765,3965458⟩,
  ⟨3694698,3965395⟩,
  ⟨3694630,3965332⟩
]

theorem screenA268900Block07520_07552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07520 screenA268900Boundary07552 screenA268900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7520 screenA268900Rows07520_07552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07552_07584 : List CellEndpoint := [
  ⟨3694563,3965269⟩,
  ⟨3694495,3965205⟩,
  ⟨3694427,3965142⟩,
  ⟨3694360,3965079⟩,
  ⟨3694292,3965016⟩,
  ⟨3694225,3964953⟩,
  ⟨3694157,3964890⟩,
  ⟨3694090,3964827⟩,
  ⟨3694022,3964764⟩,
  ⟨3693955,3964700⟩,
  ⟨3693887,3964637⟩,
  ⟨3693820,3964574⟩,
  ⟨3693752,3964511⟩,
  ⟨3693685,3964448⟩,
  ⟨3693618,3964385⟩,
  ⟨3693550,3964322⟩,
  ⟨3693483,3964259⟩,
  ⟨3693415,3964196⟩,
  ⟨3693348,3964133⟩,
  ⟨3693280,3964070⟩,
  ⟨3693213,3964007⟩,
  ⟨3693146,3963944⟩,
  ⟨3693078,3963881⟩,
  ⟨3693011,3963818⟩,
  ⟨3692943,3963755⟩,
  ⟨3692876,3963692⟩,
  ⟨3692809,3963629⟩,
  ⟨3692741,3963566⟩,
  ⟨3692674,3963503⟩,
  ⟨3692607,3963440⟩,
  ⟨3692539,3963377⟩,
  ⟨3692472,3963314⟩
]

theorem screenA268900Block07552_07584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07552 screenA268900Boundary07584 screenA268900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7552 screenA268900Rows07552_07584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07584_07616 : List CellEndpoint := [
  ⟨3692405,3963251⟩,
  ⟨3692337,3963188⟩,
  ⟨3692270,3963125⟩,
  ⟨3692203,3963062⟩,
  ⟨3692135,3962999⟩,
  ⟨3692068,3962937⟩,
  ⟨3692001,3962874⟩,
  ⟨3691934,3962811⟩,
  ⟨3691866,3962748⟩,
  ⟨3691799,3962685⟩,
  ⟨3691732,3962622⟩,
  ⟨3691665,3962559⟩,
  ⟨3691597,3962496⟩,
  ⟨3691530,3962434⟩,
  ⟨3691463,3962371⟩,
  ⟨3691396,3962308⟩,
  ⟨3691328,3962245⟩,
  ⟨3691261,3962182⟩,
  ⟨3691194,3962120⟩,
  ⟨3691127,3962057⟩,
  ⟨3691060,3961994⟩,
  ⟨3690993,3961931⟩,
  ⟨3690925,3961868⟩,
  ⟨3690858,3961806⟩,
  ⟨3690791,3961743⟩,
  ⟨3690724,3961680⟩,
  ⟨3690657,3961617⟩,
  ⟨3690590,3961555⟩,
  ⟨3690523,3961492⟩,
  ⟨3690456,3961429⟩,
  ⟨3690388,3961367⟩,
  ⟨3690321,3961304⟩
]

theorem screenA268900Block07584_07616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07584 screenA268900Boundary07616 screenA268900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7584 screenA268900Rows07584_07616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07616_07648 : List CellEndpoint := [
  ⟨3690254,3961241⟩,
  ⟨3690187,3961178⟩,
  ⟨3690120,3961116⟩,
  ⟨3690053,3961053⟩,
  ⟨3689986,3960990⟩,
  ⟨3689919,3960928⟩,
  ⟨3689852,3960865⟩,
  ⟨3689785,3960802⟩,
  ⟨3689718,3960740⟩,
  ⟨3689651,3960677⟩,
  ⟨3689584,3960615⟩,
  ⟨3689517,3960552⟩,
  ⟨3689450,3960489⟩,
  ⟨3689383,3960427⟩,
  ⟨3689316,3960364⟩,
  ⟨3689249,3960302⟩,
  ⟨3689182,3960239⟩,
  ⟨3689115,3960176⟩,
  ⟨3689048,3960114⟩,
  ⟨3688981,3960051⟩,
  ⟨3688914,3959989⟩,
  ⟨3688847,3959926⟩,
  ⟨3688780,3959864⟩,
  ⟨3688713,3959801⟩,
  ⟨3688647,3959739⟩,
  ⟨3688580,3959676⟩,
  ⟨3688513,3959614⟩,
  ⟨3688446,3959551⟩,
  ⟨3688379,3959489⟩,
  ⟨3688312,3959426⟩,
  ⟨3688245,3959364⟩,
  ⟨3688179,3959301⟩
]

theorem screenA268900Block07616_07648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07616 screenA268900Boundary07648 screenA268900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7616 screenA268900Rows07616_07648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07648_07680 : List CellEndpoint := [
  ⟨3688112,3959239⟩,
  ⟨3688045,3959176⟩,
  ⟨3687978,3959114⟩,
  ⟨3687911,3959051⟩,
  ⟨3687844,3958989⟩,
  ⟨3687778,3958926⟩,
  ⟨3687711,3958864⟩,
  ⟨3687644,3958802⟩,
  ⟨3687577,3958739⟩,
  ⟨3687510,3958677⟩,
  ⟨3687444,3958614⟩,
  ⟨3687377,3958552⟩,
  ⟨3687310,3958490⟩,
  ⟨3687243,3958427⟩,
  ⟨3687177,3958365⟩,
  ⟨3687110,3958303⟩,
  ⟨3687043,3958240⟩,
  ⟨3686977,3958178⟩,
  ⟨3686910,3958116⟩,
  ⟨3686843,3958053⟩,
  ⟨3686776,3957991⟩,
  ⟨3686710,3957929⟩,
  ⟨3686643,3957866⟩,
  ⟨3686576,3957804⟩,
  ⟨3686510,3957742⟩,
  ⟨3686443,3957679⟩,
  ⟨3686376,3957617⟩,
  ⟨3686310,3957555⟩,
  ⟨3686243,3957493⟩,
  ⟨3686177,3957430⟩,
  ⟨3686110,3957368⟩,
  ⟨3686043,3957306⟩
]

theorem screenA268900Block07648_07680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07648 screenA268900Boundary07680 screenA268900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7648 screenA268900Rows07648_07680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07424_07488 : List CellEndpoint := screenA268900Rows07424_07456++screenA268900Rows07456_07488
theorem screenA268900Block07424_07488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07424 screenA268900Boundary07488 screenA268900Rows07424_07488 :=
  screenA268900Block07424_07456.append screenA268900Block07456_07488

def screenA268900Rows07488_07552 : List CellEndpoint := screenA268900Rows07488_07520++screenA268900Rows07520_07552
theorem screenA268900Block07488_07552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07488 screenA268900Boundary07552 screenA268900Rows07488_07552 :=
  screenA268900Block07488_07520.append screenA268900Block07520_07552

def screenA268900Rows07424_07552 : List CellEndpoint := screenA268900Rows07424_07488++screenA268900Rows07488_07552
theorem screenA268900Block07424_07552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07424 screenA268900Boundary07552 screenA268900Rows07424_07552 :=
  screenA268900Block07424_07488.append screenA268900Block07488_07552

def screenA268900Rows07552_07616 : List CellEndpoint := screenA268900Rows07552_07584++screenA268900Rows07584_07616
theorem screenA268900Block07552_07616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07552 screenA268900Boundary07616 screenA268900Rows07552_07616 :=
  screenA268900Block07552_07584.append screenA268900Block07584_07616

def screenA268900Rows07616_07680 : List CellEndpoint := screenA268900Rows07616_07648++screenA268900Rows07648_07680
theorem screenA268900Block07616_07680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07616 screenA268900Boundary07680 screenA268900Rows07616_07680 :=
  screenA268900Block07616_07648.append screenA268900Block07648_07680

def screenA268900Rows07552_07680 : List CellEndpoint := screenA268900Rows07552_07616++screenA268900Rows07616_07680
theorem screenA268900Block07552_07680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07552 screenA268900Boundary07680 screenA268900Rows07552_07680 :=
  screenA268900Block07552_07616.append screenA268900Block07616_07680

def screenA268900Rows07424_07680 : List CellEndpoint := screenA268900Rows07424_07552++screenA268900Rows07552_07680
theorem screenA268900Block07424_07680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07424 screenA268900Boundary07680 screenA268900Rows07424_07680 :=
  screenA268900Block07424_07552.append screenA268900Block07552_07680

end V8.RealModel.ScreenGrid
