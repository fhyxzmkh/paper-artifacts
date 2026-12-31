import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows02560_02592 : List CellEndpoint := [
  ⟨4082075,4330656⟩,
  ⟨4081893,4330484⟩,
  ⟨4081712,4330312⟩,
  ⟨4081531,4330140⟩,
  ⟨4081349,4329968⟩,
  ⟨4081168,4329797⟩,
  ⟨4080987,4329625⟩,
  ⟨4080806,4329453⟩,
  ⟨4080625,4329282⟩,
  ⟨4080444,4329110⟩,
  ⟨4080263,4328939⟩,
  ⟨4080083,4328767⟩,
  ⟨4079902,4328596⟩,
  ⟨4079721,4328425⟩,
  ⟨4079541,4328254⟩,
  ⟨4079360,4328083⟩,
  ⟨4079180,4327912⟩,
  ⟨4078999,4327740⟩,
  ⟨4078819,4327570⟩,
  ⟨4078639,4327399⟩,
  ⟨4078458,4327228⟩,
  ⟨4078278,4327057⟩,
  ⟨4078098,4326886⟩,
  ⟨4077918,4326716⟩,
  ⟨4077738,4326545⟩,
  ⟨4077558,4326375⟩,
  ⟨4077378,4326204⟩,
  ⟨4077199,4326034⟩,
  ⟨4077019,4325863⟩,
  ⟨4076839,4325693⟩,
  ⟨4076660,4325523⟩,
  ⟨4076480,4325353⟩
]

theorem screenA156000Block02560_02592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02560 screenA156000Boundary02592 screenA156000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2560 screenA156000Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02592_02624 : List CellEndpoint := [
  ⟨4076301,4325182⟩,
  ⟨4076121,4325012⟩,
  ⟨4075942,4324842⟩,
  ⟨4075763,4324672⟩,
  ⟨4075583,4324503⟩,
  ⟨4075404,4324333⟩,
  ⟨4075225,4324163⟩,
  ⟨4075046,4323993⟩,
  ⟨4074867,4323824⟩,
  ⟨4074688,4323654⟩,
  ⟨4074509,4323485⟩,
  ⟨4074330,4323315⟩,
  ⟨4074152,4323146⟩,
  ⟨4073973,4322976⟩,
  ⟨4073794,4322807⟩,
  ⟨4073616,4322638⟩,
  ⟨4073437,4322469⟩,
  ⟨4073259,4322300⟩,
  ⟨4073081,4322130⟩,
  ⟨4072902,4321961⟩,
  ⟨4072724,4321793⟩,
  ⟨4072546,4321624⟩,
  ⟨4072368,4321455⟩,
  ⟨4072190,4321286⟩,
  ⟨4072012,4321117⟩,
  ⟨4071834,4320949⟩,
  ⟨4071656,4320780⟩,
  ⟨4071478,4320612⟩,
  ⟨4071300,4320443⟩,
  ⟨4071123,4320275⟩,
  ⟨4070945,4320106⟩,
  ⟨4070768,4319938⟩
]

theorem screenA156000Block02592_02624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02592 screenA156000Boundary02624 screenA156000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2592 screenA156000Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02624_02656 : List CellEndpoint := [
  ⟨4070590,4319770⟩,
  ⟨4070413,4319602⟩,
  ⟨4070235,4319434⟩,
  ⟨4070058,4319266⟩,
  ⟨4069881,4319098⟩,
  ⟨4069703,4318930⟩,
  ⟨4069526,4318762⟩,
  ⟨4069349,4318594⟩,
  ⟨4069172,4318426⟩,
  ⟨4068995,4318258⟩,
  ⟨4068818,4318091⟩,
  ⟨4068641,4317923⟩,
  ⟨4068465,4317756⟩,
  ⟨4068288,4317588⟩,
  ⟨4068111,4317421⟩,
  ⟨4067935,4317253⟩,
  ⟨4067758,4317086⟩,
  ⟨4067582,4316919⟩,
  ⟨4067405,4316752⟩,
  ⟨4067229,4316584⟩,
  ⟨4067052,4316417⟩,
  ⟨4066876,4316250⟩,
  ⟨4066700,4316083⟩,
  ⟨4066524,4315916⟩,
  ⟨4066348,4315750⟩,
  ⟨4066172,4315583⟩,
  ⟨4065996,4315416⟩,
  ⟨4065820,4315249⟩,
  ⟨4065644,4315083⟩,
  ⟨4065468,4314916⟩,
  ⟨4065293,4314750⟩,
  ⟨4065117,4314583⟩
]

theorem screenA156000Block02624_02656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02624 screenA156000Boundary02656 screenA156000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2624 screenA156000Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02656_02688 : List CellEndpoint := [
  ⟨4064941,4314417⟩,
  ⟨4064766,4314250⟩,
  ⟨4064590,4314084⟩,
  ⟨4064415,4313918⟩,
  ⟨4064240,4313752⟩,
  ⟨4064064,4313586⟩,
  ⟨4063889,4313420⟩,
  ⟨4063714,4313254⟩,
  ⟨4063539,4313088⟩,
  ⟨4063364,4312922⟩,
  ⟨4063189,4312756⟩,
  ⟨4063014,4312590⟩,
  ⟨4062839,4312424⟩,
  ⟨4062664,4312259⟩,
  ⟨4062489,4312093⟩,
  ⟨4062315,4311928⟩,
  ⟨4062140,4311762⟩,
  ⟨4061965,4311597⟩,
  ⟨4061791,4311431⟩,
  ⟨4061616,4311266⟩,
  ⟨4061442,4311101⟩,
  ⟨4061268,4310936⟩,
  ⟨4061093,4310770⟩,
  ⟨4060919,4310605⟩,
  ⟨4060745,4310440⟩,
  ⟨4060571,4310275⟩,
  ⟨4060397,4310110⟩,
  ⟨4060223,4309945⟩,
  ⟨4060049,4309781⟩,
  ⟨4059875,4309616⟩,
  ⟨4059701,4309451⟩,
  ⟨4059527,4309286⟩
]

theorem screenA156000Block02656_02688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02656 screenA156000Boundary02688 screenA156000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2656 screenA156000Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02688_02720 : List CellEndpoint := [
  ⟨4059354,4309122⟩,
  ⟨4059180,4308957⟩,
  ⟨4059006,4308793⟩,
  ⟨4058833,4308628⟩,
  ⟨4058659,4308464⟩,
  ⟨4058486,4308300⟩,
  ⟨4058312,4308135⟩,
  ⟨4058139,4307971⟩,
  ⟨4057966,4307807⟩,
  ⟨4057793,4307643⟩,
  ⟨4057620,4307479⟩,
  ⟨4057446,4307315⟩,
  ⟨4057273,4307151⟩,
  ⟨4057100,4306987⟩,
  ⟨4056928,4306823⟩,
  ⟨4056755,4306660⟩,
  ⟨4056582,4306496⟩,
  ⟨4056409,4306332⟩,
  ⟨4056236,4306169⟩,
  ⟨4056064,4306005⟩,
  ⟨4055891,4305841⟩,
  ⟨4055719,4305678⟩,
  ⟨4055546,4305515⟩,
  ⟨4055374,4305351⟩,
  ⟨4055202,4305188⟩,
  ⟨4055029,4305025⟩,
  ⟨4054857,4304862⟩,
  ⟨4054685,4304699⟩,
  ⟨4054513,4304535⟩,
  ⟨4054341,4304372⟩,
  ⟨4054169,4304209⟩,
  ⟨4053997,4304047⟩
]

theorem screenA156000Block02688_02720 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02688 screenA156000Boundary02720 screenA156000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2688 screenA156000Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02720_02752 : List CellEndpoint := [
  ⟨4053825,4303884⟩,
  ⟨4053653,4303721⟩,
  ⟨4053481,4303558⟩,
  ⟨4053310,4303396⟩,
  ⟨4053138,4303233⟩,
  ⟨4052966,4303070⟩,
  ⟨4052795,4302908⟩,
  ⟨4052623,4302745⟩,
  ⟨4052452,4302583⟩,
  ⟨4052280,4302421⟩,
  ⟨4052109,4302258⟩,
  ⟨4051938,4302096⟩,
  ⟨4051767,4301934⟩,
  ⟨4051595,4301772⟩,
  ⟨4051424,4301610⟩,
  ⟨4051253,4301448⟩,
  ⟨4051082,4301286⟩,
  ⟨4050911,4301124⟩,
  ⟨4050741,4300962⟩,
  ⟨4050570,4300800⟩,
  ⟨4050399,4300638⟩,
  ⟨4050228,4300477⟩,
  ⟨4050058,4300315⟩,
  ⟨4049887,4300153⟩,
  ⟨4049716,4299992⟩,
  ⟨4049546,4299830⟩,
  ⟨4049376,4299669⟩,
  ⟨4049205,4299507⟩,
  ⟨4049035,4299346⟩,
  ⟨4048865,4299185⟩,
  ⟨4048694,4299023⟩,
  ⟨4048524,4298862⟩
]

theorem screenA156000Block02720_02752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02720 screenA156000Boundary02752 screenA156000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2720 screenA156000Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02752_02784 : List CellEndpoint := [
  ⟨4048354,4298701⟩,
  ⟨4048184,4298540⟩,
  ⟨4048014,4298379⟩,
  ⟨4047844,4298218⟩,
  ⟨4047674,4298057⟩,
  ⟨4047504,4297896⟩,
  ⟨4047335,4297736⟩,
  ⟨4047165,4297575⟩,
  ⟨4046995,4297414⟩,
  ⟨4046826,4297253⟩,
  ⟨4046656,4297093⟩,
  ⟨4046487,4296932⟩,
  ⟨4046317,4296772⟩,
  ⟨4046148,4296611⟩,
  ⟨4045979,4296451⟩,
  ⟨4045809,4296291⟩,
  ⟨4045640,4296130⟩,
  ⟨4045471,4295970⟩,
  ⟨4045302,4295810⟩,
  ⟨4045133,4295650⟩,
  ⟨4044964,4295490⟩,
  ⟨4044795,4295330⟩,
  ⟨4044626,4295170⟩,
  ⟨4044457,4295010⟩,
  ⟨4044288,4294850⟩,
  ⟨4044120,4294690⟩,
  ⟨4043951,4294530⟩,
  ⟨4043782,4294371⟩,
  ⟨4043614,4294211⟩,
  ⟨4043445,4294051⟩,
  ⟨4043277,4293892⟩,
  ⟨4043108,4293732⟩
]

theorem screenA156000Block02752_02784 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02752 screenA156000Boundary02784 screenA156000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2752 screenA156000Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02784_02816 : List CellEndpoint := [
  ⟨4042940,4293573⟩,
  ⟨4042772,4293414⟩,
  ⟨4042603,4293254⟩,
  ⟨4042435,4293095⟩,
  ⟨4042267,4292936⟩,
  ⟨4042099,4292776⟩,
  ⟨4041931,4292617⟩,
  ⟨4041763,4292458⟩,
  ⟨4041595,4292299⟩,
  ⟨4041427,4292140⟩,
  ⟨4041260,4291981⟩,
  ⟨4041092,4291822⟩,
  ⟨4040924,4291664⟩,
  ⟨4040756,4291505⟩,
  ⟨4040589,4291346⟩,
  ⟨4040421,4291187⟩,
  ⟨4040254,4291029⟩,
  ⟨4040086,4290870⟩,
  ⟨4039919,4290712⟩,
  ⟨4039752,4290553⟩,
  ⟨4039584,4290395⟩,
  ⟨4039417,4290236⟩,
  ⟨4039250,4290078⟩,
  ⟨4039083,4289920⟩,
  ⟨4038916,4289762⟩,
  ⟨4038749,4289603⟩,
  ⟨4038582,4289445⟩,
  ⟨4038415,4289287⟩,
  ⟨4038248,4289129⟩,
  ⟨4038081,4288971⟩,
  ⟨4037915,4288813⟩,
  ⟨4037748,4288656⟩
]

theorem screenA156000Block02784_02816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02784 screenA156000Boundary02816 screenA156000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2784 screenA156000Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02816_02848 : List CellEndpoint := [
  ⟨4037581,4288498⟩,
  ⟨4037415,4288340⟩,
  ⟨4037248,4288182⟩,
  ⟨4037082,4288025⟩,
  ⟨4036915,4287867⟩,
  ⟨4036749,4287709⟩,
  ⟨4036583,4287552⟩,
  ⟨4036416,4287395⟩,
  ⟨4036250,4287237⟩,
  ⟨4036084,4287080⟩,
  ⟨4035918,4286922⟩,
  ⟨4035752,4286765⟩,
  ⟨4035586,4286608⟩,
  ⟨4035420,4286451⟩,
  ⟨4035254,4286294⟩,
  ⟨4035088,4286137⟩,
  ⟨4034922,4285980⟩,
  ⟨4034757,4285823⟩,
  ⟨4034591,4285666⟩,
  ⟨4034425,4285509⟩,
  ⟨4034260,4285352⟩,
  ⟨4034094,4285195⟩,
  ⟨4033929,4285039⟩,
  ⟨4033763,4284882⟩,
  ⟨4033598,4284726⟩,
  ⟨4033433,4284569⟩,
  ⟨4033267,4284412⟩,
  ⟨4033102,4284256⟩,
  ⟨4032937,4284100⟩,
  ⟨4032772,4283943⟩,
  ⟨4032607,4283787⟩,
  ⟨4032442,4283631⟩
]

theorem screenA156000Block02816_02848 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02816 screenA156000Boundary02848 screenA156000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2816 screenA156000Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02848_02880 : List CellEndpoint := [
  ⟨4032277,4283475⟩,
  ⟨4032112,4283318⟩,
  ⟨4031947,4283162⟩,
  ⟨4031782,4283006⟩,
  ⟨4031618,4282850⟩,
  ⟨4031453,4282694⟩,
  ⟨4031288,4282538⟩,
  ⟨4031124,4282383⟩,
  ⟨4030959,4282227⟩,
  ⟨4030795,4282071⟩,
  ⟨4030630,4281915⟩,
  ⟨4030466,4281760⟩,
  ⟨4030301,4281604⟩,
  ⟨4030137,4281448⟩,
  ⟨4029973,4281293⟩,
  ⟨4029809,4281137⟩,
  ⟨4029645,4280982⟩,
  ⟨4029480,4280827⟩,
  ⟨4029316,4280671⟩,
  ⟨4029152,4280516⟩,
  ⟨4028989,4280361⟩,
  ⟨4028825,4280206⟩,
  ⟨4028661,4280051⟩,
  ⟨4028497,4279896⟩,
  ⟨4028333,4279741⟩,
  ⟨4028170,4279586⟩,
  ⟨4028006,4279431⟩,
  ⟨4027842,4279276⟩,
  ⟨4027679,4279121⟩,
  ⟨4027515,4278966⟩,
  ⟨4027352,4278811⟩,
  ⟨4027189,4278657⟩
]

theorem screenA156000Block02848_02880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02848 screenA156000Boundary02880 screenA156000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2848 screenA156000Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02880_02912 : List CellEndpoint := [
  ⟨4027025,4278502⟩,
  ⟨4026862,4278348⟩,
  ⟨4026699,4278193⟩,
  ⟨4026536,4278039⟩,
  ⟨4026373,4277884⟩,
  ⟨4026210,4277730⟩,
  ⟨4026047,4277575⟩,
  ⟨4025884,4277421⟩,
  ⟨4025721,4277267⟩,
  ⟨4025558,4277113⟩,
  ⟨4025395,4276959⟩,
  ⟨4025232,4276804⟩,
  ⟨4025069,4276650⟩,
  ⟨4024907,4276496⟩,
  ⟨4024744,4276342⟩,
  ⟨4024582,4276189⟩,
  ⟨4024419,4276035⟩,
  ⟨4024257,4275881⟩,
  ⟨4024094,4275727⟩,
  ⟨4023932,4275573⟩,
  ⟨4023770,4275420⟩,
  ⟨4023607,4275266⟩,
  ⟨4023445,4275113⟩,
  ⟨4023283,4274959⟩,
  ⟨4023121,4274806⟩,
  ⟨4022959,4274652⟩,
  ⟨4022797,4274499⟩,
  ⟨4022635,4274345⟩,
  ⟨4022473,4274192⟩,
  ⟨4022311,4274039⟩,
  ⟨4022149,4273886⟩,
  ⟨4021988,4273733⟩
]

theorem screenA156000Block02880_02912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02880 screenA156000Boundary02912 screenA156000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2880 screenA156000Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02912_02944 : List CellEndpoint := [
  ⟨4021826,4273580⟩,
  ⟨4021664,4273427⟩,
  ⟨4021503,4273274⟩,
  ⟨4021341,4273121⟩,
  ⟨4021179,4272968⟩,
  ⟨4021018,4272815⟩,
  ⟨4020857,4272662⟩,
  ⟨4020695,4272509⟩,
  ⟨4020534,4272357⟩,
  ⟨4020373,4272204⟩,
  ⟨4020211,4272051⟩,
  ⟨4020050,4271899⟩,
  ⟨4019889,4271746⟩,
  ⟨4019728,4271594⟩,
  ⟨4019567,4271441⟩,
  ⟨4019406,4271289⟩,
  ⟨4019245,4271137⟩,
  ⟨4019084,4270984⟩,
  ⟨4018923,4270832⟩,
  ⟨4018763,4270680⟩,
  ⟨4018602,4270528⟩,
  ⟨4018441,4270376⟩,
  ⟨4018281,4270224⟩,
  ⟨4018120,4270072⟩,
  ⟨4017960,4269920⟩,
  ⟨4017799,4269768⟩,
  ⟨4017639,4269616⟩,
  ⟨4017478,4269464⟩,
  ⟨4017318,4269312⟩,
  ⟨4017158,4269161⟩,
  ⟨4016997,4269009⟩,
  ⟨4016837,4268857⟩
]

theorem screenA156000Block02912_02944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02912 screenA156000Boundary02944 screenA156000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2912 screenA156000Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02944_02976 : List CellEndpoint := [
  ⟨4016677,4268706⟩,
  ⟨4016517,4268554⟩,
  ⟨4016357,4268403⟩,
  ⟨4016197,4268251⟩,
  ⟨4016037,4268100⟩,
  ⟨4015877,4267948⟩,
  ⟨4015717,4267797⟩,
  ⟨4015557,4267646⟩,
  ⟨4015398,4267495⟩,
  ⟨4015238,4267343⟩,
  ⟨4015078,4267192⟩,
  ⟨4014919,4267041⟩,
  ⟨4014759,4266890⟩,
  ⟨4014600,4266739⟩,
  ⟨4014440,4266588⟩,
  ⟨4014281,4266437⟩,
  ⟨4014121,4266287⟩,
  ⟨4013962,4266136⟩,
  ⟨4013803,4265985⟩,
  ⟨4013644,4265834⟩,
  ⟨4013484,4265684⟩,
  ⟨4013325,4265533⟩,
  ⟨4013166,4265383⟩,
  ⟨4013007,4265232⟩,
  ⟨4012848,4265082⟩,
  ⟨4012689,4264931⟩,
  ⟨4012530,4264781⟩,
  ⟨4012372,4264630⟩,
  ⟨4012213,4264480⟩,
  ⟨4012054,4264330⟩,
  ⟨4011895,4264180⟩,
  ⟨4011737,4264030⟩
]

theorem screenA156000Block02944_02976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02944 screenA156000Boundary02976 screenA156000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2944 screenA156000Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02976_03008 : List CellEndpoint := [
  ⟨4011578,4263879⟩,
  ⟨4011420,4263729⟩,
  ⟨4011261,4263579⟩,
  ⟨4011103,4263429⟩,
  ⟨4010944,4263279⟩,
  ⟨4010786,4263130⟩,
  ⟨4010627,4262980⟩,
  ⟨4010469,4262830⟩,
  ⟨4010311,4262680⟩,
  ⟨4010153,4262530⟩,
  ⟨4009995,4262381⟩,
  ⟨4009837,4262231⟩,
  ⟨4009679,4262082⟩,
  ⟨4009521,4261932⟩,
  ⟨4009363,4261783⟩,
  ⟨4009205,4261633⟩,
  ⟨4009047,4261484⟩,
  ⟨4008889,4261335⟩,
  ⟨4008731,4261185⟩,
  ⟨4008574,4261036⟩,
  ⟨4008416,4260887⟩,
  ⟨4008258,4260738⟩,
  ⟨4008101,4260589⟩,
  ⟨4007943,4260439⟩,
  ⟨4007786,4260290⟩,
  ⟨4007628,4260141⟩,
  ⟨4007471,4259993⟩,
  ⟨4007314,4259844⟩,
  ⟨4007156,4259695⟩,
  ⟨4006999,4259546⟩,
  ⟨4006842,4259397⟩,
  ⟨4006685,4259249⟩
]

theorem screenA156000Block02976_03008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02976 screenA156000Boundary03008 screenA156000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 2976 screenA156000Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03008_03040 : List CellEndpoint := [
  ⟨4006528,4259100⟩,
  ⟨4006371,4258951⟩,
  ⟨4006214,4258803⟩,
  ⟨4006057,4258654⟩,
  ⟨4005900,4258506⟩,
  ⟨4005743,4258357⟩,
  ⟨4005586,4258209⟩,
  ⟨4005430,4258061⟩,
  ⟨4005273,4257912⟩,
  ⟨4005116,4257764⟩,
  ⟨4004959,4257616⟩,
  ⟨4004803,4257468⟩,
  ⟨4004646,4257319⟩,
  ⟨4004490,4257171⟩,
  ⟨4004333,4257023⟩,
  ⟨4004177,4256875⟩,
  ⟨4004021,4256727⟩,
  ⟨4003864,4256579⟩,
  ⟨4003708,4256432⟩,
  ⟨4003552,4256284⟩,
  ⟨4003396,4256136⟩,
  ⟨4003240,4255988⟩,
  ⟨4003084,4255841⟩,
  ⟨4002928,4255693⟩,
  ⟨4002772,4255545⟩,
  ⟨4002616,4255398⟩,
  ⟨4002460,4255250⟩,
  ⟨4002304,4255103⟩,
  ⟨4002148,4254955⟩,
  ⟨4001992,4254808⟩,
  ⟨4001837,4254661⟩,
  ⟨4001681,4254513⟩
]

theorem screenA156000Block03008_03040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03008 screenA156000Boundary03040 screenA156000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3008 screenA156000Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03040_03072 : List CellEndpoint := [
  ⟨4001525,4254366⟩,
  ⟨4001370,4254219⟩,
  ⟨4001214,4254072⟩,
  ⟨4001059,4253925⟩,
  ⟨4000903,4253778⟩,
  ⟨4000748,4253631⟩,
  ⟨4000593,4253484⟩,
  ⟨4000437,4253337⟩,
  ⟨4000282,4253190⟩,
  ⟨4000127,4253043⟩,
  ⟨3999972,4252896⟩,
  ⟨3999817,4252749⟩,
  ⟨3999662,4252603⟩,
  ⟨3999507,4252456⟩,
  ⟨3999352,4252309⟩,
  ⟨3999197,4252163⟩,
  ⟨3999042,4252016⟩,
  ⟨3998887,4251870⟩,
  ⟨3998732,4251723⟩,
  ⟨3998577,4251577⟩,
  ⟨3998423,4251430⟩,
  ⟨3998268,4251284⟩,
  ⟨3998113,4251138⟩,
  ⟨3997959,4250992⟩,
  ⟨3997804,4250845⟩,
  ⟨3997650,4250699⟩,
  ⟨3997495,4250553⟩,
  ⟨3997341,4250407⟩,
  ⟨3997187,4250261⟩,
  ⟨3997032,4250115⟩,
  ⟨3996878,4249969⟩,
  ⟨3996724,4249823⟩
]

theorem screenA156000Block03040_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03040 screenA156000Boundary03072 screenA156000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3040 screenA156000Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows02560_02624 : List CellEndpoint := screenA156000Rows02560_02592++screenA156000Rows02592_02624
theorem screenA156000Block02560_02624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02560 screenA156000Boundary02624 screenA156000Rows02560_02624 :=
  screenA156000Block02560_02592.append screenA156000Block02592_02624

def screenA156000Rows02624_02688 : List CellEndpoint := screenA156000Rows02624_02656++screenA156000Rows02656_02688
theorem screenA156000Block02624_02688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02624 screenA156000Boundary02688 screenA156000Rows02624_02688 :=
  screenA156000Block02624_02656.append screenA156000Block02656_02688

def screenA156000Rows02560_02688 : List CellEndpoint := screenA156000Rows02560_02624++screenA156000Rows02624_02688
theorem screenA156000Block02560_02688 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02560 screenA156000Boundary02688 screenA156000Rows02560_02688 :=
  screenA156000Block02560_02624.append screenA156000Block02624_02688

def screenA156000Rows02688_02752 : List CellEndpoint := screenA156000Rows02688_02720++screenA156000Rows02720_02752
theorem screenA156000Block02688_02752 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02688 screenA156000Boundary02752 screenA156000Rows02688_02752 :=
  screenA156000Block02688_02720.append screenA156000Block02720_02752

def screenA156000Rows02752_02816 : List CellEndpoint := screenA156000Rows02752_02784++screenA156000Rows02784_02816
theorem screenA156000Block02752_02816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02752 screenA156000Boundary02816 screenA156000Rows02752_02816 :=
  screenA156000Block02752_02784.append screenA156000Block02784_02816

def screenA156000Rows02688_02816 : List CellEndpoint := screenA156000Rows02688_02752++screenA156000Rows02752_02816
theorem screenA156000Block02688_02816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02688 screenA156000Boundary02816 screenA156000Rows02688_02816 :=
  screenA156000Block02688_02752.append screenA156000Block02752_02816

def screenA156000Rows02560_02816 : List CellEndpoint := screenA156000Rows02560_02688++screenA156000Rows02688_02816
theorem screenA156000Block02560_02816 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02560 screenA156000Boundary02816 screenA156000Rows02560_02816 :=
  screenA156000Block02560_02688.append screenA156000Block02688_02816

def screenA156000Rows02816_02880 : List CellEndpoint := screenA156000Rows02816_02848++screenA156000Rows02848_02880
theorem screenA156000Block02816_02880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02816 screenA156000Boundary02880 screenA156000Rows02816_02880 :=
  screenA156000Block02816_02848.append screenA156000Block02848_02880

def screenA156000Rows02880_02944 : List CellEndpoint := screenA156000Rows02880_02912++screenA156000Rows02912_02944
theorem screenA156000Block02880_02944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02880 screenA156000Boundary02944 screenA156000Rows02880_02944 :=
  screenA156000Block02880_02912.append screenA156000Block02912_02944

def screenA156000Rows02816_02944 : List CellEndpoint := screenA156000Rows02816_02880++screenA156000Rows02880_02944
theorem screenA156000Block02816_02944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02816 screenA156000Boundary02944 screenA156000Rows02816_02944 :=
  screenA156000Block02816_02880.append screenA156000Block02880_02944

def screenA156000Rows02944_03008 : List CellEndpoint := screenA156000Rows02944_02976++screenA156000Rows02976_03008
theorem screenA156000Block02944_03008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02944 screenA156000Boundary03008 screenA156000Rows02944_03008 :=
  screenA156000Block02944_02976.append screenA156000Block02976_03008

def screenA156000Rows03008_03072 : List CellEndpoint := screenA156000Rows03008_03040++screenA156000Rows03040_03072
theorem screenA156000Block03008_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03008 screenA156000Boundary03072 screenA156000Rows03008_03072 :=
  screenA156000Block03008_03040.append screenA156000Block03040_03072

def screenA156000Rows02944_03072 : List CellEndpoint := screenA156000Rows02944_03008++screenA156000Rows03008_03072
theorem screenA156000Block02944_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02944 screenA156000Boundary03072 screenA156000Rows02944_03072 :=
  screenA156000Block02944_03008.append screenA156000Block03008_03072

def screenA156000Rows02816_03072 : List CellEndpoint := screenA156000Rows02816_02944++screenA156000Rows02944_03072
theorem screenA156000Block02816_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02816 screenA156000Boundary03072 screenA156000Rows02816_03072 :=
  screenA156000Block02816_02944.append screenA156000Block02944_03072

def screenA156000Rows02560_03072 : List CellEndpoint := screenA156000Rows02560_02816++screenA156000Rows02816_03072
theorem screenA156000Block02560_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02560 screenA156000Boundary03072 screenA156000Rows02560_03072 :=
  screenA156000Block02560_02816.append screenA156000Block02816_03072

end V8.RealModel.ScreenGrid
