import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows08704_08736 : List CellEndpoint := [
  ⟨3418271,3708265⟩,
  ⟨3418208,3708206⟩,
  ⟨3418144,3708148⟩,
  ⟨3418081,3708090⟩,
  ⟨3418017,3708032⟩,
  ⟨3417954,3707974⟩,
  ⟨3417891,3707916⟩,
  ⟨3417827,3707857⟩,
  ⟨3417764,3707799⟩,
  ⟨3417700,3707741⟩,
  ⟨3417637,3707683⟩,
  ⟨3417574,3707625⟩,
  ⟨3417510,3707567⟩,
  ⟨3417447,3707509⟩,
  ⟨3417383,3707450⟩,
  ⟨3417320,3707392⟩,
  ⟨3417257,3707334⟩,
  ⟨3417193,3707276⟩,
  ⟨3417130,3707218⟩,
  ⟨3417067,3707160⟩,
  ⟨3417003,3707102⟩,
  ⟨3416940,3707044⟩,
  ⟨3416877,3706986⟩,
  ⟨3416813,3706928⟩,
  ⟨3416750,3706870⟩,
  ⟨3416687,3706812⟩,
  ⟨3416623,3706754⟩,
  ⟨3416560,3706695⟩,
  ⟨3416497,3706637⟩,
  ⟨3416434,3706579⟩,
  ⟨3416370,3706521⟩,
  ⟨3416307,3706463⟩
]

theorem screenA130300Block08704_08736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08704 screenA130300Boundary08736 screenA130300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8704 screenA130300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08736_08768 : List CellEndpoint := [
  ⟨3416244,3706405⟩,
  ⟨3416181,3706347⟩,
  ⟨3416117,3706289⟩,
  ⟨3416054,3706231⟩,
  ⟨3415991,3706173⟩,
  ⟨3415928,3706115⟩,
  ⟨3415864,3706057⟩,
  ⟨3415801,3705999⟩,
  ⟨3415738,3705941⟩,
  ⟨3415675,3705883⟩,
  ⟨3415611,3705826⟩,
  ⟨3415548,3705768⟩,
  ⟨3415485,3705710⟩,
  ⟨3415422,3705652⟩,
  ⟨3415359,3705594⟩,
  ⟨3415295,3705536⟩,
  ⟨3415232,3705478⟩,
  ⟨3415169,3705420⟩,
  ⟨3415106,3705362⟩,
  ⟨3415043,3705304⟩,
  ⟨3414980,3705246⟩,
  ⟨3414917,3705188⟩,
  ⟨3414853,3705131⟩,
  ⟨3414790,3705073⟩,
  ⟨3414727,3705015⟩,
  ⟨3414664,3704957⟩,
  ⟨3414601,3704899⟩,
  ⟨3414538,3704841⟩,
  ⟨3414475,3704783⟩,
  ⟨3414412,3704726⟩,
  ⟨3414348,3704668⟩,
  ⟨3414285,3704610⟩
]

theorem screenA130300Block08736_08768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08736 screenA130300Boundary08768 screenA130300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8736 screenA130300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08768_08800 : List CellEndpoint := [
  ⟨3414222,3704552⟩,
  ⟨3414159,3704494⟩,
  ⟨3414096,3704436⟩,
  ⟨3414033,3704379⟩,
  ⟨3413970,3704321⟩,
  ⟨3413907,3704263⟩,
  ⟨3413844,3704205⟩,
  ⟨3413781,3704147⟩,
  ⟨3413718,3704090⟩,
  ⟨3413655,3704032⟩,
  ⟨3413592,3703974⟩,
  ⟨3413529,3703916⟩,
  ⟨3413466,3703859⟩,
  ⟨3413403,3703801⟩,
  ⟨3413340,3703743⟩,
  ⟨3413277,3703685⟩,
  ⟨3413214,3703628⟩,
  ⟨3413151,3703570⟩,
  ⟨3413088,3703512⟩,
  ⟨3413025,3703454⟩,
  ⟨3412962,3703397⟩,
  ⟨3412899,3703339⟩,
  ⟨3412836,3703281⟩,
  ⟨3412773,3703224⟩,
  ⟨3412710,3703166⟩,
  ⟨3412647,3703108⟩,
  ⟨3412584,3703051⟩,
  ⟨3412521,3702993⟩,
  ⟨3412459,3702935⟩,
  ⟨3412396,3702878⟩,
  ⟨3412333,3702820⟩,
  ⟨3412270,3702762⟩
]

theorem screenA130300Block08768_08800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08768 screenA130300Boundary08800 screenA130300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8768 screenA130300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08800_08832 : List CellEndpoint := [
  ⟨3412207,3702705⟩,
  ⟨3412144,3702647⟩,
  ⟨3412081,3702589⟩,
  ⟨3412018,3702532⟩,
  ⟨3411955,3702474⟩,
  ⟨3411893,3702416⟩,
  ⟨3411830,3702359⟩,
  ⟨3411767,3702301⟩,
  ⟨3411704,3702244⟩,
  ⟨3411641,3702186⟩,
  ⟨3411578,3702129⟩,
  ⟨3411516,3702071⟩,
  ⟨3411453,3702013⟩,
  ⟨3411390,3701956⟩,
  ⟨3411327,3701898⟩,
  ⟨3411264,3701841⟩,
  ⟨3411202,3701783⟩,
  ⟨3411139,3701726⟩,
  ⟨3411076,3701668⟩,
  ⟨3411013,3701610⟩,
  ⟨3410950,3701553⟩,
  ⟨3410888,3701495⟩,
  ⟨3410825,3701438⟩,
  ⟨3410762,3701380⟩,
  ⟨3410699,3701323⟩,
  ⟨3410637,3701265⟩,
  ⟨3410574,3701208⟩,
  ⟨3410511,3701150⟩,
  ⟨3410448,3701093⟩,
  ⟨3410386,3701035⟩,
  ⟨3410323,3700978⟩,
  ⟨3410260,3700921⟩
]

theorem screenA130300Block08800_08832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08800 screenA130300Boundary08832 screenA130300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8800 screenA130300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08832_08864 : List CellEndpoint := [
  ⟨3410197,3700863⟩,
  ⟨3410135,3700806⟩,
  ⟨3410072,3700748⟩,
  ⟨3410009,3700691⟩,
  ⟨3409947,3700633⟩,
  ⟨3409884,3700576⟩,
  ⟨3409821,3700518⟩,
  ⟨3409759,3700461⟩,
  ⟨3409696,3700404⟩,
  ⟨3409633,3700346⟩,
  ⟨3409571,3700289⟩,
  ⟨3409508,3700231⟩,
  ⟨3409445,3700174⟩,
  ⟨3409383,3700117⟩,
  ⟨3409320,3700059⟩,
  ⟨3409257,3700002⟩,
  ⟨3409195,3699945⟩,
  ⟨3409132,3699887⟩,
  ⟨3409069,3699830⟩,
  ⟨3409007,3699772⟩,
  ⟨3408944,3699715⟩,
  ⟨3408882,3699658⟩,
  ⟨3408819,3699600⟩,
  ⟨3408756,3699543⟩,
  ⟨3408694,3699486⟩,
  ⟨3408631,3699428⟩,
  ⟨3408569,3699371⟩,
  ⟨3408506,3699314⟩,
  ⟨3408444,3699257⟩,
  ⟨3408381,3699199⟩,
  ⟨3408319,3699142⟩,
  ⟨3408256,3699085⟩
]

theorem screenA130300Block08832_08864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08832 screenA130300Boundary08864 screenA130300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8832 screenA130300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08864_08896 : List CellEndpoint := [
  ⟨3408193,3699027⟩,
  ⟨3408131,3698970⟩,
  ⟨3408068,3698913⟩,
  ⟨3408006,3698856⟩,
  ⟨3407943,3698798⟩,
  ⟨3407881,3698741⟩,
  ⟨3407818,3698684⟩,
  ⟨3407756,3698627⟩,
  ⟨3407693,3698569⟩,
  ⟨3407631,3698512⟩,
  ⟨3407568,3698455⟩,
  ⟨3407506,3698398⟩,
  ⟨3407444,3698341⟩,
  ⟨3407381,3698283⟩,
  ⟨3407319,3698226⟩,
  ⟨3407256,3698169⟩,
  ⟨3407194,3698112⟩,
  ⟨3407131,3698055⟩,
  ⟨3407069,3697997⟩,
  ⟨3407006,3697940⟩,
  ⟨3406944,3697883⟩,
  ⟨3406882,3697826⟩,
  ⟨3406819,3697769⟩,
  ⟨3406757,3697712⟩,
  ⟨3406694,3697654⟩,
  ⟨3406632,3697597⟩,
  ⟨3406570,3697540⟩,
  ⟨3406507,3697483⟩,
  ⟨3406445,3697426⟩,
  ⟨3406383,3697369⟩,
  ⟨3406320,3697312⟩,
  ⟨3406258,3697255⟩
]

theorem screenA130300Block08864_08896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08864 screenA130300Boundary08896 screenA130300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8864 screenA130300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08896_08928 : List CellEndpoint := [
  ⟨3406196,3697198⟩,
  ⟨3406133,3697140⟩,
  ⟨3406071,3697083⟩,
  ⟨3406009,3697026⟩,
  ⟨3405946,3696969⟩,
  ⟨3405884,3696912⟩,
  ⟨3405822,3696855⟩,
  ⟨3405759,3696798⟩,
  ⟨3405697,3696741⟩,
  ⟨3405635,3696684⟩,
  ⟨3405572,3696627⟩,
  ⟨3405510,3696570⟩,
  ⟨3405448,3696513⟩,
  ⟨3405386,3696456⟩,
  ⟨3405323,3696399⟩,
  ⟨3405261,3696342⟩,
  ⟨3405199,3696285⟩,
  ⟨3405137,3696228⟩,
  ⟨3405074,3696171⟩,
  ⟨3405012,3696114⟩,
  ⟨3404950,3696057⟩,
  ⟨3404888,3696000⟩,
  ⟨3404825,3695943⟩,
  ⟨3404763,3695886⟩,
  ⟨3404701,3695829⟩,
  ⟨3404639,3695772⟩,
  ⟨3404577,3695715⟩,
  ⟨3404514,3695658⟩,
  ⟨3404452,3695601⟩,
  ⟨3404390,3695544⟩,
  ⟨3404328,3695487⟩,
  ⟨3404266,3695430⟩
]

theorem screenA130300Block08896_08928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08896 screenA130300Boundary08928 screenA130300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8896 screenA130300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08928_08960 : List CellEndpoint := [
  ⟨3404203,3695373⟩,
  ⟨3404141,3695317⟩,
  ⟨3404079,3695260⟩,
  ⟨3404017,3695203⟩,
  ⟨3403955,3695146⟩,
  ⟨3403893,3695089⟩,
  ⟨3403830,3695032⟩,
  ⟨3403768,3694975⟩,
  ⟨3403706,3694918⟩,
  ⟨3403644,3694861⟩,
  ⟨3403582,3694805⟩,
  ⟨3403520,3694748⟩,
  ⟨3403458,3694691⟩,
  ⟨3403396,3694634⟩,
  ⟨3403334,3694577⟩,
  ⟨3403271,3694520⟩,
  ⟨3403209,3694464⟩,
  ⟨3403147,3694407⟩,
  ⟨3403085,3694350⟩,
  ⟨3403023,3694293⟩,
  ⟨3402961,3694236⟩,
  ⟨3402899,3694180⟩,
  ⟨3402837,3694123⟩,
  ⟨3402775,3694066⟩,
  ⟨3402713,3694009⟩,
  ⟨3402651,3693952⟩,
  ⟨3402589,3693896⟩,
  ⟨3402527,3693839⟩,
  ⟨3402465,3693782⟩,
  ⟨3402403,3693725⟩,
  ⟨3402341,3693669⟩,
  ⟨3402279,3693612⟩
]

theorem screenA130300Block08928_08960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08928 screenA130300Boundary08960 screenA130300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8928 screenA130300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08960_08992 : List CellEndpoint := [
  ⟨3402217,3693555⟩,
  ⟨3402155,3693498⟩,
  ⟨3402093,3693442⟩,
  ⟨3402031,3693385⟩,
  ⟨3401969,3693328⟩,
  ⟨3401907,3693271⟩,
  ⟨3401845,3693215⟩,
  ⟨3401783,3693158⟩,
  ⟨3401721,3693101⟩,
  ⟨3401659,3693045⟩,
  ⟨3401597,3692988⟩,
  ⟨3401535,3692931⟩,
  ⟨3401473,3692875⟩,
  ⟨3401411,3692818⟩,
  ⟨3401349,3692761⟩,
  ⟨3401287,3692705⟩,
  ⟨3401226,3692648⟩,
  ⟨3401164,3692591⟩,
  ⟨3401102,3692535⟩,
  ⟨3401040,3692478⟩,
  ⟨3400978,3692422⟩,
  ⟨3400916,3692365⟩,
  ⟨3400854,3692308⟩,
  ⟨3400792,3692252⟩,
  ⟨3400731,3692195⟩,
  ⟨3400669,3692138⟩,
  ⟨3400607,3692082⟩,
  ⟨3400545,3692025⟩,
  ⟨3400483,3691969⟩,
  ⟨3400421,3691912⟩,
  ⟨3400360,3691856⟩,
  ⟨3400298,3691799⟩
]

theorem screenA130300Block08960_08992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08960 screenA130300Boundary08992 screenA130300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8960 screenA130300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08992_09024 : List CellEndpoint := [
  ⟨3400236,3691742⟩,
  ⟨3400174,3691686⟩,
  ⟨3400112,3691629⟩,
  ⟨3400051,3691573⟩,
  ⟨3399989,3691516⟩,
  ⟨3399927,3691460⟩,
  ⟨3399865,3691403⟩,
  ⟨3399803,3691347⟩,
  ⟨3399742,3691290⟩,
  ⟨3399680,3691234⟩,
  ⟨3399618,3691177⟩,
  ⟨3399556,3691121⟩,
  ⟨3399495,3691064⟩,
  ⟨3399433,3691008⟩,
  ⟨3399371,3690951⟩,
  ⟨3399309,3690895⟩,
  ⟨3399248,3690838⟩,
  ⟨3399186,3690782⟩,
  ⟨3399124,3690725⟩,
  ⟨3399063,3690669⟩,
  ⟨3399001,3690612⟩,
  ⟨3398939,3690556⟩,
  ⟨3398877,3690499⟩,
  ⟨3398816,3690443⟩,
  ⟨3398754,3690387⟩,
  ⟨3398692,3690330⟩,
  ⟨3398631,3690274⟩,
  ⟨3398569,3690217⟩,
  ⟨3398507,3690161⟩,
  ⟨3398446,3690105⟩,
  ⟨3398384,3690048⟩,
  ⟨3398322,3689992⟩
]

theorem screenA130300Block08992_09024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08992 screenA130300Boundary09024 screenA130300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8992 screenA130300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09024_09056 : List CellEndpoint := [
  ⟨3398261,3689935⟩,
  ⟨3398199,3689879⟩,
  ⟨3398138,3689823⟩,
  ⟨3398076,3689766⟩,
  ⟨3398014,3689710⟩,
  ⟨3397953,3689654⟩,
  ⟨3397891,3689597⟩,
  ⟨3397829,3689541⟩,
  ⟨3397768,3689485⟩,
  ⟨3397706,3689428⟩,
  ⟨3397645,3689372⟩,
  ⟨3397583,3689316⟩,
  ⟨3397521,3689259⟩,
  ⟨3397460,3689203⟩,
  ⟨3397398,3689147⟩,
  ⟨3397337,3689090⟩,
  ⟨3397275,3689034⟩,
  ⟨3397214,3688978⟩,
  ⟨3397152,3688921⟩,
  ⟨3397091,3688865⟩,
  ⟨3397029,3688809⟩,
  ⟨3396967,3688753⟩,
  ⟨3396906,3688696⟩,
  ⟨3396844,3688640⟩,
  ⟨3396783,3688584⟩,
  ⟨3396721,3688528⟩,
  ⟨3396660,3688471⟩,
  ⟨3396598,3688415⟩,
  ⟨3396537,3688359⟩,
  ⟨3396475,3688303⟩,
  ⟨3396414,3688246⟩,
  ⟨3396352,3688190⟩
]

theorem screenA130300Block09024_09056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09024 screenA130300Boundary09056 screenA130300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9024 screenA130300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09056_09088 : List CellEndpoint := [
  ⟨3396291,3688134⟩,
  ⟨3396230,3688078⟩,
  ⟨3396168,3688022⟩,
  ⟨3396107,3687965⟩,
  ⟨3396045,3687909⟩,
  ⟨3395984,3687853⟩,
  ⟨3395922,3687797⟩,
  ⟨3395861,3687741⟩,
  ⟨3395799,3687685⟩,
  ⟨3395738,3687628⟩,
  ⟨3395677,3687572⟩,
  ⟨3395615,3687516⟩,
  ⟨3395554,3687460⟩,
  ⟨3395492,3687404⟩,
  ⟨3395431,3687348⟩,
  ⟨3395370,3687292⟩,
  ⟨3395308,3687235⟩,
  ⟨3395247,3687179⟩,
  ⟨3395185,3687123⟩,
  ⟨3395124,3687067⟩,
  ⟨3395063,3687011⟩,
  ⟨3395001,3686955⟩,
  ⟨3394940,3686899⟩,
  ⟨3394879,3686843⟩,
  ⟨3394817,3686787⟩,
  ⟨3394756,3686731⟩,
  ⟨3394695,3686674⟩,
  ⟨3394633,3686618⟩,
  ⟨3394572,3686562⟩,
  ⟨3394511,3686506⟩,
  ⟨3394449,3686450⟩,
  ⟨3394388,3686394⟩
]

theorem screenA130300Block09056_09088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09056 screenA130300Boundary09088 screenA130300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9056 screenA130300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09088_09120 : List CellEndpoint := [
  ⟨3394327,3686338⟩,
  ⟨3394266,3686282⟩,
  ⟨3394204,3686226⟩,
  ⟨3394143,3686170⟩,
  ⟨3394082,3686114⟩,
  ⟨3394020,3686058⟩,
  ⟨3393959,3686002⟩,
  ⟨3393898,3685946⟩,
  ⟨3393837,3685890⟩,
  ⟨3393775,3685834⟩,
  ⟨3393714,3685778⟩,
  ⟨3393653,3685722⟩,
  ⟨3393592,3685666⟩,
  ⟨3393531,3685610⟩,
  ⟨3393469,3685554⟩,
  ⟨3393408,3685498⟩,
  ⟨3393347,3685442⟩,
  ⟨3393286,3685386⟩,
  ⟨3393224,3685330⟩,
  ⟨3393163,3685275⟩,
  ⟨3393102,3685219⟩,
  ⟨3393041,3685163⟩,
  ⟨3392980,3685107⟩,
  ⟨3392919,3685051⟩,
  ⟨3392857,3684995⟩,
  ⟨3392796,3684939⟩,
  ⟨3392735,3684883⟩,
  ⟨3392674,3684827⟩,
  ⟨3392613,3684771⟩,
  ⟨3392552,3684715⟩,
  ⟨3392490,3684660⟩,
  ⟨3392429,3684604⟩
]

theorem screenA130300Block09088_09120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09088 screenA130300Boundary09120 screenA130300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9088 screenA130300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09120_09152 : List CellEndpoint := [
  ⟨3392368,3684548⟩,
  ⟨3392307,3684492⟩,
  ⟨3392246,3684436⟩,
  ⟨3392185,3684380⟩,
  ⟨3392124,3684324⟩,
  ⟨3392063,3684269⟩,
  ⟨3392002,3684213⟩,
  ⟨3391941,3684157⟩,
  ⟨3391879,3684101⟩,
  ⟨3391818,3684045⟩,
  ⟨3391757,3683990⟩,
  ⟨3391696,3683934⟩,
  ⟨3391635,3683878⟩,
  ⟨3391574,3683822⟩,
  ⟨3391513,3683766⟩,
  ⟨3391452,3683711⟩,
  ⟨3391391,3683655⟩,
  ⟨3391330,3683599⟩,
  ⟨3391269,3683543⟩,
  ⟨3391208,3683487⟩,
  ⟨3391147,3683432⟩,
  ⟨3391086,3683376⟩,
  ⟨3391025,3683320⟩,
  ⟨3390964,3683265⟩,
  ⟨3390903,3683209⟩,
  ⟨3390842,3683153⟩,
  ⟨3390781,3683097⟩,
  ⟨3390720,3683042⟩,
  ⟨3390659,3682986⟩,
  ⟨3390598,3682930⟩,
  ⟨3390537,3682874⟩,
  ⟨3390476,3682819⟩
]

theorem screenA130300Block09120_09152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09120 screenA130300Boundary09152 screenA130300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9120 screenA130300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09152_09184 : List CellEndpoint := [
  ⟨3390415,3682763⟩,
  ⟨3390354,3682707⟩,
  ⟨3390293,3682652⟩,
  ⟨3390232,3682596⟩,
  ⟨3390171,3682540⟩,
  ⟨3390110,3682485⟩,
  ⟨3390049,3682429⟩,
  ⟨3389989,3682373⟩,
  ⟨3389928,3682318⟩,
  ⟨3389867,3682262⟩,
  ⟨3389806,3682206⟩,
  ⟨3389745,3682151⟩,
  ⟨3389684,3682095⟩,
  ⟨3389623,3682040⟩,
  ⟨3389562,3681984⟩,
  ⟨3389501,3681928⟩,
  ⟨3389441,3681873⟩,
  ⟨3389380,3681817⟩,
  ⟨3389319,3681762⟩,
  ⟨3389258,3681706⟩,
  ⟨3389197,3681650⟩,
  ⟨3389136,3681595⟩,
  ⟨3389076,3681539⟩,
  ⟨3389015,3681484⟩,
  ⟨3388954,3681428⟩,
  ⟨3388893,3681373⟩,
  ⟨3388832,3681317⟩,
  ⟨3388771,3681261⟩,
  ⟨3388711,3681206⟩,
  ⟨3388650,3681150⟩,
  ⟨3388589,3681095⟩,
  ⟨3388528,3681039⟩
]

theorem screenA130300Block09152_09184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09152 screenA130300Boundary09184 screenA130300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9152 screenA130300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09184_09216 : List CellEndpoint := [
  ⟨3388467,3680984⟩,
  ⟨3388407,3680928⟩,
  ⟨3388346,3680873⟩,
  ⟨3388285,3680817⟩,
  ⟨3388224,3680762⟩,
  ⟨3388164,3680706⟩,
  ⟨3388103,3680651⟩,
  ⟨3388042,3680595⟩,
  ⟨3387981,3680540⟩,
  ⟨3387921,3680484⟩,
  ⟨3387860,3680429⟩,
  ⟨3387799,3680373⟩,
  ⟨3387738,3680318⟩,
  ⟨3387678,3680262⟩,
  ⟨3387617,3680207⟩,
  ⟨3387556,3680152⟩,
  ⟨3387496,3680096⟩,
  ⟨3387435,3680041⟩,
  ⟨3387374,3679985⟩,
  ⟨3387313,3679930⟩,
  ⟨3387253,3679874⟩,
  ⟨3387192,3679819⟩,
  ⟨3387131,3679764⟩,
  ⟨3387071,3679708⟩,
  ⟨3387010,3679653⟩,
  ⟨3386949,3679597⟩,
  ⟨3386889,3679542⟩,
  ⟨3386828,3679487⟩,
  ⟨3386767,3679431⟩,
  ⟨3386707,3679376⟩,
  ⟨3386646,3679321⟩,
  ⟨3386586,3679265⟩
]

theorem screenA130300Block09184_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09184 screenA130300Boundary09216 screenA130300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9184 screenA130300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08704_08768 : List CellEndpoint := screenA130300Rows08704_08736++screenA130300Rows08736_08768
theorem screenA130300Block08704_08768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08704 screenA130300Boundary08768 screenA130300Rows08704_08768 :=
  screenA130300Block08704_08736.append screenA130300Block08736_08768

def screenA130300Rows08768_08832 : List CellEndpoint := screenA130300Rows08768_08800++screenA130300Rows08800_08832
theorem screenA130300Block08768_08832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08768 screenA130300Boundary08832 screenA130300Rows08768_08832 :=
  screenA130300Block08768_08800.append screenA130300Block08800_08832

def screenA130300Rows08704_08832 : List CellEndpoint := screenA130300Rows08704_08768++screenA130300Rows08768_08832
theorem screenA130300Block08704_08832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08704 screenA130300Boundary08832 screenA130300Rows08704_08832 :=
  screenA130300Block08704_08768.append screenA130300Block08768_08832

def screenA130300Rows08832_08896 : List CellEndpoint := screenA130300Rows08832_08864++screenA130300Rows08864_08896
theorem screenA130300Block08832_08896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08832 screenA130300Boundary08896 screenA130300Rows08832_08896 :=
  screenA130300Block08832_08864.append screenA130300Block08864_08896

def screenA130300Rows08896_08960 : List CellEndpoint := screenA130300Rows08896_08928++screenA130300Rows08928_08960
theorem screenA130300Block08896_08960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08896 screenA130300Boundary08960 screenA130300Rows08896_08960 :=
  screenA130300Block08896_08928.append screenA130300Block08928_08960

def screenA130300Rows08832_08960 : List CellEndpoint := screenA130300Rows08832_08896++screenA130300Rows08896_08960
theorem screenA130300Block08832_08960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08832 screenA130300Boundary08960 screenA130300Rows08832_08960 :=
  screenA130300Block08832_08896.append screenA130300Block08896_08960

def screenA130300Rows08704_08960 : List CellEndpoint := screenA130300Rows08704_08832++screenA130300Rows08832_08960
theorem screenA130300Block08704_08960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08704 screenA130300Boundary08960 screenA130300Rows08704_08960 :=
  screenA130300Block08704_08832.append screenA130300Block08832_08960

def screenA130300Rows08960_09024 : List CellEndpoint := screenA130300Rows08960_08992++screenA130300Rows08992_09024
theorem screenA130300Block08960_09024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08960 screenA130300Boundary09024 screenA130300Rows08960_09024 :=
  screenA130300Block08960_08992.append screenA130300Block08992_09024

def screenA130300Rows09024_09088 : List CellEndpoint := screenA130300Rows09024_09056++screenA130300Rows09056_09088
theorem screenA130300Block09024_09088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09024 screenA130300Boundary09088 screenA130300Rows09024_09088 :=
  screenA130300Block09024_09056.append screenA130300Block09056_09088

def screenA130300Rows08960_09088 : List CellEndpoint := screenA130300Rows08960_09024++screenA130300Rows09024_09088
theorem screenA130300Block08960_09088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08960 screenA130300Boundary09088 screenA130300Rows08960_09088 :=
  screenA130300Block08960_09024.append screenA130300Block09024_09088

def screenA130300Rows09088_09152 : List CellEndpoint := screenA130300Rows09088_09120++screenA130300Rows09120_09152
theorem screenA130300Block09088_09152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09088 screenA130300Boundary09152 screenA130300Rows09088_09152 :=
  screenA130300Block09088_09120.append screenA130300Block09120_09152

def screenA130300Rows09152_09216 : List CellEndpoint := screenA130300Rows09152_09184++screenA130300Rows09184_09216
theorem screenA130300Block09152_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09152 screenA130300Boundary09216 screenA130300Rows09152_09216 :=
  screenA130300Block09152_09184.append screenA130300Block09184_09216

def screenA130300Rows09088_09216 : List CellEndpoint := screenA130300Rows09088_09152++screenA130300Rows09152_09216
theorem screenA130300Block09088_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09088 screenA130300Boundary09216 screenA130300Rows09088_09216 :=
  screenA130300Block09088_09152.append screenA130300Block09152_09216

def screenA130300Rows08960_09216 : List CellEndpoint := screenA130300Rows08960_09088++screenA130300Rows09088_09216
theorem screenA130300Block08960_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08960 screenA130300Boundary09216 screenA130300Rows08960_09216 :=
  screenA130300Block08960_09088.append screenA130300Block09088_09216

def screenA130300Rows08704_09216 : List CellEndpoint := screenA130300Rows08704_08960++screenA130300Rows08960_09216
theorem screenA130300Block08704_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08704 screenA130300Boundary09216 screenA130300Rows08704_09216 :=
  screenA130300Block08704_08960.append screenA130300Block08960_09216

end V8.RealModel.ScreenGrid
