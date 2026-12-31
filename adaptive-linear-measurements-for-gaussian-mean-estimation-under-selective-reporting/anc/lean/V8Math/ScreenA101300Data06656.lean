import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows06656_06688 : List CellEndpoint := [
  ⟨3491975,3775859⟩,
  ⟨3491894,3775784⟩,
  ⟨3491813,3775709⟩,
  ⟨3491733,3775635⟩,
  ⟨3491652,3775560⟩,
  ⟨3491571,3775485⟩,
  ⟨3491491,3775410⟩,
  ⟨3491410,3775335⟩,
  ⟨3491330,3775260⟩,
  ⟨3491249,3775186⟩,
  ⟨3491168,3775111⟩,
  ⟨3491088,3775036⟩,
  ⟨3491007,3774961⟩,
  ⟨3490927,3774886⟩,
  ⟨3490846,3774812⟩,
  ⟨3490765,3774737⟩,
  ⟨3490685,3774662⟩,
  ⟨3490604,3774588⟩,
  ⟨3490524,3774513⟩,
  ⟨3490443,3774438⟩,
  ⟨3490363,3774363⟩,
  ⟨3490282,3774289⟩,
  ⟨3490202,3774214⟩,
  ⟨3490121,3774139⟩,
  ⟨3490041,3774065⟩,
  ⟨3489961,3773990⟩,
  ⟨3489880,3773915⟩,
  ⟨3489800,3773841⟩,
  ⟨3489719,3773766⟩,
  ⟨3489639,3773692⟩,
  ⟨3489558,3773617⟩,
  ⟨3489478,3773542⟩
]

theorem screenA101300Block06656_06688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06656 screenA101300Boundary06688 screenA101300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6656 screenA101300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06688_06720 : List CellEndpoint := [
  ⟨3489398,3773468⟩,
  ⟨3489317,3773393⟩,
  ⟨3489237,3773319⟩,
  ⟨3489157,3773244⟩,
  ⟨3489076,3773170⟩,
  ⟨3488996,3773095⟩,
  ⟨3488916,3773021⟩,
  ⟨3488835,3772946⟩,
  ⟨3488755,3772872⟩,
  ⟨3488675,3772797⟩,
  ⟨3488594,3772723⟩,
  ⟨3488514,3772648⟩,
  ⟨3488434,3772574⟩,
  ⟨3488354,3772499⟩,
  ⟨3488274,3772425⟩,
  ⟨3488193,3772350⟩,
  ⟨3488113,3772276⟩,
  ⟨3488033,3772202⟩,
  ⟨3487953,3772127⟩,
  ⟨3487872,3772053⟩,
  ⟨3487792,3771978⟩,
  ⟨3487712,3771904⟩,
  ⟨3487632,3771830⟩,
  ⟨3487552,3771755⟩,
  ⟨3487472,3771681⟩,
  ⟨3487392,3771607⟩,
  ⟨3487311,3771532⟩,
  ⟨3487231,3771458⟩,
  ⟨3487151,3771384⟩,
  ⟨3487071,3771309⟩,
  ⟨3486991,3771235⟩,
  ⟨3486911,3771161⟩
]

theorem screenA101300Block06688_06720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06688 screenA101300Boundary06720 screenA101300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6688 screenA101300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06720_06752 : List CellEndpoint := [
  ⟨3486831,3771087⟩,
  ⟨3486751,3771012⟩,
  ⟨3486671,3770938⟩,
  ⟨3486591,3770864⟩,
  ⟨3486511,3770790⟩,
  ⟨3486431,3770715⟩,
  ⟨3486351,3770641⟩,
  ⟨3486271,3770567⟩,
  ⟨3486191,3770493⟩,
  ⟨3486111,3770419⟩,
  ⟨3486031,3770344⟩,
  ⟨3485951,3770270⟩,
  ⟨3485871,3770196⟩,
  ⟨3485791,3770122⟩,
  ⟨3485711,3770048⟩,
  ⟨3485631,3769974⟩,
  ⟨3485552,3769900⟩,
  ⟨3485472,3769826⟩,
  ⟨3485392,3769751⟩,
  ⟨3485312,3769677⟩,
  ⟨3485232,3769603⟩,
  ⟨3485152,3769529⟩,
  ⟨3485072,3769455⟩,
  ⟨3484993,3769381⟩,
  ⟨3484913,3769307⟩,
  ⟨3484833,3769233⟩,
  ⟨3484753,3769159⟩,
  ⟨3484673,3769085⟩,
  ⟨3484594,3769011⟩,
  ⟨3484514,3768937⟩,
  ⟨3484434,3768863⟩,
  ⟨3484354,3768789⟩
]

theorem screenA101300Block06720_06752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06720 screenA101300Boundary06752 screenA101300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6720 screenA101300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06752_06784 : List CellEndpoint := [
  ⟨3484275,3768715⟩,
  ⟨3484195,3768641⟩,
  ⟨3484115,3768567⟩,
  ⟨3484035,3768493⟩,
  ⟨3483956,3768420⟩,
  ⟨3483876,3768346⟩,
  ⟨3483796,3768272⟩,
  ⟨3483717,3768198⟩,
  ⟨3483637,3768124⟩,
  ⟨3483557,3768050⟩,
  ⟨3483478,3767976⟩,
  ⟨3483398,3767902⟩,
  ⟨3483318,3767829⟩,
  ⟨3483239,3767755⟩,
  ⟨3483159,3767681⟩,
  ⟨3483080,3767607⟩,
  ⟨3483000,3767533⟩,
  ⟨3482921,3767459⟩,
  ⟨3482841,3767386⟩,
  ⟨3482761,3767312⟩,
  ⟨3482682,3767238⟩,
  ⟨3482602,3767164⟩,
  ⟨3482523,3767091⟩,
  ⟨3482443,3767017⟩,
  ⟨3482364,3766943⟩,
  ⟨3482284,3766870⟩,
  ⟨3482205,3766796⟩,
  ⟨3482125,3766722⟩,
  ⟨3482046,3766648⟩,
  ⟨3481966,3766575⟩,
  ⟨3481887,3766501⟩,
  ⟨3481808,3766427⟩
]

theorem screenA101300Block06752_06784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06752 screenA101300Boundary06784 screenA101300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6752 screenA101300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06784_06816 : List CellEndpoint := [
  ⟨3481728,3766354⟩,
  ⟨3481649,3766280⟩,
  ⟨3481569,3766207⟩,
  ⟨3481490,3766133⟩,
  ⟨3481410,3766059⟩,
  ⟨3481331,3765986⟩,
  ⟨3481252,3765912⟩,
  ⟨3481172,3765839⟩,
  ⟨3481093,3765765⟩,
  ⟨3481014,3765691⟩,
  ⟨3480934,3765618⟩,
  ⟨3480855,3765544⟩,
  ⟨3480776,3765471⟩,
  ⟨3480696,3765397⟩,
  ⟨3480617,3765324⟩,
  ⟨3480538,3765250⟩,
  ⟨3480459,3765177⟩,
  ⟨3480379,3765103⟩,
  ⟨3480300,3765030⟩,
  ⟨3480221,3764956⟩,
  ⟨3480142,3764883⟩,
  ⟨3480062,3764809⟩,
  ⟨3479983,3764736⟩,
  ⟨3479904,3764663⟩,
  ⟨3479825,3764589⟩,
  ⟨3479746,3764516⟩,
  ⟨3479666,3764442⟩,
  ⟨3479587,3764369⟩,
  ⟨3479508,3764296⟩,
  ⟨3479429,3764222⟩,
  ⟨3479350,3764149⟩,
  ⟨3479271,3764076⟩
]

theorem screenA101300Block06784_06816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06784 screenA101300Boundary06816 screenA101300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6784 screenA101300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06816_06848 : List CellEndpoint := [
  ⟨3479192,3764002⟩,
  ⟨3479113,3763929⟩,
  ⟨3479033,3763856⟩,
  ⟨3478954,3763782⟩,
  ⟨3478875,3763709⟩,
  ⟨3478796,3763636⟩,
  ⟨3478717,3763562⟩,
  ⟨3478638,3763489⟩,
  ⟨3478559,3763416⟩,
  ⟨3478480,3763343⟩,
  ⟨3478401,3763269⟩,
  ⟨3478322,3763196⟩,
  ⟨3478243,3763123⟩,
  ⟨3478164,3763050⟩,
  ⟨3478085,3762976⟩,
  ⟨3478006,3762903⟩,
  ⟨3477927,3762830⟩,
  ⟨3477848,3762757⟩,
  ⟨3477769,3762684⟩,
  ⟨3477690,3762611⟩,
  ⟨3477611,3762537⟩,
  ⟨3477533,3762464⟩,
  ⟨3477454,3762391⟩,
  ⟨3477375,3762318⟩,
  ⟨3477296,3762245⟩,
  ⟨3477217,3762172⟩,
  ⟨3477138,3762099⟩,
  ⟨3477059,3762026⟩,
  ⟨3476980,3761952⟩,
  ⟨3476902,3761879⟩,
  ⟨3476823,3761806⟩,
  ⟨3476744,3761733⟩
]

theorem screenA101300Block06816_06848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06816 screenA101300Boundary06848 screenA101300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6816 screenA101300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06848_06880 : List CellEndpoint := [
  ⟨3476665,3761660⟩,
  ⟨3476586,3761587⟩,
  ⟨3476508,3761514⟩,
  ⟨3476429,3761441⟩,
  ⟨3476350,3761368⟩,
  ⟨3476271,3761295⟩,
  ⟨3476193,3761222⟩,
  ⟨3476114,3761149⟩,
  ⟨3476035,3761076⟩,
  ⟨3475956,3761003⟩,
  ⟨3475878,3760930⟩,
  ⟨3475799,3760857⟩,
  ⟨3475720,3760785⟩,
  ⟨3475642,3760712⟩,
  ⟨3475563,3760639⟩,
  ⟨3475484,3760566⟩,
  ⟨3475406,3760493⟩,
  ⟨3475327,3760420⟩,
  ⟨3475248,3760347⟩,
  ⟨3475170,3760274⟩,
  ⟨3475091,3760201⟩,
  ⟨3475013,3760129⟩,
  ⟨3474934,3760056⟩,
  ⟨3474855,3759983⟩,
  ⟨3474777,3759910⟩,
  ⟨3474698,3759837⟩,
  ⟨3474620,3759765⟩,
  ⟨3474541,3759692⟩,
  ⟨3474463,3759619⟩,
  ⟨3474384,3759546⟩,
  ⟨3474306,3759473⟩,
  ⟨3474227,3759401⟩
]

theorem screenA101300Block06848_06880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06848 screenA101300Boundary06880 screenA101300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6848 screenA101300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06880_06912 : List CellEndpoint := [
  ⟨3474149,3759328⟩,
  ⟨3474070,3759255⟩,
  ⟨3473992,3759183⟩,
  ⟨3473913,3759110⟩,
  ⟨3473835,3759037⟩,
  ⟨3473756,3758964⟩,
  ⟨3473678,3758892⟩,
  ⟨3473599,3758819⟩,
  ⟨3473521,3758746⟩,
  ⟨3473443,3758674⟩,
  ⟨3473364,3758601⟩,
  ⟨3473286,3758528⟩,
  ⟨3473207,3758456⟩,
  ⟨3473129,3758383⟩,
  ⟨3473051,3758311⟩,
  ⟨3472972,3758238⟩,
  ⟨3472894,3758165⟩,
  ⟨3472816,3758093⟩,
  ⟨3472737,3758020⟩,
  ⟨3472659,3757948⟩,
  ⟨3472581,3757875⟩,
  ⟨3472502,3757803⟩,
  ⟨3472424,3757730⟩,
  ⟨3472346,3757658⟩,
  ⟨3472267,3757585⟩,
  ⟨3472189,3757513⟩,
  ⟨3472111,3757440⟩,
  ⟨3472033,3757368⟩,
  ⟨3471954,3757295⟩,
  ⟨3471876,3757223⟩,
  ⟨3471798,3757150⟩,
  ⟨3471720,3757078⟩
]

theorem screenA101300Block06880_06912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06880 screenA101300Boundary06912 screenA101300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6880 screenA101300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06912_06944 : List CellEndpoint := [
  ⟨3471642,3757005⟩,
  ⟨3471563,3756933⟩,
  ⟨3471485,3756860⟩,
  ⟨3471407,3756788⟩,
  ⟨3471329,3756716⟩,
  ⟨3471251,3756643⟩,
  ⟨3471173,3756571⟩,
  ⟨3471095,3756498⟩,
  ⟨3471016,3756426⟩,
  ⟨3470938,3756354⟩,
  ⟨3470860,3756281⟩,
  ⟨3470782,3756209⟩,
  ⟨3470704,3756137⟩,
  ⟨3470626,3756064⟩,
  ⟨3470548,3755992⟩,
  ⟨3470470,3755920⟩,
  ⟨3470392,3755847⟩,
  ⟨3470314,3755775⟩,
  ⟨3470236,3755703⟩,
  ⟨3470158,3755631⟩,
  ⟨3470080,3755558⟩,
  ⟨3470002,3755486⟩,
  ⟨3469924,3755414⟩,
  ⟨3469846,3755342⟩,
  ⟨3469768,3755269⟩,
  ⟨3469690,3755197⟩,
  ⟨3469612,3755125⟩,
  ⟨3469534,3755053⟩,
  ⟨3469456,3754981⟩,
  ⟨3469378,3754908⟩,
  ⟨3469300,3754836⟩,
  ⟨3469222,3754764⟩
]

theorem screenA101300Block06912_06944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06912 screenA101300Boundary06944 screenA101300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6912 screenA101300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06944_06976 : List CellEndpoint := [
  ⟨3469144,3754692⟩,
  ⟨3469066,3754620⟩,
  ⟨3468988,3754548⟩,
  ⟨3468911,3754476⟩,
  ⟨3468833,3754403⟩,
  ⟨3468755,3754331⟩,
  ⟨3468677,3754259⟩,
  ⟨3468599,3754187⟩,
  ⟨3468521,3754115⟩,
  ⟨3468444,3754043⟩,
  ⟨3468366,3753971⟩,
  ⟨3468288,3753899⟩,
  ⟨3468210,3753827⟩,
  ⟨3468132,3753755⟩,
  ⟨3468055,3753683⟩,
  ⟨3467977,3753611⟩,
  ⟨3467899,3753539⟩,
  ⟨3467821,3753467⟩,
  ⟨3467744,3753395⟩,
  ⟨3467666,3753323⟩,
  ⟨3467588,3753251⟩,
  ⟨3467511,3753179⟩,
  ⟨3467433,3753107⟩,
  ⟨3467355,3753035⟩,
  ⟨3467278,3752963⟩,
  ⟨3467200,3752891⟩,
  ⟨3467122,3752819⟩,
  ⟨3467045,3752747⟩,
  ⟨3466967,3752676⟩,
  ⟨3466889,3752604⟩,
  ⟨3466812,3752532⟩,
  ⟨3466734,3752460⟩
]

theorem screenA101300Block06944_06976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06944 screenA101300Boundary06976 screenA101300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6944 screenA101300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06976_07008 : List CellEndpoint := [
  ⟨3466657,3752388⟩,
  ⟨3466579,3752316⟩,
  ⟨3466501,3752244⟩,
  ⟨3466424,3752173⟩,
  ⟨3466346,3752101⟩,
  ⟨3466269,3752029⟩,
  ⟨3466191,3751957⟩,
  ⟨3466114,3751885⟩,
  ⟨3466036,3751814⟩,
  ⟨3465959,3751742⟩,
  ⟨3465881,3751670⟩,
  ⟨3465804,3751598⟩,
  ⟨3465726,3751526⟩,
  ⟨3465649,3751455⟩,
  ⟨3465571,3751383⟩,
  ⟨3465494,3751311⟩,
  ⟨3465416,3751240⟩,
  ⟨3465339,3751168⟩,
  ⟨3465261,3751096⟩,
  ⟨3465184,3751025⟩,
  ⟨3465107,3750953⟩,
  ⟨3465029,3750881⟩,
  ⟨3464952,3750810⟩,
  ⟨3464874,3750738⟩,
  ⟨3464797,3750666⟩,
  ⟨3464720,3750595⟩,
  ⟨3464642,3750523⟩,
  ⟨3464565,3750451⟩,
  ⟨3464488,3750380⟩,
  ⟨3464410,3750308⟩,
  ⟨3464333,3750237⟩,
  ⟨3464256,3750165⟩
]

theorem screenA101300Block06976_07008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06976 screenA101300Boundary07008 screenA101300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6976 screenA101300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07008_07040 : List CellEndpoint := [
  ⟨3464178,3750093⟩,
  ⟨3464101,3750022⟩,
  ⟨3464024,3749950⟩,
  ⟨3463946,3749879⟩,
  ⟨3463869,3749807⟩,
  ⟨3463792,3749736⟩,
  ⟨3463715,3749664⟩,
  ⟨3463637,3749593⟩,
  ⟨3463560,3749521⟩,
  ⟨3463483,3749450⟩,
  ⟨3463406,3749378⟩,
  ⟨3463328,3749307⟩,
  ⟨3463251,3749235⟩,
  ⟨3463174,3749164⟩,
  ⟨3463097,3749092⟩,
  ⟨3463020,3749021⟩,
  ⟨3462943,3748950⟩,
  ⟨3462865,3748878⟩,
  ⟨3462788,3748807⟩,
  ⟨3462711,3748735⟩,
  ⟨3462634,3748664⟩,
  ⟨3462557,3748593⟩,
  ⟨3462480,3748521⟩,
  ⟨3462403,3748450⟩,
  ⟨3462326,3748379⟩,
  ⟨3462249,3748307⟩,
  ⟨3462172,3748236⟩,
  ⟨3462094,3748165⟩,
  ⟨3462017,3748093⟩,
  ⟨3461940,3748022⟩,
  ⟨3461863,3747951⟩,
  ⟨3461786,3747879⟩
]

theorem screenA101300Block07008_07040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07008 screenA101300Boundary07040 screenA101300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7008 screenA101300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07040_07072 : List CellEndpoint := [
  ⟨3461709,3747808⟩,
  ⟨3461632,3747737⟩,
  ⟨3461555,3747665⟩,
  ⟨3461478,3747594⟩,
  ⟨3461401,3747523⟩,
  ⟨3461324,3747452⟩,
  ⟨3461247,3747381⟩,
  ⟨3461170,3747309⟩,
  ⟨3461094,3747238⟩,
  ⟨3461017,3747167⟩,
  ⟨3460940,3747096⟩,
  ⟨3460863,3747025⟩,
  ⟨3460786,3746953⟩,
  ⟨3460709,3746882⟩,
  ⟨3460632,3746811⟩,
  ⟨3460555,3746740⟩,
  ⟨3460478,3746669⟩,
  ⟨3460402,3746598⟩,
  ⟨3460325,3746526⟩,
  ⟨3460248,3746455⟩,
  ⟨3460171,3746384⟩,
  ⟨3460094,3746313⟩,
  ⟨3460017,3746242⟩,
  ⟨3459941,3746171⟩,
  ⟨3459864,3746100⟩,
  ⟨3459787,3746029⟩,
  ⟨3459710,3745958⟩,
  ⟨3459633,3745887⟩,
  ⟨3459557,3745816⟩,
  ⟨3459480,3745745⟩,
  ⟨3459403,3745674⟩,
  ⟨3459326,3745603⟩
]

theorem screenA101300Block07040_07072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07040 screenA101300Boundary07072 screenA101300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7040 screenA101300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07072_07104 : List CellEndpoint := [
  ⟨3459250,3745532⟩,
  ⟨3459173,3745461⟩,
  ⟨3459096,3745390⟩,
  ⟨3459020,3745319⟩,
  ⟨3458943,3745248⟩,
  ⟨3458866,3745177⟩,
  ⟨3458790,3745106⟩,
  ⟨3458713,3745035⟩,
  ⟨3458636,3744964⟩,
  ⟨3458560,3744893⟩,
  ⟨3458483,3744822⟩,
  ⟨3458406,3744751⟩,
  ⟨3458330,3744680⟩,
  ⟨3458253,3744610⟩,
  ⟨3458177,3744539⟩,
  ⟨3458100,3744468⟩,
  ⟨3458023,3744397⟩,
  ⟨3457947,3744326⟩,
  ⟨3457870,3744255⟩,
  ⟨3457794,3744184⟩,
  ⟨3457717,3744114⟩,
  ⟨3457641,3744043⟩,
  ⟨3457564,3743972⟩,
  ⟨3457488,3743901⟩,
  ⟨3457411,3743830⟩,
  ⟨3457335,3743760⟩,
  ⟨3457258,3743689⟩,
  ⟨3457182,3743618⟩,
  ⟨3457105,3743547⟩,
  ⟨3457029,3743477⟩,
  ⟨3456952,3743406⟩,
  ⟨3456876,3743335⟩
]

theorem screenA101300Block07072_07104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07072 screenA101300Boundary07104 screenA101300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7072 screenA101300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07104_07136 : List CellEndpoint := [
  ⟨3456799,3743264⟩,
  ⟨3456723,3743194⟩,
  ⟨3456646,3743123⟩,
  ⟨3456570,3743052⟩,
  ⟨3456494,3742982⟩,
  ⟨3456417,3742911⟩,
  ⟨3456341,3742840⟩,
  ⟨3456264,3742770⟩,
  ⟨3456188,3742699⟩,
  ⟨3456112,3742628⟩,
  ⟨3456035,3742558⟩,
  ⟨3455959,3742487⟩,
  ⟨3455883,3742417⟩,
  ⟨3455806,3742346⟩,
  ⟨3455730,3742275⟩,
  ⟨3455654,3742205⟩,
  ⟨3455577,3742134⟩,
  ⟨3455501,3742064⟩,
  ⟨3455425,3741993⟩,
  ⟨3455349,3741923⟩,
  ⟨3455272,3741852⟩,
  ⟨3455196,3741782⟩,
  ⟨3455120,3741711⟩,
  ⟨3455044,3741640⟩,
  ⟨3454967,3741570⟩,
  ⟨3454891,3741499⟩,
  ⟨3454815,3741429⟩,
  ⟨3454739,3741358⟩,
  ⟨3454663,3741288⟩,
  ⟨3454586,3741218⟩,
  ⟨3454510,3741147⟩,
  ⟨3454434,3741077⟩
]

theorem screenA101300Block07104_07136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07104 screenA101300Boundary07136 screenA101300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7104 screenA101300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07136_07168 : List CellEndpoint := [
  ⟨3454358,3741006⟩,
  ⟨3454282,3740936⟩,
  ⟨3454206,3740865⟩,
  ⟨3454130,3740795⟩,
  ⟨3454053,3740725⟩,
  ⟨3453977,3740654⟩,
  ⟨3453901,3740584⟩,
  ⟨3453825,3740513⟩,
  ⟨3453749,3740443⟩,
  ⟨3453673,3740373⟩,
  ⟨3453597,3740302⟩,
  ⟨3453521,3740232⟩,
  ⟨3453445,3740162⟩,
  ⟨3453369,3740091⟩,
  ⟨3453293,3740021⟩,
  ⟨3453217,3739951⟩,
  ⟨3453141,3739880⟩,
  ⟨3453065,3739810⟩,
  ⟨3452989,3739740⟩,
  ⟨3452913,3739670⟩,
  ⟨3452837,3739599⟩,
  ⟨3452761,3739529⟩,
  ⟨3452685,3739459⟩,
  ⟨3452609,3739389⟩,
  ⟨3452533,3739318⟩,
  ⟨3452457,3739248⟩,
  ⟨3452381,3739178⟩,
  ⟨3452305,3739108⟩,
  ⟨3452229,3739038⟩,
  ⟨3452153,3738967⟩,
  ⟨3452078,3738897⟩,
  ⟨3452002,3738827⟩
]

theorem screenA101300Block07136_07168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07136 screenA101300Boundary07168 screenA101300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7136 screenA101300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06656_06720 : List CellEndpoint := screenA101300Rows06656_06688++screenA101300Rows06688_06720
theorem screenA101300Block06656_06720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06656 screenA101300Boundary06720 screenA101300Rows06656_06720 :=
  screenA101300Block06656_06688.append screenA101300Block06688_06720

def screenA101300Rows06720_06784 : List CellEndpoint := screenA101300Rows06720_06752++screenA101300Rows06752_06784
theorem screenA101300Block06720_06784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06720 screenA101300Boundary06784 screenA101300Rows06720_06784 :=
  screenA101300Block06720_06752.append screenA101300Block06752_06784

def screenA101300Rows06656_06784 : List CellEndpoint := screenA101300Rows06656_06720++screenA101300Rows06720_06784
theorem screenA101300Block06656_06784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06656 screenA101300Boundary06784 screenA101300Rows06656_06784 :=
  screenA101300Block06656_06720.append screenA101300Block06720_06784

def screenA101300Rows06784_06848 : List CellEndpoint := screenA101300Rows06784_06816++screenA101300Rows06816_06848
theorem screenA101300Block06784_06848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06784 screenA101300Boundary06848 screenA101300Rows06784_06848 :=
  screenA101300Block06784_06816.append screenA101300Block06816_06848

def screenA101300Rows06848_06912 : List CellEndpoint := screenA101300Rows06848_06880++screenA101300Rows06880_06912
theorem screenA101300Block06848_06912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06848 screenA101300Boundary06912 screenA101300Rows06848_06912 :=
  screenA101300Block06848_06880.append screenA101300Block06880_06912

def screenA101300Rows06784_06912 : List CellEndpoint := screenA101300Rows06784_06848++screenA101300Rows06848_06912
theorem screenA101300Block06784_06912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06784 screenA101300Boundary06912 screenA101300Rows06784_06912 :=
  screenA101300Block06784_06848.append screenA101300Block06848_06912

def screenA101300Rows06656_06912 : List CellEndpoint := screenA101300Rows06656_06784++screenA101300Rows06784_06912
theorem screenA101300Block06656_06912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06656 screenA101300Boundary06912 screenA101300Rows06656_06912 :=
  screenA101300Block06656_06784.append screenA101300Block06784_06912

def screenA101300Rows06912_06976 : List CellEndpoint := screenA101300Rows06912_06944++screenA101300Rows06944_06976
theorem screenA101300Block06912_06976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06912 screenA101300Boundary06976 screenA101300Rows06912_06976 :=
  screenA101300Block06912_06944.append screenA101300Block06944_06976

def screenA101300Rows06976_07040 : List CellEndpoint := screenA101300Rows06976_07008++screenA101300Rows07008_07040
theorem screenA101300Block06976_07040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06976 screenA101300Boundary07040 screenA101300Rows06976_07040 :=
  screenA101300Block06976_07008.append screenA101300Block07008_07040

def screenA101300Rows06912_07040 : List CellEndpoint := screenA101300Rows06912_06976++screenA101300Rows06976_07040
theorem screenA101300Block06912_07040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06912 screenA101300Boundary07040 screenA101300Rows06912_07040 :=
  screenA101300Block06912_06976.append screenA101300Block06976_07040

def screenA101300Rows07040_07104 : List CellEndpoint := screenA101300Rows07040_07072++screenA101300Rows07072_07104
theorem screenA101300Block07040_07104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07040 screenA101300Boundary07104 screenA101300Rows07040_07104 :=
  screenA101300Block07040_07072.append screenA101300Block07072_07104

def screenA101300Rows07104_07168 : List CellEndpoint := screenA101300Rows07104_07136++screenA101300Rows07136_07168
theorem screenA101300Block07104_07168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07104 screenA101300Boundary07168 screenA101300Rows07104_07168 :=
  screenA101300Block07104_07136.append screenA101300Block07136_07168

def screenA101300Rows07040_07168 : List CellEndpoint := screenA101300Rows07040_07104++screenA101300Rows07104_07168
theorem screenA101300Block07040_07168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07040 screenA101300Boundary07168 screenA101300Rows07040_07168 :=
  screenA101300Block07040_07104.append screenA101300Block07104_07168

def screenA101300Rows06912_07168 : List CellEndpoint := screenA101300Rows06912_07040++screenA101300Rows07040_07168
theorem screenA101300Block06912_07168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06912 screenA101300Boundary07168 screenA101300Rows06912_07168 :=
  screenA101300Block06912_07040.append screenA101300Block07040_07168

def screenA101300Rows06656_07168 : List CellEndpoint := screenA101300Rows06656_06912++screenA101300Rows06912_07168
theorem screenA101300Block06656_07168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06656 screenA101300Boundary07168 screenA101300Rows06656_07168 :=
  screenA101300Block06656_06912.append screenA101300Block06912_07168

end V8.RealModel.ScreenGrid
