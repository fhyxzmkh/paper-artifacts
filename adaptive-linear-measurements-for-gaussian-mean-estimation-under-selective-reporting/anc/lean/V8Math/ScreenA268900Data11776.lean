import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows11776_11808 : List CellEndpoint := [
  ⟨3459072,3747986⟩,
  ⟨3459025,3747943⟩,
  ⟨3458978,3747901⟩,
  ⟨3458931,3747858⟩,
  ⟨3458884,3747815⟩,
  ⟨3458837,3747773⟩,
  ⟨3458790,3747730⟩,
  ⟨3458743,3747688⟩,
  ⟨3458696,3747645⟩,
  ⟨3458649,3747602⟩,
  ⟨3458602,3747560⟩,
  ⟨3458555,3747517⟩,
  ⟨3458508,3747475⟩,
  ⟨3458461,3747432⟩,
  ⟨3458414,3747390⟩,
  ⟨3458367,3747347⟩,
  ⟨3458320,3747304⟩,
  ⟨3458273,3747262⟩,
  ⟨3458226,3747219⟩,
  ⟨3458179,3747177⟩,
  ⟨3458132,3747134⟩,
  ⟨3458085,3747092⟩,
  ⟨3458038,3747049⟩,
  ⟨3457991,3747007⟩,
  ⟨3457944,3746964⟩,
  ⟨3457897,3746922⟩,
  ⟨3457851,3746879⟩,
  ⟨3457804,3746837⟩,
  ⟨3457757,3746794⟩,
  ⟨3457710,3746751⟩,
  ⟨3457663,3746709⟩,
  ⟨3457616,3746666⟩
]

theorem screenA268900Block11776_11808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11776 screenA268900Boundary11808 screenA268900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11776 screenA268900Rows11776_11808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11808_11840 : List CellEndpoint := [
  ⟨3457569,3746624⟩,
  ⟨3457522,3746581⟩,
  ⟨3457475,3746539⟩,
  ⟨3457428,3746496⟩,
  ⟨3457381,3746454⟩,
  ⟨3457335,3746411⟩,
  ⟨3457288,3746369⟩,
  ⟨3457241,3746326⟩,
  ⟨3457194,3746284⟩,
  ⟨3457147,3746242⟩,
  ⟨3457100,3746199⟩,
  ⟨3457053,3746157⟩,
  ⟨3457006,3746114⟩,
  ⟨3456960,3746072⟩,
  ⟨3456913,3746029⟩,
  ⟨3456866,3745987⟩,
  ⟨3456819,3745944⟩,
  ⟨3456772,3745902⟩,
  ⟨3456725,3745859⟩,
  ⟨3456678,3745817⟩,
  ⟨3456632,3745774⟩,
  ⟨3456585,3745732⟩,
  ⟨3456538,3745690⟩,
  ⟨3456491,3745647⟩,
  ⟨3456444,3745605⟩,
  ⟨3456397,3745562⟩,
  ⟨3456351,3745520⟩,
  ⟨3456304,3745477⟩,
  ⟨3456257,3745435⟩,
  ⟨3456210,3745393⟩,
  ⟨3456163,3745350⟩,
  ⟨3456116,3745308⟩
]

theorem screenA268900Block11808_11840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11808 screenA268900Boundary11840 screenA268900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11808 screenA268900Rows11808_11840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11840_11872 : List CellEndpoint := [
  ⟨3456070,3745265⟩,
  ⟨3456023,3745223⟩,
  ⟨3455976,3745181⟩,
  ⟨3455929,3745138⟩,
  ⟨3455882,3745096⟩,
  ⟨3455836,3745053⟩,
  ⟨3455789,3745011⟩,
  ⟨3455742,3744969⟩,
  ⟨3455695,3744926⟩,
  ⟨3455649,3744884⟩,
  ⟨3455602,3744841⟩,
  ⟨3455555,3744799⟩,
  ⟨3455508,3744757⟩,
  ⟨3455461,3744714⟩,
  ⟨3455415,3744672⟩,
  ⟨3455368,3744630⟩,
  ⟨3455321,3744587⟩,
  ⟨3455274,3744545⟩,
  ⟨3455228,3744503⟩,
  ⟨3455181,3744460⟩,
  ⟨3455134,3744418⟩,
  ⟨3455087,3744375⟩,
  ⟨3455041,3744333⟩,
  ⟨3454994,3744291⟩,
  ⟨3454947,3744248⟩,
  ⟨3454901,3744206⟩,
  ⟨3454854,3744164⟩,
  ⟨3454807,3744122⟩,
  ⟨3454760,3744079⟩,
  ⟨3454714,3744037⟩,
  ⟨3454667,3743995⟩,
  ⟨3454620,3743952⟩
]

theorem screenA268900Block11840_11872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11840 screenA268900Boundary11872 screenA268900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11840 screenA268900Rows11840_11872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11872_11904 : List CellEndpoint := [
  ⟨3454574,3743910⟩,
  ⟨3454527,3743868⟩,
  ⟨3454480,3743825⟩,
  ⟨3454433,3743783⟩,
  ⟨3454387,3743741⟩,
  ⟨3454340,3743698⟩,
  ⟨3454293,3743656⟩,
  ⟨3454247,3743614⟩,
  ⟨3454200,3743572⟩,
  ⟨3454153,3743529⟩,
  ⟨3454107,3743487⟩,
  ⟨3454060,3743445⟩,
  ⟨3454013,3743403⟩,
  ⟨3453967,3743360⟩,
  ⟨3453920,3743318⟩,
  ⟨3453873,3743276⟩,
  ⟨3453827,3743233⟩,
  ⟨3453780,3743191⟩,
  ⟨3453733,3743149⟩,
  ⟨3453687,3743107⟩,
  ⟨3453640,3743064⟩,
  ⟨3453593,3743022⟩,
  ⟨3453547,3742980⟩,
  ⟨3453500,3742938⟩,
  ⟨3453454,3742896⟩,
  ⟨3453407,3742853⟩,
  ⟨3453360,3742811⟩,
  ⟨3453314,3742769⟩,
  ⟨3453267,3742727⟩,
  ⟨3453220,3742684⟩,
  ⟨3453174,3742642⟩,
  ⟨3453127,3742600⟩
]

theorem screenA268900Block11872_11904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11872 screenA268900Boundary11904 screenA268900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11872 screenA268900Rows11872_11904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11904_11936 : List CellEndpoint := [
  ⟨3453081,3742558⟩,
  ⟨3453034,3742516⟩,
  ⟨3452987,3742473⟩,
  ⟨3452941,3742431⟩,
  ⟨3452894,3742389⟩,
  ⟨3452848,3742347⟩,
  ⟨3452801,3742305⟩,
  ⟨3452754,3742262⟩,
  ⟨3452708,3742220⟩,
  ⟨3452661,3742178⟩,
  ⟨3452615,3742136⟩,
  ⟨3452568,3742094⟩,
  ⟨3452521,3742052⟩,
  ⟨3452475,3742009⟩,
  ⟨3452428,3741967⟩,
  ⟨3452382,3741925⟩,
  ⟨3452335,3741883⟩,
  ⟨3452289,3741841⟩,
  ⟨3452242,3741799⟩,
  ⟨3452195,3741756⟩,
  ⟨3452149,3741714⟩,
  ⟨3452102,3741672⟩,
  ⟨3452056,3741630⟩,
  ⟨3452009,3741588⟩,
  ⟨3451963,3741546⟩,
  ⟨3451916,3741504⟩,
  ⟨3451870,3741461⟩,
  ⟨3451823,3741419⟩,
  ⟨3451777,3741377⟩,
  ⟨3451730,3741335⟩,
  ⟨3451683,3741293⟩,
  ⟨3451637,3741251⟩
]

theorem screenA268900Block11904_11936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11904 screenA268900Boundary11936 screenA268900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11904 screenA268900Rows11904_11936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11936_11968 : List CellEndpoint := [
  ⟨3451590,3741209⟩,
  ⟨3451544,3741167⟩,
  ⟨3451497,3741125⟩,
  ⟨3451451,3741083⟩,
  ⟨3451404,3741040⟩,
  ⟨3451358,3740998⟩,
  ⟨3451311,3740956⟩,
  ⟨3451265,3740914⟩,
  ⟨3451218,3740872⟩,
  ⟨3451172,3740830⟩,
  ⟨3451125,3740788⟩,
  ⟨3451079,3740746⟩,
  ⟨3451032,3740704⟩,
  ⟨3450986,3740662⟩,
  ⟨3450940,3740620⟩,
  ⟨3450893,3740578⟩,
  ⟨3450847,3740536⟩,
  ⟨3450800,3740493⟩,
  ⟨3450754,3740451⟩,
  ⟨3450707,3740409⟩,
  ⟨3450661,3740367⟩,
  ⟨3450614,3740325⟩,
  ⟨3450568,3740283⟩,
  ⟨3450521,3740241⟩,
  ⟨3450475,3740199⟩,
  ⟨3450429,3740157⟩,
  ⟨3450382,3740115⟩,
  ⟨3450336,3740073⟩,
  ⟨3450289,3740031⟩,
  ⟨3450243,3739989⟩,
  ⟨3450196,3739947⟩,
  ⟨3450150,3739905⟩
]

theorem screenA268900Block11936_11968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11936 screenA268900Boundary11968 screenA268900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11936 screenA268900Rows11936_11968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11968_12000 : List CellEndpoint := [
  ⟨3450104,3739863⟩,
  ⟨3450057,3739821⟩,
  ⟨3450011,3739779⟩,
  ⟨3449964,3739737⟩,
  ⟨3449918,3739695⟩,
  ⟨3449871,3739653⟩,
  ⟨3449825,3739611⟩,
  ⟨3449779,3739569⟩,
  ⟨3449732,3739527⟩,
  ⟨3449686,3739485⟩,
  ⟨3449639,3739443⟩,
  ⟨3449593,3739401⟩,
  ⟨3449547,3739359⟩,
  ⟨3449500,3739317⟩,
  ⟨3449454,3739275⟩,
  ⟨3449408,3739233⟩,
  ⟨3449361,3739191⟩,
  ⟨3449315,3739149⟩,
  ⟨3449268,3739107⟩,
  ⟨3449222,3739065⟩,
  ⟨3449176,3739023⟩,
  ⟨3449129,3738982⟩,
  ⟨3449083,3738940⟩,
  ⟨3449037,3738898⟩,
  ⟨3448990,3738856⟩,
  ⟨3448944,3738814⟩,
  ⟨3448898,3738772⟩,
  ⟨3448851,3738730⟩,
  ⟨3448805,3738688⟩,
  ⟨3448759,3738646⟩,
  ⟨3448712,3738604⟩,
  ⟨3448666,3738562⟩
]

theorem screenA268900Block11968_12000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11968 screenA268900Boundary12000 screenA268900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11968 screenA268900Rows11968_12000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12000_12032 : List CellEndpoint := [
  ⟨3448620,3738520⟩,
  ⟨3448573,3738478⟩,
  ⟨3448527,3738437⟩,
  ⟨3448481,3738395⟩,
  ⟨3448435,3738353⟩,
  ⟨3448388,3738311⟩,
  ⟨3448342,3738269⟩,
  ⟨3448296,3738227⟩,
  ⟨3448249,3738185⟩,
  ⟨3448203,3738143⟩,
  ⟨3448157,3738101⟩,
  ⟨3448110,3738060⟩,
  ⟨3448064,3738018⟩,
  ⟨3448018,3737976⟩,
  ⟨3447972,3737934⟩,
  ⟨3447925,3737892⟩,
  ⟨3447879,3737850⟩,
  ⟨3447833,3737808⟩,
  ⟨3447787,3737767⟩,
  ⟨3447740,3737725⟩,
  ⟨3447694,3737683⟩,
  ⟨3447648,3737641⟩,
  ⟨3447602,3737599⟩,
  ⟨3447555,3737557⟩,
  ⟨3447509,3737515⟩,
  ⟨3447463,3737474⟩,
  ⟨3447417,3737432⟩,
  ⟨3447370,3737390⟩,
  ⟨3447324,3737348⟩,
  ⟨3447278,3737306⟩,
  ⟨3447232,3737265⟩,
  ⟨3447185,3737223⟩
]

theorem screenA268900Block12000_12032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12000 screenA268900Boundary12032 screenA268900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12000 screenA268900Rows12000_12032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11776_11840 : List CellEndpoint := screenA268900Rows11776_11808++screenA268900Rows11808_11840
theorem screenA268900Block11776_11840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11776 screenA268900Boundary11840 screenA268900Rows11776_11840 :=
  screenA268900Block11776_11808.append screenA268900Block11808_11840

def screenA268900Rows11840_11904 : List CellEndpoint := screenA268900Rows11840_11872++screenA268900Rows11872_11904
theorem screenA268900Block11840_11904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11840 screenA268900Boundary11904 screenA268900Rows11840_11904 :=
  screenA268900Block11840_11872.append screenA268900Block11872_11904

def screenA268900Rows11776_11904 : List CellEndpoint := screenA268900Rows11776_11840++screenA268900Rows11840_11904
theorem screenA268900Block11776_11904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11776 screenA268900Boundary11904 screenA268900Rows11776_11904 :=
  screenA268900Block11776_11840.append screenA268900Block11840_11904

def screenA268900Rows11904_11968 : List CellEndpoint := screenA268900Rows11904_11936++screenA268900Rows11936_11968
theorem screenA268900Block11904_11968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11904 screenA268900Boundary11968 screenA268900Rows11904_11968 :=
  screenA268900Block11904_11936.append screenA268900Block11936_11968

def screenA268900Rows11968_12032 : List CellEndpoint := screenA268900Rows11968_12000++screenA268900Rows12000_12032
theorem screenA268900Block11968_12032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11968 screenA268900Boundary12032 screenA268900Rows11968_12032 :=
  screenA268900Block11968_12000.append screenA268900Block12000_12032

def screenA268900Rows11904_12032 : List CellEndpoint := screenA268900Rows11904_11968++screenA268900Rows11968_12032
theorem screenA268900Block11904_12032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11904 screenA268900Boundary12032 screenA268900Rows11904_12032 :=
  screenA268900Block11904_11968.append screenA268900Block11968_12032

def screenA268900Rows11776_12032 : List CellEndpoint := screenA268900Rows11776_11904++screenA268900Rows11904_12032
theorem screenA268900Block11776_12032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11776 screenA268900Boundary12032 screenA268900Rows11776_12032 :=
  screenA268900Block11776_11904.append screenA268900Block11904_12032

end V8.RealModel.ScreenGrid
