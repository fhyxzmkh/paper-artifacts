import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows05632_05664 : List CellEndpoint := [
  ⟨3649876,3923221⟩,
  ⟨3649785,3923135⟩,
  ⟨3649693,3923050⟩,
  ⟨3649602,3922964⟩,
  ⟨3649511,3922879⟩,
  ⟨3649419,3922793⟩,
  ⟨3649328,3922708⟩,
  ⟨3649237,3922622⟩,
  ⟨3649146,3922537⟩,
  ⟨3649054,3922452⟩,
  ⟨3648963,3922366⟩,
  ⟨3648872,3922281⟩,
  ⟨3648781,3922195⟩,
  ⟨3648689,3922110⟩,
  ⟨3648598,3922025⟩,
  ⟨3648507,3921939⟩,
  ⟨3648416,3921854⟩,
  ⟨3648325,3921769⟩,
  ⟨3648234,3921684⟩,
  ⟨3648143,3921598⟩,
  ⟨3648051,3921513⟩,
  ⟨3647960,3921428⟩,
  ⟨3647869,3921343⟩,
  ⟨3647778,3921257⟩,
  ⟨3647687,3921172⟩,
  ⟨3647596,3921087⟩,
  ⟨3647505,3921002⟩,
  ⟨3647414,3920917⟩,
  ⟨3647323,3920831⟩,
  ⟨3647232,3920746⟩,
  ⟨3647141,3920661⟩,
  ⟨3647050,3920576⟩
]

theorem screenA130300Block05632_05664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05632 screenA130300Boundary05664 screenA130300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5632 screenA130300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05664_05696 : List CellEndpoint := [
  ⟨3646959,3920491⟩,
  ⟨3646868,3920406⟩,
  ⟨3646778,3920321⟩,
  ⟨3646687,3920236⟩,
  ⟨3646596,3920151⟩,
  ⟨3646505,3920066⟩,
  ⟨3646414,3919981⟩,
  ⟨3646323,3919896⟩,
  ⟨3646232,3919811⟩,
  ⟨3646142,3919726⟩,
  ⟨3646051,3919641⟩,
  ⟨3645960,3919556⟩,
  ⟨3645869,3919471⟩,
  ⟨3645779,3919386⟩,
  ⟨3645688,3919301⟩,
  ⟨3645597,3919216⟩,
  ⟨3645506,3919131⟩,
  ⟨3645416,3919046⟩,
  ⟨3645325,3918962⟩,
  ⟨3645234,3918877⟩,
  ⟨3645144,3918792⟩,
  ⟨3645053,3918707⟩,
  ⟨3644962,3918622⟩,
  ⟨3644872,3918537⟩,
  ⟨3644781,3918453⟩,
  ⟨3644691,3918368⟩,
  ⟨3644600,3918283⟩,
  ⟨3644509,3918198⟩,
  ⟨3644419,3918114⟩,
  ⟨3644328,3918029⟩,
  ⟨3644238,3917944⟩,
  ⟨3644147,3917860⟩
]

theorem screenA130300Block05664_05696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05664 screenA130300Boundary05696 screenA130300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5664 screenA130300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05696_05728 : List CellEndpoint := [
  ⟨3644057,3917775⟩,
  ⟨3643966,3917690⟩,
  ⟨3643876,3917606⟩,
  ⟨3643786,3917521⟩,
  ⟨3643695,3917436⟩,
  ⟨3643605,3917352⟩,
  ⟨3643514,3917267⟩,
  ⟨3643424,3917183⟩,
  ⟨3643333,3917098⟩,
  ⟨3643243,3917013⟩,
  ⟨3643153,3916929⟩,
  ⟨3643062,3916844⟩,
  ⟨3642972,3916760⟩,
  ⟨3642882,3916675⟩,
  ⟨3642791,3916591⟩,
  ⟨3642701,3916506⟩,
  ⟨3642611,3916422⟩,
  ⟨3642521,3916338⟩,
  ⟨3642430,3916253⟩,
  ⟨3642340,3916169⟩,
  ⟨3642250,3916084⟩,
  ⟨3642160,3916000⟩,
  ⟨3642070,3915916⟩,
  ⟨3641979,3915831⟩,
  ⟨3641889,3915747⟩,
  ⟨3641799,3915662⟩,
  ⟨3641709,3915578⟩,
  ⟨3641619,3915494⟩,
  ⟨3641529,3915410⟩,
  ⟨3641439,3915325⟩,
  ⟨3641349,3915241⟩,
  ⟨3641258,3915157⟩
]

theorem screenA130300Block05696_05728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05696 screenA130300Boundary05728 screenA130300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5696 screenA130300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05728_05760 : List CellEndpoint := [
  ⟨3641168,3915072⟩,
  ⟨3641078,3914988⟩,
  ⟨3640988,3914904⟩,
  ⟨3640898,3914820⟩,
  ⟨3640808,3914736⟩,
  ⟨3640718,3914651⟩,
  ⟨3640628,3914567⟩,
  ⟨3640538,3914483⟩,
  ⟨3640448,3914399⟩,
  ⟨3640359,3914315⟩,
  ⟨3640269,3914231⟩,
  ⟨3640179,3914147⟩,
  ⟨3640089,3914062⟩,
  ⟨3639999,3913978⟩,
  ⟨3639909,3913894⟩,
  ⟨3639819,3913810⟩,
  ⟨3639729,3913726⟩,
  ⟨3639640,3913642⟩,
  ⟨3639550,3913558⟩,
  ⟨3639460,3913474⟩,
  ⟨3639370,3913390⟩,
  ⟨3639280,3913306⟩,
  ⟨3639191,3913222⟩,
  ⟨3639101,3913138⟩,
  ⟨3639011,3913054⟩,
  ⟨3638921,3912970⟩,
  ⟨3638832,3912887⟩,
  ⟨3638742,3912803⟩,
  ⟨3638652,3912719⟩,
  ⟨3638563,3912635⟩,
  ⟨3638473,3912551⟩,
  ⟨3638383,3912467⟩
]

theorem screenA130300Block05728_05760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05728 screenA130300Boundary05760 screenA130300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5728 screenA130300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05760_05792 : List CellEndpoint := [
  ⟨3638294,3912383⟩,
  ⟨3638204,3912300⟩,
  ⟨3638115,3912216⟩,
  ⟨3638025,3912132⟩,
  ⟨3637935,3912048⟩,
  ⟨3637846,3911964⟩,
  ⟨3637756,3911881⟩,
  ⟨3637667,3911797⟩,
  ⟨3637577,3911713⟩,
  ⟨3637488,3911629⟩,
  ⟨3637398,3911546⟩,
  ⟨3637309,3911462⟩,
  ⟨3637219,3911378⟩,
  ⟨3637130,3911295⟩,
  ⟨3637040,3911211⟩,
  ⟨3636951,3911127⟩,
  ⟨3636862,3911044⟩,
  ⟨3636772,3910960⟩,
  ⟨3636683,3910877⟩,
  ⟨3636594,3910793⟩,
  ⟨3636504,3910709⟩,
  ⟨3636415,3910626⟩,
  ⟨3636325,3910542⟩,
  ⟨3636236,3910459⟩,
  ⟨3636147,3910375⟩,
  ⟨3636058,3910292⟩,
  ⟨3635968,3910208⟩,
  ⟨3635879,3910125⟩,
  ⟨3635790,3910041⟩,
  ⟨3635701,3909958⟩,
  ⟨3635611,3909874⟩,
  ⟨3635522,3909791⟩
]

theorem screenA130300Block05760_05792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05760 screenA130300Boundary05792 screenA130300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5760 screenA130300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05792_05824 : List CellEndpoint := [
  ⟨3635433,3909707⟩,
  ⟨3635344,3909624⟩,
  ⟨3635255,3909541⟩,
  ⟨3635165,3909457⟩,
  ⟨3635076,3909374⟩,
  ⟨3634987,3909291⟩,
  ⟨3634898,3909207⟩,
  ⟨3634809,3909124⟩,
  ⟨3634720,3909041⟩,
  ⟨3634631,3908957⟩,
  ⟨3634542,3908874⟩,
  ⟨3634453,3908791⟩,
  ⟨3634364,3908707⟩,
  ⟨3634275,3908624⟩,
  ⟨3634186,3908541⟩,
  ⟨3634097,3908458⟩,
  ⟨3634008,3908374⟩,
  ⟨3633919,3908291⟩,
  ⟨3633830,3908208⟩,
  ⟨3633741,3908125⟩,
  ⟨3633652,3908042⟩,
  ⟨3633563,3907959⟩,
  ⟨3633474,3907875⟩,
  ⟨3633385,3907792⟩,
  ⟨3633296,3907709⟩,
  ⟨3633207,3907626⟩,
  ⟨3633119,3907543⟩,
  ⟨3633030,3907460⟩,
  ⟨3632941,3907377⟩,
  ⟨3632852,3907294⟩,
  ⟨3632763,3907211⟩,
  ⟨3632675,3907128⟩
]

theorem screenA130300Block05792_05824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05792 screenA130300Boundary05824 screenA130300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5792 screenA130300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05824_05856 : List CellEndpoint := [
  ⟨3632586,3907045⟩,
  ⟨3632497,3906962⟩,
  ⟨3632408,3906879⟩,
  ⟨3632320,3906796⟩,
  ⟨3632231,3906713⟩,
  ⟨3632142,3906630⟩,
  ⟨3632053,3906547⟩,
  ⟨3631965,3906464⟩,
  ⟨3631876,3906381⟩,
  ⟨3631787,3906298⟩,
  ⟨3631699,3906215⟩,
  ⟨3631610,3906132⟩,
  ⟨3631521,3906050⟩,
  ⟨3631433,3905967⟩,
  ⟨3631344,3905884⟩,
  ⟨3631256,3905801⟩,
  ⟨3631167,3905718⟩,
  ⟨3631079,3905635⟩,
  ⟨3630990,3905553⟩,
  ⟨3630902,3905470⟩,
  ⟨3630813,3905387⟩,
  ⟨3630725,3905304⟩,
  ⟨3630636,3905222⟩,
  ⟨3630548,3905139⟩,
  ⟨3630459,3905056⟩,
  ⟨3630371,3904974⟩,
  ⟨3630282,3904891⟩,
  ⟨3630194,3904808⟩,
  ⟨3630105,3904725⟩,
  ⟨3630017,3904643⟩,
  ⟨3629929,3904560⟩,
  ⟨3629840,3904478⟩
]

theorem screenA130300Block05824_05856 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05824 screenA130300Boundary05856 screenA130300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5824 screenA130300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05856_05888 : List CellEndpoint := [
  ⟨3629752,3904395⟩,
  ⟨3629664,3904312⟩,
  ⟨3629575,3904230⟩,
  ⟨3629487,3904147⟩,
  ⟨3629399,3904065⟩,
  ⟨3629310,3903982⟩,
  ⟨3629222,3903900⟩,
  ⟨3629134,3903817⟩,
  ⟨3629045,3903735⟩,
  ⟨3628957,3903652⟩,
  ⟨3628869,3903570⟩,
  ⟨3628781,3903487⟩,
  ⟨3628693,3903405⟩,
  ⟨3628604,3903322⟩,
  ⟨3628516,3903240⟩,
  ⟨3628428,3903157⟩,
  ⟨3628340,3903075⟩,
  ⟨3628252,3902993⟩,
  ⟨3628164,3902910⟩,
  ⟨3628076,3902828⟩,
  ⟨3627987,3902745⟩,
  ⟨3627899,3902663⟩,
  ⟨3627811,3902581⟩,
  ⟨3627723,3902498⟩,
  ⟨3627635,3902416⟩,
  ⟨3627547,3902334⟩,
  ⟨3627459,3902251⟩,
  ⟨3627371,3902169⟩,
  ⟨3627283,3902087⟩,
  ⟨3627195,3902005⟩,
  ⟨3627107,3901922⟩,
  ⟨3627019,3901840⟩
]

theorem screenA130300Block05856_05888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05856 screenA130300Boundary05888 screenA130300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5856 screenA130300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05888_05920 : List CellEndpoint := [
  ⟨3626931,3901758⟩,
  ⟨3626843,3901676⟩,
  ⟨3626755,3901594⟩,
  ⟨3626668,3901511⟩,
  ⟨3626580,3901429⟩,
  ⟨3626492,3901347⟩,
  ⟨3626404,3901265⟩,
  ⟨3626316,3901183⟩,
  ⟨3626228,3901101⟩,
  ⟨3626140,3901019⟩,
  ⟨3626053,3900937⟩,
  ⟨3625965,3900855⟩,
  ⟨3625877,3900772⟩,
  ⟨3625789,3900690⟩,
  ⟨3625702,3900608⟩,
  ⟨3625614,3900526⟩,
  ⟨3625526,3900444⟩,
  ⟨3625438,3900362⟩,
  ⟨3625351,3900280⟩,
  ⟨3625263,3900198⟩,
  ⟨3625175,3900116⟩,
  ⟨3625088,3900034⟩,
  ⟨3625000,3899953⟩,
  ⟨3624912,3899871⟩,
  ⟨3624825,3899789⟩,
  ⟨3624737,3899707⟩,
  ⟨3624649,3899625⟩,
  ⟨3624562,3899543⟩,
  ⟨3624474,3899461⟩,
  ⟨3624387,3899379⟩,
  ⟨3624299,3899297⟩,
  ⟨3624212,3899216⟩
]

theorem screenA130300Block05888_05920 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05888 screenA130300Boundary05920 screenA130300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5888 screenA130300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05920_05952 : List CellEndpoint := [
  ⟨3624124,3899134⟩,
  ⟨3624036,3899052⟩,
  ⟨3623949,3898970⟩,
  ⟨3623861,3898888⟩,
  ⟨3623774,3898807⟩,
  ⟨3623687,3898725⟩,
  ⟨3623599,3898643⟩,
  ⟨3623512,3898561⟩,
  ⟨3623424,3898480⟩,
  ⟨3623337,3898398⟩,
  ⟨3623249,3898316⟩,
  ⟨3623162,3898235⟩,
  ⟨3623075,3898153⟩,
  ⟨3622987,3898071⟩,
  ⟨3622900,3897990⟩,
  ⟨3622813,3897908⟩,
  ⟨3622725,3897826⟩,
  ⟨3622638,3897745⟩,
  ⟨3622551,3897663⟩,
  ⟨3622463,3897582⟩,
  ⟨3622376,3897500⟩,
  ⟨3622289,3897418⟩,
  ⟨3622201,3897337⟩,
  ⟨3622114,3897255⟩,
  ⟨3622027,3897174⟩,
  ⟨3621940,3897092⟩,
  ⟨3621853,3897011⟩,
  ⟨3621765,3896929⟩,
  ⟨3621678,3896848⟩,
  ⟨3621591,3896766⟩,
  ⟨3621504,3896685⟩,
  ⟨3621417,3896604⟩
]

theorem screenA130300Block05920_05952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05920 screenA130300Boundary05952 screenA130300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5920 screenA130300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05952_05984 : List CellEndpoint := [
  ⟨3621330,3896522⟩,
  ⟨3621243,3896441⟩,
  ⟨3621155,3896359⟩,
  ⟨3621068,3896278⟩,
  ⟨3620981,3896197⟩,
  ⟨3620894,3896115⟩,
  ⟨3620807,3896034⟩,
  ⟨3620720,3895953⟩,
  ⟨3620633,3895871⟩,
  ⟨3620546,3895790⟩,
  ⟨3620459,3895709⟩,
  ⟨3620372,3895627⟩,
  ⟨3620285,3895546⟩,
  ⟨3620198,3895465⟩,
  ⟨3620111,3895383⟩,
  ⟨3620024,3895302⟩,
  ⟨3619937,3895221⟩,
  ⟨3619850,3895140⟩,
  ⟨3619763,3895059⟩,
  ⟨3619677,3894977⟩,
  ⟨3619590,3894896⟩,
  ⟨3619503,3894815⟩,
  ⟨3619416,3894734⟩,
  ⟨3619329,3894653⟩,
  ⟨3619242,3894572⟩,
  ⟨3619155,3894490⟩,
  ⟨3619069,3894409⟩,
  ⟨3618982,3894328⟩,
  ⟨3618895,3894247⟩,
  ⟨3618808,3894166⟩,
  ⟨3618722,3894085⟩,
  ⟨3618635,3894004⟩
]

theorem screenA130300Block05952_05984 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05952 screenA130300Boundary05984 screenA130300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5952 screenA130300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05984_06016 : List CellEndpoint := [
  ⟨3618548,3893923⟩,
  ⟨3618461,3893842⟩,
  ⟨3618375,3893761⟩,
  ⟨3618288,3893680⟩,
  ⟨3618201,3893599⟩,
  ⟨3618115,3893518⟩,
  ⟨3618028,3893437⟩,
  ⟨3617941,3893356⟩,
  ⟨3617855,3893275⟩,
  ⟨3617768,3893194⟩,
  ⟨3617682,3893113⟩,
  ⟨3617595,3893032⟩,
  ⟨3617508,3892951⟩,
  ⟨3617422,3892871⟩,
  ⟨3617335,3892790⟩,
  ⟨3617249,3892709⟩,
  ⟨3617162,3892628⟩,
  ⟨3617076,3892547⟩,
  ⟨3616989,3892466⟩,
  ⟨3616903,3892385⟩,
  ⟨3616816,3892305⟩,
  ⟨3616730,3892224⟩,
  ⟨3616643,3892143⟩,
  ⟨3616557,3892062⟩,
  ⟨3616470,3891982⟩,
  ⟨3616384,3891901⟩,
  ⟨3616298,3891820⟩,
  ⟨3616211,3891739⟩,
  ⟨3616125,3891659⟩,
  ⟨3616038,3891578⟩,
  ⟨3615952,3891497⟩,
  ⟨3615866,3891417⟩
]

theorem screenA130300Block05984_06016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05984 screenA130300Boundary06016 screenA130300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5984 screenA130300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06016_06048 : List CellEndpoint := [
  ⟨3615779,3891336⟩,
  ⟨3615693,3891255⟩,
  ⟨3615607,3891175⟩,
  ⟨3615520,3891094⟩,
  ⟨3615434,3891014⟩,
  ⟨3615348,3890933⟩,
  ⟨3615262,3890852⟩,
  ⟨3615175,3890772⟩,
  ⟨3615089,3890691⟩,
  ⟨3615003,3890611⟩,
  ⟨3614917,3890530⟩,
  ⟨3614831,3890450⟩,
  ⟨3614744,3890369⟩,
  ⟨3614658,3890289⟩,
  ⟨3614572,3890208⟩,
  ⟨3614486,3890128⟩,
  ⟨3614400,3890047⟩,
  ⟨3614314,3889967⟩,
  ⟨3614227,3889886⟩,
  ⟨3614141,3889806⟩,
  ⟨3614055,3889725⟩,
  ⟨3613969,3889645⟩,
  ⟨3613883,3889565⟩,
  ⟨3613797,3889484⟩,
  ⟨3613711,3889404⟩,
  ⟨3613625,3889324⟩,
  ⟨3613539,3889243⟩,
  ⟨3613453,3889163⟩,
  ⟨3613367,3889083⟩,
  ⟨3613281,3889002⟩,
  ⟨3613195,3888922⟩,
  ⟨3613109,3888842⟩
]

theorem screenA130300Block06016_06048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06016 screenA130300Boundary06048 screenA130300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6016 screenA130300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06048_06080 : List CellEndpoint := [
  ⟨3613023,3888761⟩,
  ⟨3612937,3888681⟩,
  ⟨3612851,3888601⟩,
  ⟨3612765,3888521⟩,
  ⟨3612680,3888440⟩,
  ⟨3612594,3888360⟩,
  ⟨3612508,3888280⟩,
  ⟨3612422,3888200⟩,
  ⟨3612336,3888120⟩,
  ⟨3612250,3888039⟩,
  ⟨3612165,3887959⟩,
  ⟨3612079,3887879⟩,
  ⟨3611993,3887799⟩,
  ⟨3611907,3887719⟩,
  ⟨3611821,3887639⟩,
  ⟨3611736,3887559⟩,
  ⟨3611650,3887479⟩,
  ⟨3611564,3887398⟩,
  ⟨3611478,3887318⟩,
  ⟨3611393,3887238⟩,
  ⟨3611307,3887158⟩,
  ⟨3611221,3887078⟩,
  ⟨3611136,3886998⟩,
  ⟨3611050,3886918⟩,
  ⟨3610964,3886838⟩,
  ⟨3610879,3886758⟩,
  ⟨3610793,3886678⟩,
  ⟨3610707,3886598⟩,
  ⟨3610622,3886518⟩,
  ⟨3610536,3886438⟩,
  ⟨3610451,3886358⟩,
  ⟨3610365,3886279⟩
]

theorem screenA130300Block06048_06080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06048 screenA130300Boundary06080 screenA130300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6048 screenA130300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06080_06112 : List CellEndpoint := [
  ⟨3610280,3886199⟩,
  ⟨3610194,3886119⟩,
  ⟨3610109,3886039⟩,
  ⟨3610023,3885959⟩,
  ⟨3609938,3885879⟩,
  ⟨3609852,3885799⟩,
  ⟨3609767,3885720⟩,
  ⟨3609681,3885640⟩,
  ⟨3609596,3885560⟩,
  ⟨3609510,3885480⟩,
  ⟨3609425,3885400⟩,
  ⟨3609339,3885321⟩,
  ⟨3609254,3885241⟩,
  ⟨3609169,3885161⟩,
  ⟨3609083,3885081⟩,
  ⟨3608998,3885002⟩,
  ⟨3608912,3884922⟩,
  ⟨3608827,3884842⟩,
  ⟨3608742,3884762⟩,
  ⟨3608656,3884683⟩,
  ⟨3608571,3884603⟩,
  ⟨3608486,3884523⟩,
  ⟨3608401,3884444⟩,
  ⟨3608315,3884364⟩,
  ⟨3608230,3884285⟩,
  ⟨3608145,3884205⟩,
  ⟨3608059,3884125⟩,
  ⟨3607974,3884046⟩,
  ⟨3607889,3883966⟩,
  ⟨3607804,3883887⟩,
  ⟨3607719,3883807⟩,
  ⟨3607633,3883728⟩
]

theorem screenA130300Block06080_06112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06080 screenA130300Boundary06112 screenA130300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6080 screenA130300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06112_06144 : List CellEndpoint := [
  ⟨3607548,3883648⟩,
  ⟨3607463,3883568⟩,
  ⟨3607378,3883489⟩,
  ⟨3607293,3883409⟩,
  ⟨3607208,3883330⟩,
  ⟨3607123,3883251⟩,
  ⟨3607037,3883171⟩,
  ⟨3606952,3883092⟩,
  ⟨3606867,3883012⟩,
  ⟨3606782,3882933⟩,
  ⟨3606697,3882853⟩,
  ⟨3606612,3882774⟩,
  ⟨3606527,3882695⟩,
  ⟨3606442,3882615⟩,
  ⟨3606357,3882536⟩,
  ⟨3606272,3882456⟩,
  ⟨3606187,3882377⟩,
  ⟨3606102,3882298⟩,
  ⟨3606017,3882218⟩,
  ⟨3605932,3882139⟩,
  ⟨3605847,3882060⟩,
  ⟨3605762,3881981⟩,
  ⟨3605678,3881901⟩,
  ⟨3605593,3881822⟩,
  ⟨3605508,3881743⟩,
  ⟨3605423,3881663⟩,
  ⟨3605338,3881584⟩,
  ⟨3605253,3881505⟩,
  ⟨3605168,3881426⟩,
  ⟨3605084,3881347⟩,
  ⟨3604999,3881267⟩,
  ⟨3604914,3881188⟩
]

theorem screenA130300Block06112_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06112 screenA130300Boundary06144 screenA130300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6112 screenA130300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05632_05696 : List CellEndpoint := screenA130300Rows05632_05664++screenA130300Rows05664_05696
theorem screenA130300Block05632_05696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05632 screenA130300Boundary05696 screenA130300Rows05632_05696 :=
  screenA130300Block05632_05664.append screenA130300Block05664_05696

def screenA130300Rows05696_05760 : List CellEndpoint := screenA130300Rows05696_05728++screenA130300Rows05728_05760
theorem screenA130300Block05696_05760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05696 screenA130300Boundary05760 screenA130300Rows05696_05760 :=
  screenA130300Block05696_05728.append screenA130300Block05728_05760

def screenA130300Rows05632_05760 : List CellEndpoint := screenA130300Rows05632_05696++screenA130300Rows05696_05760
theorem screenA130300Block05632_05760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05632 screenA130300Boundary05760 screenA130300Rows05632_05760 :=
  screenA130300Block05632_05696.append screenA130300Block05696_05760

def screenA130300Rows05760_05824 : List CellEndpoint := screenA130300Rows05760_05792++screenA130300Rows05792_05824
theorem screenA130300Block05760_05824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05760 screenA130300Boundary05824 screenA130300Rows05760_05824 :=
  screenA130300Block05760_05792.append screenA130300Block05792_05824

def screenA130300Rows05824_05888 : List CellEndpoint := screenA130300Rows05824_05856++screenA130300Rows05856_05888
theorem screenA130300Block05824_05888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05824 screenA130300Boundary05888 screenA130300Rows05824_05888 :=
  screenA130300Block05824_05856.append screenA130300Block05856_05888

def screenA130300Rows05760_05888 : List CellEndpoint := screenA130300Rows05760_05824++screenA130300Rows05824_05888
theorem screenA130300Block05760_05888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05760 screenA130300Boundary05888 screenA130300Rows05760_05888 :=
  screenA130300Block05760_05824.append screenA130300Block05824_05888

def screenA130300Rows05632_05888 : List CellEndpoint := screenA130300Rows05632_05760++screenA130300Rows05760_05888
theorem screenA130300Block05632_05888 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05632 screenA130300Boundary05888 screenA130300Rows05632_05888 :=
  screenA130300Block05632_05760.append screenA130300Block05760_05888

def screenA130300Rows05888_05952 : List CellEndpoint := screenA130300Rows05888_05920++screenA130300Rows05920_05952
theorem screenA130300Block05888_05952 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05888 screenA130300Boundary05952 screenA130300Rows05888_05952 :=
  screenA130300Block05888_05920.append screenA130300Block05920_05952

def screenA130300Rows05952_06016 : List CellEndpoint := screenA130300Rows05952_05984++screenA130300Rows05984_06016
theorem screenA130300Block05952_06016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05952 screenA130300Boundary06016 screenA130300Rows05952_06016 :=
  screenA130300Block05952_05984.append screenA130300Block05984_06016

def screenA130300Rows05888_06016 : List CellEndpoint := screenA130300Rows05888_05952++screenA130300Rows05952_06016
theorem screenA130300Block05888_06016 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05888 screenA130300Boundary06016 screenA130300Rows05888_06016 :=
  screenA130300Block05888_05952.append screenA130300Block05952_06016

def screenA130300Rows06016_06080 : List CellEndpoint := screenA130300Rows06016_06048++screenA130300Rows06048_06080
theorem screenA130300Block06016_06080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06016 screenA130300Boundary06080 screenA130300Rows06016_06080 :=
  screenA130300Block06016_06048.append screenA130300Block06048_06080

def screenA130300Rows06080_06144 : List CellEndpoint := screenA130300Rows06080_06112++screenA130300Rows06112_06144
theorem screenA130300Block06080_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06080 screenA130300Boundary06144 screenA130300Rows06080_06144 :=
  screenA130300Block06080_06112.append screenA130300Block06112_06144

def screenA130300Rows06016_06144 : List CellEndpoint := screenA130300Rows06016_06080++screenA130300Rows06080_06144
theorem screenA130300Block06016_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06016 screenA130300Boundary06144 screenA130300Rows06016_06144 :=
  screenA130300Block06016_06080.append screenA130300Block06080_06144

def screenA130300Rows05888_06144 : List CellEndpoint := screenA130300Rows05888_06016++screenA130300Rows06016_06144
theorem screenA130300Block05888_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05888 screenA130300Boundary06144 screenA130300Rows05888_06144 :=
  screenA130300Block05888_06016.append screenA130300Block06016_06144

def screenA130300Rows05632_06144 : List CellEndpoint := screenA130300Rows05632_05888++screenA130300Rows05888_06144
theorem screenA130300Block05632_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05632 screenA130300Boundary06144 screenA130300Rows05632_06144 :=
  screenA130300Block05632_05888.append screenA130300Block05888_06144

end V8.RealModel.ScreenGrid
