import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows07168_07200 : List CellEndpoint := [
  ⟨3479369,3764163⟩,
  ⟨3479294,3764094⟩,
  ⟨3479219,3764024⟩,
  ⟨3479144,3763954⟩,
  ⟨3479069,3763884⟩,
  ⟨3478993,3763815⟩,
  ⟨3478918,3763745⟩,
  ⟨3478843,3763675⟩,
  ⟨3478768,3763606⟩,
  ⟨3478693,3763536⟩,
  ⟨3478618,3763466⟩,
  ⟨3478543,3763397⟩,
  ⟨3478467,3763327⟩,
  ⟨3478392,3763258⟩,
  ⟨3478317,3763188⟩,
  ⟨3478242,3763118⟩,
  ⟨3478167,3763049⟩,
  ⟨3478092,3762979⟩,
  ⟨3478017,3762910⟩,
  ⟨3477942,3762840⟩,
  ⟨3477867,3762770⟩,
  ⟨3477792,3762701⟩,
  ⟨3477717,3762631⟩,
  ⟨3477642,3762562⟩,
  ⟨3477567,3762492⟩,
  ⟨3477492,3762423⟩,
  ⟨3477417,3762353⟩,
  ⟨3477342,3762284⟩,
  ⟨3477267,3762214⟩,
  ⟨3477192,3762145⟩,
  ⟨3477117,3762075⟩,
  ⟨3477042,3762006⟩
]

theorem screenA111900Block07168_07200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07168 screenA111900Boundary07200 screenA111900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7168 screenA111900Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07200_07232 : List CellEndpoint := [
  ⟨3476967,3761936⟩,
  ⟨3476892,3761867⟩,
  ⟨3476817,3761797⟩,
  ⟨3476742,3761728⟩,
  ⟨3476667,3761659⟩,
  ⟨3476592,3761589⟩,
  ⟨3476517,3761520⟩,
  ⟨3476443,3761450⟩,
  ⟨3476368,3761381⟩,
  ⟨3476293,3761311⟩,
  ⟨3476218,3761242⟩,
  ⟨3476143,3761173⟩,
  ⟨3476068,3761103⟩,
  ⟨3475993,3761034⟩,
  ⟨3475919,3760965⟩,
  ⟨3475844,3760895⟩,
  ⟨3475769,3760826⟩,
  ⟨3475694,3760757⟩,
  ⟨3475619,3760687⟩,
  ⟨3475545,3760618⟩,
  ⟨3475470,3760549⟩,
  ⟨3475395,3760480⟩,
  ⟨3475320,3760410⟩,
  ⟨3475246,3760341⟩,
  ⟨3475171,3760272⟩,
  ⟨3475096,3760202⟩,
  ⟨3475021,3760133⟩,
  ⟨3474947,3760064⟩,
  ⟨3474872,3759995⟩,
  ⟨3474797,3759926⟩,
  ⟨3474723,3759856⟩,
  ⟨3474648,3759787⟩
]

theorem screenA111900Block07200_07232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07200 screenA111900Boundary07232 screenA111900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7200 screenA111900Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07232_07264 : List CellEndpoint := [
  ⟨3474573,3759718⟩,
  ⟨3474499,3759649⟩,
  ⟨3474424,3759580⟩,
  ⟨3474349,3759510⟩,
  ⟨3474275,3759441⟩,
  ⟨3474200,3759372⟩,
  ⟨3474125,3759303⟩,
  ⟨3474051,3759234⟩,
  ⟨3473976,3759165⟩,
  ⟨3473902,3759096⟩,
  ⟨3473827,3759026⟩,
  ⟨3473752,3758957⟩,
  ⟨3473678,3758888⟩,
  ⟨3473603,3758819⟩,
  ⟨3473529,3758750⟩,
  ⟨3473454,3758681⟩,
  ⟨3473380,3758612⟩,
  ⟨3473305,3758543⟩,
  ⟨3473231,3758474⟩,
  ⟨3473156,3758405⟩,
  ⟨3473082,3758336⟩,
  ⟨3473007,3758267⟩,
  ⟨3472933,3758198⟩,
  ⟨3472858,3758129⟩,
  ⟨3472784,3758060⟩,
  ⟨3472709,3757991⟩,
  ⟨3472635,3757922⟩,
  ⟨3472560,3757853⟩,
  ⟨3472486,3757784⟩,
  ⟨3472412,3757715⟩,
  ⟨3472337,3757646⟩,
  ⟨3472263,3757577⟩
]

theorem screenA111900Block07232_07264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07232 screenA111900Boundary07264 screenA111900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7232 screenA111900Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07264_07296 : List CellEndpoint := [
  ⟨3472188,3757508⟩,
  ⟨3472114,3757439⟩,
  ⟨3472040,3757370⟩,
  ⟨3471965,3757302⟩,
  ⟨3471891,3757233⟩,
  ⟨3471817,3757164⟩,
  ⟨3471742,3757095⟩,
  ⟨3471668,3757026⟩,
  ⟨3471594,3756957⟩,
  ⟨3471519,3756888⟩,
  ⟨3471445,3756819⟩,
  ⟨3471371,3756751⟩,
  ⟨3471296,3756682⟩,
  ⟨3471222,3756613⟩,
  ⟨3471148,3756544⟩,
  ⟨3471074,3756475⟩,
  ⟨3470999,3756407⟩,
  ⟨3470925,3756338⟩,
  ⟨3470851,3756269⟩,
  ⟨3470777,3756200⟩,
  ⟨3470702,3756132⟩,
  ⟨3470628,3756063⟩,
  ⟨3470554,3755994⟩,
  ⟨3470480,3755925⟩,
  ⟨3470405,3755857⟩,
  ⟨3470331,3755788⟩,
  ⟨3470257,3755719⟩,
  ⟨3470183,3755650⟩,
  ⟨3470109,3755582⟩,
  ⟨3470035,3755513⟩,
  ⟨3469960,3755444⟩,
  ⟨3469886,3755376⟩
]

theorem screenA111900Block07264_07296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07264 screenA111900Boundary07296 screenA111900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7264 screenA111900Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07296_07328 : List CellEndpoint := [
  ⟨3469812,3755307⟩,
  ⟨3469738,3755238⟩,
  ⟨3469664,3755170⟩,
  ⟨3469590,3755101⟩,
  ⟨3469516,3755033⟩,
  ⟨3469442,3754964⟩,
  ⟨3469368,3754895⟩,
  ⟨3469294,3754827⟩,
  ⟨3469220,3754758⟩,
  ⟨3469146,3754690⟩,
  ⟨3469071,3754621⟩,
  ⟨3468997,3754552⟩,
  ⟨3468923,3754484⟩,
  ⟨3468849,3754415⟩,
  ⟨3468775,3754347⟩,
  ⟨3468701,3754278⟩,
  ⟨3468627,3754210⟩,
  ⟨3468553,3754141⟩,
  ⟨3468479,3754073⟩,
  ⟨3468406,3754004⟩,
  ⟨3468332,3753936⟩,
  ⟨3468258,3753867⟩,
  ⟨3468184,3753799⟩,
  ⟨3468110,3753730⟩,
  ⟨3468036,3753662⟩,
  ⟨3467962,3753593⟩,
  ⟨3467888,3753525⟩,
  ⟨3467814,3753456⟩,
  ⟨3467740,3753388⟩,
  ⟨3467666,3753320⟩,
  ⟨3467592,3753251⟩,
  ⟨3467519,3753183⟩
]

theorem screenA111900Block07296_07328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07296 screenA111900Boundary07328 screenA111900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7296 screenA111900Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07328_07360 : List CellEndpoint := [
  ⟨3467445,3753114⟩,
  ⟨3467371,3753046⟩,
  ⟨3467297,3752978⟩,
  ⟨3467223,3752909⟩,
  ⟨3467149,3752841⟩,
  ⟨3467076,3752773⟩,
  ⟨3467002,3752704⟩,
  ⟨3466928,3752636⟩,
  ⟨3466854,3752568⟩,
  ⟨3466780,3752499⟩,
  ⟨3466707,3752431⟩,
  ⟨3466633,3752363⟩,
  ⟨3466559,3752294⟩,
  ⟨3466485,3752226⟩,
  ⟨3466412,3752158⟩,
  ⟨3466338,3752090⟩,
  ⟨3466264,3752021⟩,
  ⟨3466191,3751953⟩,
  ⟨3466117,3751885⟩,
  ⟨3466043,3751817⟩,
  ⟨3465970,3751748⟩,
  ⟨3465896,3751680⟩,
  ⟨3465822,3751612⟩,
  ⟨3465749,3751544⟩,
  ⟨3465675,3751475⟩,
  ⟨3465601,3751407⟩,
  ⟨3465528,3751339⟩,
  ⟨3465454,3751271⟩,
  ⟨3465380,3751203⟩,
  ⟨3465307,3751135⟩,
  ⟨3465233,3751066⟩,
  ⟨3465160,3750998⟩
]

theorem screenA111900Block07328_07360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07328 screenA111900Boundary07360 screenA111900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7328 screenA111900Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07360_07392 : List CellEndpoint := [
  ⟨3465086,3750930⟩,
  ⟨3465012,3750862⟩,
  ⟨3464939,3750794⟩,
  ⟨3464865,3750726⟩,
  ⟨3464792,3750658⟩,
  ⟨3464718,3750590⟩,
  ⟨3464645,3750522⟩,
  ⟨3464571,3750454⟩,
  ⟨3464498,3750385⟩,
  ⟨3464424,3750317⟩,
  ⟨3464351,3750249⟩,
  ⟨3464277,3750181⟩,
  ⟨3464204,3750113⟩,
  ⟨3464130,3750045⟩,
  ⟨3464057,3749977⟩,
  ⟨3463983,3749909⟩,
  ⟨3463910,3749841⟩,
  ⟨3463836,3749773⟩,
  ⟨3463763,3749705⟩,
  ⟨3463689,3749637⟩,
  ⟨3463616,3749569⟩,
  ⟨3463542,3749501⟩,
  ⟨3463469,3749433⟩,
  ⟨3463396,3749365⟩,
  ⟨3463322,3749298⟩,
  ⟨3463249,3749230⟩,
  ⟨3463176,3749162⟩,
  ⟨3463102,3749094⟩,
  ⟨3463029,3749026⟩,
  ⟨3462955,3748958⟩,
  ⟨3462882,3748890⟩,
  ⟨3462809,3748822⟩
]

theorem screenA111900Block07360_07392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07360 screenA111900Boundary07392 screenA111900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7360 screenA111900Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07392_07424 : List CellEndpoint := [
  ⟨3462735,3748754⟩,
  ⟨3462662,3748686⟩,
  ⟨3462589,3748619⟩,
  ⟨3462516,3748551⟩,
  ⟨3462442,3748483⟩,
  ⟨3462369,3748415⟩,
  ⟨3462296,3748347⟩,
  ⟨3462222,3748279⟩,
  ⟨3462149,3748212⟩,
  ⟨3462076,3748144⟩,
  ⟨3462003,3748076⟩,
  ⟨3461929,3748008⟩,
  ⟨3461856,3747940⟩,
  ⟨3461783,3747873⟩,
  ⟨3461710,3747805⟩,
  ⟨3461637,3747737⟩,
  ⟨3461563,3747669⟩,
  ⟨3461490,3747602⟩,
  ⟨3461417,3747534⟩,
  ⟨3461344,3747466⟩,
  ⟨3461271,3747399⟩,
  ⟨3461198,3747331⟩,
  ⟨3461124,3747263⟩,
  ⟨3461051,3747196⟩,
  ⟨3460978,3747128⟩,
  ⟨3460905,3747060⟩,
  ⟨3460832,3746993⟩,
  ⟨3460759,3746925⟩,
  ⟨3460686,3746857⟩,
  ⟨3460613,3746790⟩,
  ⟨3460540,3746722⟩,
  ⟨3460467,3746654⟩
]

theorem screenA111900Block07392_07424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07392 screenA111900Boundary07424 screenA111900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7392 screenA111900Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07424_07456 : List CellEndpoint := [
  ⟨3460394,3746587⟩,
  ⟨3460320,3746519⟩,
  ⟨3460247,3746452⟩,
  ⟨3460174,3746384⟩,
  ⟨3460101,3746316⟩,
  ⟨3460028,3746249⟩,
  ⟨3459955,3746181⟩,
  ⟨3459882,3746114⟩,
  ⟨3459809,3746046⟩,
  ⟨3459736,3745979⟩,
  ⟨3459663,3745911⟩,
  ⟨3459590,3745843⟩,
  ⟨3459517,3745776⟩,
  ⟨3459445,3745708⟩,
  ⟨3459372,3745641⟩,
  ⟨3459299,3745573⟩,
  ⟨3459226,3745506⟩,
  ⟨3459153,3745439⟩,
  ⟨3459080,3745371⟩,
  ⟨3459007,3745304⟩,
  ⟨3458934,3745236⟩,
  ⟨3458861,3745169⟩,
  ⟨3458788,3745101⟩,
  ⟨3458715,3745034⟩,
  ⟨3458643,3744966⟩,
  ⟨3458570,3744899⟩,
  ⟨3458497,3744832⟩,
  ⟨3458424,3744764⟩,
  ⟨3458351,3744697⟩,
  ⟨3458278,3744629⟩,
  ⟨3458206,3744562⟩,
  ⟨3458133,3744495⟩
]

theorem screenA111900Block07424_07456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07424 screenA111900Boundary07456 screenA111900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7424 screenA111900Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07456_07488 : List CellEndpoint := [
  ⟨3458060,3744427⟩,
  ⟨3457987,3744360⟩,
  ⟨3457914,3744293⟩,
  ⟨3457842,3744225⟩,
  ⟨3457769,3744158⟩,
  ⟨3457696,3744091⟩,
  ⟨3457623,3744023⟩,
  ⟨3457551,3743956⟩,
  ⟨3457478,3743889⟩,
  ⟨3457405,3743821⟩,
  ⟨3457332,3743754⟩,
  ⟨3457260,3743687⟩,
  ⟨3457187,3743620⟩,
  ⟨3457114,3743552⟩,
  ⟨3457042,3743485⟩,
  ⟨3456969,3743418⟩,
  ⟨3456896,3743351⟩,
  ⟨3456824,3743283⟩,
  ⟨3456751,3743216⟩,
  ⟨3456678,3743149⟩,
  ⟨3456606,3743082⟩,
  ⟨3456533,3743015⟩,
  ⟨3456460,3742947⟩,
  ⟨3456388,3742880⟩,
  ⟨3456315,3742813⟩,
  ⟨3456243,3742746⟩,
  ⟨3456170,3742679⟩,
  ⟨3456097,3742612⟩,
  ⟨3456025,3742545⟩,
  ⟨3455952,3742477⟩,
  ⟨3455880,3742410⟩,
  ⟨3455807,3742343⟩
]

theorem screenA111900Block07456_07488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07456 screenA111900Boundary07488 screenA111900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7456 screenA111900Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07488_07520 : List CellEndpoint := [
  ⟨3455735,3742276⟩,
  ⟨3455662,3742209⟩,
  ⟨3455589,3742142⟩,
  ⟨3455517,3742075⟩,
  ⟨3455444,3742008⟩,
  ⟨3455372,3741941⟩,
  ⟨3455299,3741874⟩,
  ⟨3455227,3741807⟩,
  ⟨3455154,3741740⟩,
  ⟨3455082,3741672⟩,
  ⟨3455010,3741605⟩,
  ⟨3454937,3741538⟩,
  ⟨3454865,3741471⟩,
  ⟨3454792,3741404⟩,
  ⟨3454720,3741337⟩,
  ⟨3454647,3741270⟩,
  ⟨3454575,3741203⟩,
  ⟨3454503,3741136⟩,
  ⟨3454430,3741070⟩,
  ⟨3454358,3741003⟩,
  ⟨3454285,3740936⟩,
  ⟨3454213,3740869⟩,
  ⟨3454141,3740802⟩,
  ⟨3454068,3740735⟩,
  ⟨3453996,3740668⟩,
  ⟨3453924,3740601⟩,
  ⟨3453851,3740534⟩,
  ⟨3453779,3740467⟩,
  ⟨3453707,3740400⟩,
  ⟨3453634,3740333⟩,
  ⟨3453562,3740267⟩,
  ⟨3453490,3740200⟩
]

theorem screenA111900Block07488_07520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07488 screenA111900Boundary07520 screenA111900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7488 screenA111900Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07520_07552 : List CellEndpoint := [
  ⟨3453417,3740133⟩,
  ⟨3453345,3740066⟩,
  ⟨3453273,3739999⟩,
  ⟨3453201,3739932⟩,
  ⟨3453128,3739866⟩,
  ⟨3453056,3739799⟩,
  ⟨3452984,3739732⟩,
  ⟨3452912,3739665⟩,
  ⟨3452839,3739598⟩,
  ⟨3452767,3739532⟩,
  ⟨3452695,3739465⟩,
  ⟨3452623,3739398⟩,
  ⟨3452551,3739331⟩,
  ⟨3452478,3739265⟩,
  ⟨3452406,3739198⟩,
  ⟨3452334,3739131⟩,
  ⟨3452262,3739064⟩,
  ⟨3452190,3738998⟩,
  ⟨3452118,3738931⟩,
  ⟨3452046,3738864⟩,
  ⟨3451973,3738797⟩,
  ⟨3451901,3738731⟩,
  ⟨3451829,3738664⟩,
  ⟨3451757,3738597⟩,
  ⟨3451685,3738531⟩,
  ⟨3451613,3738464⟩,
  ⟨3451541,3738397⟩,
  ⟨3451469,3738331⟩,
  ⟨3451397,3738264⟩,
  ⟨3451325,3738198⟩,
  ⟨3451253,3738131⟩,
  ⟨3451181,3738064⟩
]

theorem screenA111900Block07520_07552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07520 screenA111900Boundary07552 screenA111900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7520 screenA111900Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07552_07584 : List CellEndpoint := [
  ⟨3451108,3737998⟩,
  ⟨3451036,3737931⟩,
  ⟨3450964,3737865⟩,
  ⟨3450892,3737798⟩,
  ⟨3450820,3737731⟩,
  ⟨3450748,3737665⟩,
  ⟨3450676,3737598⟩,
  ⟨3450604,3737532⟩,
  ⟨3450532,3737465⟩,
  ⟨3450460,3737399⟩,
  ⟨3450389,3737332⟩,
  ⟨3450317,3737266⟩,
  ⟨3450245,3737199⟩,
  ⟨3450173,3737133⟩,
  ⟨3450101,3737066⟩,
  ⟨3450029,3737000⟩,
  ⟨3449957,3736933⟩,
  ⟨3449885,3736867⟩,
  ⟨3449813,3736800⟩,
  ⟨3449741,3736734⟩,
  ⟨3449669,3736667⟩,
  ⟨3449597,3736601⟩,
  ⟨3449526,3736534⟩,
  ⟨3449454,3736468⟩,
  ⟨3449382,3736402⟩,
  ⟨3449310,3736335⟩,
  ⟨3449238,3736269⟩,
  ⟨3449166,3736202⟩,
  ⟨3449095,3736136⟩,
  ⟨3449023,3736070⟩,
  ⟨3448951,3736003⟩,
  ⟨3448879,3735937⟩
]

theorem screenA111900Block07552_07584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07552 screenA111900Boundary07584 screenA111900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7552 screenA111900Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07584_07616 : List CellEndpoint := [
  ⟨3448807,3735871⟩,
  ⟨3448736,3735804⟩,
  ⟨3448664,3735738⟩,
  ⟨3448592,3735671⟩,
  ⟨3448520,3735605⟩,
  ⟨3448449,3735539⟩,
  ⟨3448377,3735473⟩,
  ⟨3448305,3735406⟩,
  ⟨3448233,3735340⟩,
  ⟨3448162,3735274⟩,
  ⟨3448090,3735207⟩,
  ⟨3448018,3735141⟩,
  ⟨3447947,3735075⟩,
  ⟨3447875,3735009⟩,
  ⟨3447803,3734942⟩,
  ⟨3447732,3734876⟩,
  ⟨3447660,3734810⟩,
  ⟨3447588,3734744⟩,
  ⟨3447517,3734677⟩,
  ⟨3447445,3734611⟩,
  ⟨3447373,3734545⟩,
  ⟨3447302,3734479⟩,
  ⟨3447230,3734413⟩,
  ⟨3447159,3734346⟩,
  ⟨3447087,3734280⟩,
  ⟨3447015,3734214⟩,
  ⟨3446944,3734148⟩,
  ⟨3446872,3734082⟩,
  ⟨3446801,3734016⟩,
  ⟨3446729,3733950⟩,
  ⟨3446658,3733883⟩,
  ⟨3446586,3733817⟩
]

theorem screenA111900Block07584_07616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07584 screenA111900Boundary07616 screenA111900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7584 screenA111900Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07616_07648 : List CellEndpoint := [
  ⟨3446515,3733751⟩,
  ⟨3446443,3733685⟩,
  ⟨3446372,3733619⟩,
  ⟨3446300,3733553⟩,
  ⟨3446229,3733487⟩,
  ⟨3446157,3733421⟩,
  ⟨3446086,3733355⟩,
  ⟨3446014,3733289⟩,
  ⟨3445943,3733223⟩,
  ⟨3445871,3733157⟩,
  ⟨3445800,3733090⟩,
  ⟨3445728,3733024⟩,
  ⟨3445657,3732958⟩,
  ⟨3445585,3732892⟩,
  ⟨3445514,3732826⟩,
  ⟨3445443,3732760⟩,
  ⟨3445371,3732694⟩,
  ⟨3445300,3732628⟩,
  ⟨3445228,3732562⟩,
  ⟨3445157,3732497⟩,
  ⟨3445086,3732431⟩,
  ⟨3445014,3732365⟩,
  ⟨3444943,3732299⟩,
  ⟨3444872,3732233⟩,
  ⟨3444800,3732167⟩,
  ⟨3444729,3732101⟩,
  ⟨3444657,3732035⟩,
  ⟨3444586,3731969⟩,
  ⟨3444515,3731903⟩,
  ⟨3444444,3731837⟩,
  ⟨3444372,3731771⟩,
  ⟨3444301,3731706⟩
]

theorem screenA111900Block07616_07648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07616 screenA111900Boundary07648 screenA111900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7616 screenA111900Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07648_07680 : List CellEndpoint := [
  ⟨3444230,3731640⟩,
  ⟨3444158,3731574⟩,
  ⟨3444087,3731508⟩,
  ⟨3444016,3731442⟩,
  ⟨3443945,3731376⟩,
  ⟨3443873,3731310⟩,
  ⟨3443802,3731245⟩,
  ⟨3443731,3731179⟩,
  ⟨3443660,3731113⟩,
  ⟨3443588,3731047⟩,
  ⟨3443517,3730981⟩,
  ⟨3443446,3730916⟩,
  ⟨3443375,3730850⟩,
  ⟨3443304,3730784⟩,
  ⟨3443232,3730718⟩,
  ⟨3443161,3730653⟩,
  ⟨3443090,3730587⟩,
  ⟨3443019,3730521⟩,
  ⟨3442948,3730455⟩,
  ⟨3442877,3730390⟩,
  ⟨3442805,3730324⟩,
  ⟨3442734,3730258⟩,
  ⟨3442663,3730192⟩,
  ⟨3442592,3730127⟩,
  ⟨3442521,3730061⟩,
  ⟨3442450,3729995⟩,
  ⟨3442379,3729930⟩,
  ⟨3442308,3729864⟩,
  ⟨3442237,3729798⟩,
  ⟨3442166,3729733⟩,
  ⟨3442094,3729667⟩,
  ⟨3442023,3729602⟩
]

theorem screenA111900Block07648_07680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07648 screenA111900Boundary07680 screenA111900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7648 screenA111900Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07168_07232 : List CellEndpoint := screenA111900Rows07168_07200++screenA111900Rows07200_07232
theorem screenA111900Block07168_07232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07168 screenA111900Boundary07232 screenA111900Rows07168_07232 :=
  screenA111900Block07168_07200.append screenA111900Block07200_07232

def screenA111900Rows07232_07296 : List CellEndpoint := screenA111900Rows07232_07264++screenA111900Rows07264_07296
theorem screenA111900Block07232_07296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07232 screenA111900Boundary07296 screenA111900Rows07232_07296 :=
  screenA111900Block07232_07264.append screenA111900Block07264_07296

def screenA111900Rows07168_07296 : List CellEndpoint := screenA111900Rows07168_07232++screenA111900Rows07232_07296
theorem screenA111900Block07168_07296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07168 screenA111900Boundary07296 screenA111900Rows07168_07296 :=
  screenA111900Block07168_07232.append screenA111900Block07232_07296

def screenA111900Rows07296_07360 : List CellEndpoint := screenA111900Rows07296_07328++screenA111900Rows07328_07360
theorem screenA111900Block07296_07360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07296 screenA111900Boundary07360 screenA111900Rows07296_07360 :=
  screenA111900Block07296_07328.append screenA111900Block07328_07360

def screenA111900Rows07360_07424 : List CellEndpoint := screenA111900Rows07360_07392++screenA111900Rows07392_07424
theorem screenA111900Block07360_07424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07360 screenA111900Boundary07424 screenA111900Rows07360_07424 :=
  screenA111900Block07360_07392.append screenA111900Block07392_07424

def screenA111900Rows07296_07424 : List CellEndpoint := screenA111900Rows07296_07360++screenA111900Rows07360_07424
theorem screenA111900Block07296_07424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07296 screenA111900Boundary07424 screenA111900Rows07296_07424 :=
  screenA111900Block07296_07360.append screenA111900Block07360_07424

def screenA111900Rows07168_07424 : List CellEndpoint := screenA111900Rows07168_07296++screenA111900Rows07296_07424
theorem screenA111900Block07168_07424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07168 screenA111900Boundary07424 screenA111900Rows07168_07424 :=
  screenA111900Block07168_07296.append screenA111900Block07296_07424

def screenA111900Rows07424_07488 : List CellEndpoint := screenA111900Rows07424_07456++screenA111900Rows07456_07488
theorem screenA111900Block07424_07488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07424 screenA111900Boundary07488 screenA111900Rows07424_07488 :=
  screenA111900Block07424_07456.append screenA111900Block07456_07488

def screenA111900Rows07488_07552 : List CellEndpoint := screenA111900Rows07488_07520++screenA111900Rows07520_07552
theorem screenA111900Block07488_07552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07488 screenA111900Boundary07552 screenA111900Rows07488_07552 :=
  screenA111900Block07488_07520.append screenA111900Block07520_07552

def screenA111900Rows07424_07552 : List CellEndpoint := screenA111900Rows07424_07488++screenA111900Rows07488_07552
theorem screenA111900Block07424_07552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07424 screenA111900Boundary07552 screenA111900Rows07424_07552 :=
  screenA111900Block07424_07488.append screenA111900Block07488_07552

def screenA111900Rows07552_07616 : List CellEndpoint := screenA111900Rows07552_07584++screenA111900Rows07584_07616
theorem screenA111900Block07552_07616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07552 screenA111900Boundary07616 screenA111900Rows07552_07616 :=
  screenA111900Block07552_07584.append screenA111900Block07584_07616

def screenA111900Rows07616_07680 : List CellEndpoint := screenA111900Rows07616_07648++screenA111900Rows07648_07680
theorem screenA111900Block07616_07680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07616 screenA111900Boundary07680 screenA111900Rows07616_07680 :=
  screenA111900Block07616_07648.append screenA111900Block07648_07680

def screenA111900Rows07552_07680 : List CellEndpoint := screenA111900Rows07552_07616++screenA111900Rows07616_07680
theorem screenA111900Block07552_07680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07552 screenA111900Boundary07680 screenA111900Rows07552_07680 :=
  screenA111900Block07552_07616.append screenA111900Block07616_07680

def screenA111900Rows07424_07680 : List CellEndpoint := screenA111900Rows07424_07552++screenA111900Rows07552_07680
theorem screenA111900Block07424_07680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07424 screenA111900Boundary07680 screenA111900Rows07424_07680 :=
  screenA111900Block07424_07552.append screenA111900Block07552_07680

def screenA111900Rows07168_07680 : List CellEndpoint := screenA111900Rows07168_07424++screenA111900Rows07424_07680
theorem screenA111900Block07168_07680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07168 screenA111900Boundary07680 screenA111900Rows07168_07680 :=
  screenA111900Block07168_07424.append screenA111900Block07424_07680

end V8.RealModel.ScreenGrid
