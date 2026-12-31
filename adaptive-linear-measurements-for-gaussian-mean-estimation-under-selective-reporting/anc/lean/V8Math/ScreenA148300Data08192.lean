import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows08192_08224 : List CellEndpoint := [
  ⟨3489650,3774518⟩,
  ⟨3489584,3774457⟩,
  ⟨3489518,3774397⟩,
  ⟨3489452,3774336⟩,
  ⟨3489386,3774275⟩,
  ⟨3489320,3774214⟩,
  ⟨3489254,3774153⟩,
  ⟨3489188,3774092⟩,
  ⟨3489122,3774032⟩,
  ⟨3489056,3773971⟩,
  ⟨3488990,3773910⟩,
  ⟨3488924,3773849⟩,
  ⟨3488858,3773788⟩,
  ⟨3488792,3773728⟩,
  ⟨3488726,3773667⟩,
  ⟨3488660,3773606⟩,
  ⟨3488594,3773545⟩,
  ⟨3488528,3773485⟩,
  ⟨3488462,3773424⟩,
  ⟨3488396,3773363⟩,
  ⟨3488330,3773302⟩,
  ⟨3488264,3773242⟩,
  ⟨3488198,3773181⟩,
  ⟨3488132,3773120⟩,
  ⟨3488066,3773059⟩,
  ⟨3488000,3772999⟩,
  ⟨3487934,3772938⟩,
  ⟨3487869,3772877⟩,
  ⟨3487803,3772817⟩,
  ⟨3487737,3772756⟩,
  ⟨3487671,3772695⟩,
  ⟨3487605,3772635⟩
]

theorem screenA148300Block08192_08224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary08224 screenA148300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8192 screenA148300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08224_08256 : List CellEndpoint := [
  ⟨3487539,3772574⟩,
  ⟨3487473,3772513⟩,
  ⟨3487407,3772453⟩,
  ⟨3487342,3772392⟩,
  ⟨3487276,3772331⟩,
  ⟨3487210,3772271⟩,
  ⟨3487144,3772210⟩,
  ⟨3487078,3772150⟩,
  ⟨3487013,3772089⟩,
  ⟨3486947,3772028⟩,
  ⟨3486881,3771968⟩,
  ⟨3486815,3771907⟩,
  ⟨3486749,3771847⟩,
  ⟨3486684,3771786⟩,
  ⟨3486618,3771725⟩,
  ⟨3486552,3771665⟩,
  ⟨3486486,3771604⟩,
  ⟨3486421,3771544⟩,
  ⟨3486355,3771483⟩,
  ⟨3486289,3771423⟩,
  ⟨3486223,3771362⟩,
  ⟨3486158,3771302⟩,
  ⟨3486092,3771241⟩,
  ⟨3486026,3771181⟩,
  ⟨3485961,3771120⟩,
  ⟨3485895,3771060⟩,
  ⟨3485829,3770999⟩,
  ⟨3485763,3770939⟩,
  ⟨3485698,3770878⟩,
  ⟨3485632,3770818⟩,
  ⟨3485566,3770757⟩,
  ⟨3485501,3770697⟩
]

theorem screenA148300Block08224_08256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08224 screenA148300Boundary08256 screenA148300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8224 screenA148300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08256_08288 : List CellEndpoint := [
  ⟨3485435,3770636⟩,
  ⟨3485370,3770576⟩,
  ⟨3485304,3770515⟩,
  ⟨3485238,3770455⟩,
  ⟨3485173,3770395⟩,
  ⟨3485107,3770334⟩,
  ⟨3485041,3770274⟩,
  ⟨3484976,3770213⟩,
  ⟨3484910,3770153⟩,
  ⟨3484845,3770093⟩,
  ⟨3484779,3770032⟩,
  ⟨3484713,3769972⟩,
  ⟨3484648,3769911⟩,
  ⟨3484582,3769851⟩,
  ⟨3484517,3769791⟩,
  ⟨3484451,3769730⟩,
  ⟨3484386,3769670⟩,
  ⟨3484320,3769610⟩,
  ⟨3484255,3769549⟩,
  ⟨3484189,3769489⟩,
  ⟨3484124,3769429⟩,
  ⟨3484058,3769368⟩,
  ⟨3483993,3769308⟩,
  ⟨3483927,3769248⟩,
  ⟨3483862,3769187⟩,
  ⟨3483796,3769127⟩,
  ⟨3483731,3769067⟩,
  ⟨3483665,3769006⟩,
  ⟨3483600,3768946⟩,
  ⟨3483534,3768886⟩,
  ⟨3483469,3768826⟩,
  ⟨3483403,3768765⟩
]

theorem screenA148300Block08256_08288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08256 screenA148300Boundary08288 screenA148300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8256 screenA148300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08288_08320 : List CellEndpoint := [
  ⟨3483338,3768705⟩,
  ⟨3483272,3768645⟩,
  ⟨3483207,3768585⟩,
  ⟨3483142,3768524⟩,
  ⟨3483076,3768464⟩,
  ⟨3483011,3768404⟩,
  ⟨3482945,3768344⟩,
  ⟨3482880,3768284⟩,
  ⟨3482815,3768223⟩,
  ⟨3482749,3768163⟩,
  ⟨3482684,3768103⟩,
  ⟨3482618,3768043⟩,
  ⟨3482553,3767983⟩,
  ⟨3482488,3767923⟩,
  ⟨3482422,3767862⟩,
  ⟨3482357,3767802⟩,
  ⟨3482292,3767742⟩,
  ⟨3482226,3767682⟩,
  ⟨3482161,3767622⟩,
  ⟨3482096,3767562⟩,
  ⟨3482030,3767502⟩,
  ⟨3481965,3767441⟩,
  ⟨3481900,3767381⟩,
  ⟨3481834,3767321⟩,
  ⟨3481769,3767261⟩,
  ⟨3481704,3767201⟩,
  ⟨3481639,3767141⟩,
  ⟨3481573,3767081⟩,
  ⟨3481508,3767021⟩,
  ⟨3481443,3766961⟩,
  ⟨3481377,3766901⟩,
  ⟨3481312,3766841⟩
]

theorem screenA148300Block08288_08320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08288 screenA148300Boundary08320 screenA148300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8288 screenA148300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08320_08352 : List CellEndpoint := [
  ⟨3481247,3766781⟩,
  ⟨3481182,3766721⟩,
  ⟨3481116,3766661⟩,
  ⟨3481051,3766601⟩,
  ⟨3480986,3766541⟩,
  ⟨3480921,3766481⟩,
  ⟨3480856,3766421⟩,
  ⟨3480790,3766361⟩,
  ⟨3480725,3766301⟩,
  ⟨3480660,3766241⟩,
  ⟨3480595,3766181⟩,
  ⟨3480530,3766121⟩,
  ⟨3480465,3766061⟩,
  ⟨3480399,3766001⟩,
  ⟨3480334,3765941⟩,
  ⟨3480269,3765881⟩,
  ⟨3480204,3765821⟩,
  ⟨3480139,3765761⟩,
  ⟨3480074,3765701⟩,
  ⟨3480009,3765641⟩,
  ⟨3479943,3765581⟩,
  ⟨3479878,3765521⟩,
  ⟨3479813,3765461⟩,
  ⟨3479748,3765401⟩,
  ⟨3479683,3765342⟩,
  ⟨3479618,3765282⟩,
  ⟨3479553,3765222⟩,
  ⟨3479488,3765162⟩,
  ⟨3479423,3765102⟩,
  ⟨3479358,3765042⟩,
  ⟨3479293,3764982⟩,
  ⟨3479228,3764922⟩
]

theorem screenA148300Block08320_08352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08320 screenA148300Boundary08352 screenA148300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8320 screenA148300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08352_08384 : List CellEndpoint := [
  ⟨3479163,3764863⟩,
  ⟨3479098,3764803⟩,
  ⟨3479033,3764743⟩,
  ⟨3478968,3764683⟩,
  ⟨3478902,3764623⟩,
  ⟨3478837,3764564⟩,
  ⟨3478772,3764504⟩,
  ⟨3478707,3764444⟩,
  ⟨3478643,3764384⟩,
  ⟨3478578,3764324⟩,
  ⟨3478513,3764265⟩,
  ⟨3478448,3764205⟩,
  ⟨3478383,3764145⟩,
  ⟨3478318,3764085⟩,
  ⟨3478253,3764026⟩,
  ⟨3478188,3763966⟩,
  ⟨3478123,3763906⟩,
  ⟨3478058,3763846⟩,
  ⟨3477993,3763787⟩,
  ⟨3477928,3763727⟩,
  ⟨3477863,3763667⟩,
  ⟨3477798,3763607⟩,
  ⟨3477733,3763548⟩,
  ⟨3477668,3763488⟩,
  ⟨3477604,3763428⟩,
  ⟨3477539,3763369⟩,
  ⟨3477474,3763309⟩,
  ⟨3477409,3763249⟩,
  ⟨3477344,3763190⟩,
  ⟨3477279,3763130⟩,
  ⟨3477214,3763070⟩,
  ⟨3477150,3763011⟩
]

theorem screenA148300Block08352_08384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08352 screenA148300Boundary08384 screenA148300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8352 screenA148300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08384_08416 : List CellEndpoint := [
  ⟨3477085,3762951⟩,
  ⟨3477020,3762891⟩,
  ⟨3476955,3762832⟩,
  ⟨3476890,3762772⟩,
  ⟨3476825,3762713⟩,
  ⟨3476761,3762653⟩,
  ⟨3476696,3762593⟩,
  ⟨3476631,3762534⟩,
  ⟨3476566,3762474⟩,
  ⟨3476502,3762415⟩,
  ⟨3476437,3762355⟩,
  ⟨3476372,3762296⟩,
  ⟨3476307,3762236⟩,
  ⟨3476243,3762176⟩,
  ⟨3476178,3762117⟩,
  ⟨3476113,3762057⟩,
  ⟨3476048,3761998⟩,
  ⟨3475984,3761938⟩,
  ⟨3475919,3761879⟩,
  ⟨3475854,3761819⟩,
  ⟨3475789,3761760⟩,
  ⟨3475725,3761700⟩,
  ⟨3475660,3761641⟩,
  ⟨3475595,3761581⟩,
  ⟨3475531,3761522⟩,
  ⟨3475466,3761462⟩,
  ⟨3475401,3761403⟩,
  ⟨3475337,3761343⟩,
  ⟨3475272,3761284⟩,
  ⟨3475207,3761224⟩,
  ⟨3475143,3761165⟩,
  ⟨3475078,3761105⟩
]

theorem screenA148300Block08384_08416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08384 screenA148300Boundary08416 screenA148300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8384 screenA148300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08416_08448 : List CellEndpoint := [
  ⟨3475013,3761046⟩,
  ⟨3474949,3760987⟩,
  ⟨3474884,3760927⟩,
  ⟨3474820,3760868⟩,
  ⟨3474755,3760808⟩,
  ⟨3474690,3760749⟩,
  ⟨3474626,3760689⟩,
  ⟨3474561,3760630⟩,
  ⟨3474497,3760571⟩,
  ⟨3474432,3760511⟩,
  ⟨3474367,3760452⟩,
  ⟨3474303,3760393⟩,
  ⟨3474238,3760333⟩,
  ⟨3474174,3760274⟩,
  ⟨3474109,3760214⟩,
  ⟨3474045,3760155⟩,
  ⟨3473980,3760096⟩,
  ⟨3473916,3760036⟩,
  ⟨3473851,3759977⟩,
  ⟨3473787,3759918⟩,
  ⟨3473722,3759859⟩,
  ⟨3473658,3759799⟩,
  ⟨3473593,3759740⟩,
  ⟨3473529,3759681⟩,
  ⟨3473464,3759621⟩,
  ⟨3473400,3759562⟩,
  ⟨3473335,3759503⟩,
  ⟨3473271,3759443⟩,
  ⟨3473206,3759384⟩,
  ⟨3473142,3759325⟩,
  ⟨3473077,3759266⟩,
  ⟨3473013,3759206⟩
]

theorem screenA148300Block08416_08448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08416 screenA148300Boundary08448 screenA148300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8416 screenA148300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08448_08480 : List CellEndpoint := [
  ⟨3472948,3759147⟩,
  ⟨3472884,3759088⟩,
  ⟨3472820,3759029⟩,
  ⟨3472755,3758970⟩,
  ⟨3472691,3758910⟩,
  ⟨3472626,3758851⟩,
  ⟨3472562,3758792⟩,
  ⟨3472497,3758733⟩,
  ⟨3472433,3758674⟩,
  ⟨3472369,3758614⟩,
  ⟨3472304,3758555⟩,
  ⟨3472240,3758496⟩,
  ⟨3472176,3758437⟩,
  ⟨3472111,3758378⟩,
  ⟨3472047,3758319⟩,
  ⟨3471983,3758259⟩,
  ⟨3471918,3758200⟩,
  ⟨3471854,3758141⟩,
  ⟨3471790,3758082⟩,
  ⟨3471725,3758023⟩,
  ⟨3471661,3757964⟩,
  ⟨3471597,3757905⟩,
  ⟨3471532,3757846⟩,
  ⟨3471468,3757786⟩,
  ⟨3471404,3757727⟩,
  ⟨3471339,3757668⟩,
  ⟨3471275,3757609⟩,
  ⟨3471211,3757550⟩,
  ⟨3471147,3757491⟩,
  ⟨3471082,3757432⟩,
  ⟨3471018,3757373⟩,
  ⟨3470954,3757314⟩
]

theorem screenA148300Block08448_08480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08448 screenA148300Boundary08480 screenA148300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8448 screenA148300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08480_08512 : List CellEndpoint := [
  ⟨3470890,3757255⟩,
  ⟨3470825,3757196⟩,
  ⟨3470761,3757137⟩,
  ⟨3470697,3757078⟩,
  ⟨3470633,3757019⟩,
  ⟨3470568,3756960⟩,
  ⟨3470504,3756901⟩,
  ⟨3470440,3756842⟩,
  ⟨3470376,3756783⟩,
  ⟨3470312,3756724⟩,
  ⟨3470247,3756665⟩,
  ⟨3470183,3756606⟩,
  ⟨3470119,3756547⟩,
  ⟨3470055,3756488⟩,
  ⟨3469991,3756429⟩,
  ⟨3469927,3756370⟩,
  ⟨3469863,3756311⟩,
  ⟨3469798,3756252⟩,
  ⟨3469734,3756193⟩,
  ⟨3469670,3756134⟩,
  ⟨3469606,3756075⟩,
  ⟨3469542,3756016⟩,
  ⟨3469478,3755957⟩,
  ⟨3469414,3755899⟩,
  ⟨3469350,3755840⟩,
  ⟨3469286,3755781⟩,
  ⟨3469222,3755722⟩,
  ⟨3469157,3755663⟩,
  ⟨3469093,3755604⟩,
  ⟨3469029,3755545⟩,
  ⟨3468965,3755486⟩,
  ⟨3468901,3755428⟩
]

theorem screenA148300Block08480_08512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08480 screenA148300Boundary08512 screenA148300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8480 screenA148300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08512_08544 : List CellEndpoint := [
  ⟨3468837,3755369⟩,
  ⟨3468773,3755310⟩,
  ⟨3468709,3755251⟩,
  ⟨3468645,3755192⟩,
  ⟨3468581,3755133⟩,
  ⟨3468517,3755075⟩,
  ⟨3468453,3755016⟩,
  ⟨3468389,3754957⟩,
  ⟨3468325,3754898⟩,
  ⟨3468261,3754839⟩,
  ⟨3468197,3754781⟩,
  ⟨3468133,3754722⟩,
  ⟨3468069,3754663⟩,
  ⟨3468005,3754604⟩,
  ⟨3467941,3754545⟩,
  ⟨3467877,3754487⟩,
  ⟨3467813,3754428⟩,
  ⟨3467750,3754369⟩,
  ⟨3467686,3754310⟩,
  ⟨3467622,3754252⟩,
  ⟨3467558,3754193⟩,
  ⟨3467494,3754134⟩,
  ⟨3467430,3754076⟩,
  ⟨3467366,3754017⟩,
  ⟨3467302,3753958⟩,
  ⟨3467238,3753899⟩,
  ⟨3467174,3753841⟩,
  ⟨3467110,3753782⟩,
  ⟨3467047,3753723⟩,
  ⟨3466983,3753665⟩,
  ⟨3466919,3753606⟩,
  ⟨3466855,3753547⟩
]

theorem screenA148300Block08512_08544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08512 screenA148300Boundary08544 screenA148300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8512 screenA148300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08544_08576 : List CellEndpoint := [
  ⟨3466791,3753489⟩,
  ⟨3466727,3753430⟩,
  ⟨3466663,3753371⟩,
  ⟨3466600,3753313⟩,
  ⟨3466536,3753254⟩,
  ⟨3466472,3753196⟩,
  ⟨3466408,3753137⟩,
  ⟨3466344,3753078⟩,
  ⟨3466280,3753020⟩,
  ⟨3466217,3752961⟩,
  ⟨3466153,3752903⟩,
  ⟨3466089,3752844⟩,
  ⟨3466025,3752785⟩,
  ⟨3465962,3752727⟩,
  ⟨3465898,3752668⟩,
  ⟨3465834,3752610⟩,
  ⟨3465770,3752551⟩,
  ⟨3465707,3752493⟩,
  ⟨3465643,3752434⟩,
  ⟨3465579,3752375⟩,
  ⟨3465515,3752317⟩,
  ⟨3465452,3752258⟩,
  ⟨3465388,3752200⟩,
  ⟨3465324,3752141⟩,
  ⟨3465260,3752083⟩,
  ⟨3465197,3752024⟩,
  ⟨3465133,3751966⟩,
  ⟨3465069,3751907⟩,
  ⟨3465006,3751849⟩,
  ⟨3464942,3751790⟩,
  ⟨3464878,3751732⟩,
  ⟨3464815,3751674⟩
]

theorem screenA148300Block08544_08576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08544 screenA148300Boundary08576 screenA148300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8544 screenA148300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08576_08608 : List CellEndpoint := [
  ⟨3464751,3751615⟩,
  ⟨3464687,3751557⟩,
  ⟨3464624,3751498⟩,
  ⟨3464560,3751440⟩,
  ⟨3464496,3751381⟩,
  ⟨3464433,3751323⟩,
  ⟨3464369,3751264⟩,
  ⟨3464306,3751206⟩,
  ⟨3464242,3751148⟩,
  ⟨3464178,3751089⟩,
  ⟨3464115,3751031⟩,
  ⟨3464051,3750972⟩,
  ⟨3463988,3750914⟩,
  ⟨3463924,3750856⟩,
  ⟨3463860,3750797⟩,
  ⟨3463797,3750739⟩,
  ⟨3463733,3750680⟩,
  ⟨3463670,3750622⟩,
  ⟨3463606,3750564⟩,
  ⟨3463543,3750505⟩,
  ⟨3463479,3750447⟩,
  ⟨3463416,3750389⟩,
  ⟨3463352,3750330⟩,
  ⟨3463288,3750272⟩,
  ⟨3463225,3750214⟩,
  ⟨3463161,3750155⟩,
  ⟨3463098,3750097⟩,
  ⟨3463034,3750039⟩,
  ⟨3462971,3749981⟩,
  ⟨3462907,3749922⟩,
  ⟨3462844,3749864⟩,
  ⟨3462781,3749806⟩
]

theorem screenA148300Block08576_08608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08576 screenA148300Boundary08608 screenA148300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8576 screenA148300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08608_08640 : List CellEndpoint := [
  ⟨3462717,3749747⟩,
  ⟨3462654,3749689⟩,
  ⟨3462590,3749631⟩,
  ⟨3462527,3749573⟩,
  ⟨3462463,3749514⟩,
  ⟨3462400,3749456⟩,
  ⟨3462336,3749398⟩,
  ⟨3462273,3749340⟩,
  ⟨3462210,3749282⟩,
  ⟨3462146,3749223⟩,
  ⟨3462083,3749165⟩,
  ⟨3462019,3749107⟩,
  ⟨3461956,3749049⟩,
  ⟨3461893,3748991⟩,
  ⟨3461829,3748932⟩,
  ⟨3461766,3748874⟩,
  ⟨3461703,3748816⟩,
  ⟨3461639,3748758⟩,
  ⟨3461576,3748700⟩,
  ⟨3461513,3748641⟩,
  ⟨3461449,3748583⟩,
  ⟨3461386,3748525⟩,
  ⟨3461323,3748467⟩,
  ⟨3461259,3748409⟩,
  ⟨3461196,3748351⟩,
  ⟨3461133,3748293⟩,
  ⟨3461069,3748235⟩,
  ⟨3461006,3748176⟩,
  ⟨3460943,3748118⟩,
  ⟨3460879,3748060⟩,
  ⟨3460816,3748002⟩,
  ⟨3460753,3747944⟩
]

theorem screenA148300Block08608_08640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08608 screenA148300Boundary08640 screenA148300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8608 screenA148300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08640_08672 : List CellEndpoint := [
  ⟨3460689,3747886⟩,
  ⟨3460626,3747828⟩,
  ⟨3460563,3747770⟩,
  ⟨3460500,3747712⟩,
  ⟨3460436,3747654⟩,
  ⟨3460373,3747596⟩,
  ⟨3460310,3747538⟩,
  ⟨3460247,3747480⟩,
  ⟨3460183,3747422⟩,
  ⟨3460120,3747364⟩,
  ⟨3460057,3747306⟩,
  ⟨3459994,3747248⟩,
  ⟨3459931,3747190⟩,
  ⟨3459867,3747132⟩,
  ⟨3459804,3747074⟩,
  ⟨3459741,3747016⟩,
  ⟨3459678,3746958⟩,
  ⟨3459615,3746900⟩,
  ⟨3459551,3746842⟩,
  ⟨3459488,3746784⟩,
  ⟨3459425,3746726⟩,
  ⟨3459362,3746668⟩,
  ⟨3459299,3746610⟩,
  ⟨3459236,3746552⟩,
  ⟨3459172,3746494⟩,
  ⟨3459109,3746436⟩,
  ⟨3459046,3746378⟩,
  ⟨3458983,3746320⟩,
  ⟨3458920,3746262⟩,
  ⟨3458857,3746204⟩,
  ⟨3458794,3746146⟩,
  ⟨3458731,3746088⟩
]

theorem screenA148300Block08640_08672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08640 screenA148300Boundary08672 screenA148300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8640 screenA148300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08672_08704 : List CellEndpoint := [
  ⟨3458668,3746031⟩,
  ⟨3458604,3745973⟩,
  ⟨3458541,3745915⟩,
  ⟨3458478,3745857⟩,
  ⟨3458415,3745799⟩,
  ⟨3458352,3745741⟩,
  ⟨3458289,3745683⟩,
  ⟨3458226,3745626⟩,
  ⟨3458163,3745568⟩,
  ⟨3458100,3745510⟩,
  ⟨3458037,3745452⟩,
  ⟨3457974,3745394⟩,
  ⟨3457911,3745336⟩,
  ⟨3457848,3745279⟩,
  ⟨3457785,3745221⟩,
  ⟨3457722,3745163⟩,
  ⟨3457659,3745105⟩,
  ⟨3457596,3745047⟩,
  ⟨3457533,3744990⟩,
  ⟨3457470,3744932⟩,
  ⟨3457407,3744874⟩,
  ⟨3457344,3744816⟩,
  ⟨3457281,3744759⟩,
  ⟨3457218,3744701⟩,
  ⟨3457155,3744643⟩,
  ⟨3457092,3744585⟩,
  ⟨3457029,3744528⟩,
  ⟨3456966,3744470⟩,
  ⟨3456903,3744412⟩,
  ⟨3456841,3744354⟩,
  ⟨3456778,3744297⟩,
  ⟨3456715,3744239⟩
]

theorem screenA148300Block08672_08704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08672 screenA148300Boundary08704 screenA148300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8672 screenA148300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08192_08256 : List CellEndpoint := screenA148300Rows08192_08224++screenA148300Rows08224_08256
theorem screenA148300Block08192_08256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary08256 screenA148300Rows08192_08256 :=
  screenA148300Block08192_08224.append screenA148300Block08224_08256

def screenA148300Rows08256_08320 : List CellEndpoint := screenA148300Rows08256_08288++screenA148300Rows08288_08320
theorem screenA148300Block08256_08320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08256 screenA148300Boundary08320 screenA148300Rows08256_08320 :=
  screenA148300Block08256_08288.append screenA148300Block08288_08320

def screenA148300Rows08192_08320 : List CellEndpoint := screenA148300Rows08192_08256++screenA148300Rows08256_08320
theorem screenA148300Block08192_08320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary08320 screenA148300Rows08192_08320 :=
  screenA148300Block08192_08256.append screenA148300Block08256_08320

def screenA148300Rows08320_08384 : List CellEndpoint := screenA148300Rows08320_08352++screenA148300Rows08352_08384
theorem screenA148300Block08320_08384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08320 screenA148300Boundary08384 screenA148300Rows08320_08384 :=
  screenA148300Block08320_08352.append screenA148300Block08352_08384

def screenA148300Rows08384_08448 : List CellEndpoint := screenA148300Rows08384_08416++screenA148300Rows08416_08448
theorem screenA148300Block08384_08448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08384 screenA148300Boundary08448 screenA148300Rows08384_08448 :=
  screenA148300Block08384_08416.append screenA148300Block08416_08448

def screenA148300Rows08320_08448 : List CellEndpoint := screenA148300Rows08320_08384++screenA148300Rows08384_08448
theorem screenA148300Block08320_08448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08320 screenA148300Boundary08448 screenA148300Rows08320_08448 :=
  screenA148300Block08320_08384.append screenA148300Block08384_08448

def screenA148300Rows08192_08448 : List CellEndpoint := screenA148300Rows08192_08320++screenA148300Rows08320_08448
theorem screenA148300Block08192_08448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary08448 screenA148300Rows08192_08448 :=
  screenA148300Block08192_08320.append screenA148300Block08320_08448

def screenA148300Rows08448_08512 : List CellEndpoint := screenA148300Rows08448_08480++screenA148300Rows08480_08512
theorem screenA148300Block08448_08512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08448 screenA148300Boundary08512 screenA148300Rows08448_08512 :=
  screenA148300Block08448_08480.append screenA148300Block08480_08512

def screenA148300Rows08512_08576 : List CellEndpoint := screenA148300Rows08512_08544++screenA148300Rows08544_08576
theorem screenA148300Block08512_08576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08512 screenA148300Boundary08576 screenA148300Rows08512_08576 :=
  screenA148300Block08512_08544.append screenA148300Block08544_08576

def screenA148300Rows08448_08576 : List CellEndpoint := screenA148300Rows08448_08512++screenA148300Rows08512_08576
theorem screenA148300Block08448_08576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08448 screenA148300Boundary08576 screenA148300Rows08448_08576 :=
  screenA148300Block08448_08512.append screenA148300Block08512_08576

def screenA148300Rows08576_08640 : List CellEndpoint := screenA148300Rows08576_08608++screenA148300Rows08608_08640
theorem screenA148300Block08576_08640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08576 screenA148300Boundary08640 screenA148300Rows08576_08640 :=
  screenA148300Block08576_08608.append screenA148300Block08608_08640

def screenA148300Rows08640_08704 : List CellEndpoint := screenA148300Rows08640_08672++screenA148300Rows08672_08704
theorem screenA148300Block08640_08704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08640 screenA148300Boundary08704 screenA148300Rows08640_08704 :=
  screenA148300Block08640_08672.append screenA148300Block08672_08704

def screenA148300Rows08576_08704 : List CellEndpoint := screenA148300Rows08576_08640++screenA148300Rows08640_08704
theorem screenA148300Block08576_08704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08576 screenA148300Boundary08704 screenA148300Rows08576_08704 :=
  screenA148300Block08576_08640.append screenA148300Block08640_08704

def screenA148300Rows08448_08704 : List CellEndpoint := screenA148300Rows08448_08576++screenA148300Rows08576_08704
theorem screenA148300Block08448_08704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08448 screenA148300Boundary08704 screenA148300Rows08448_08704 :=
  screenA148300Block08448_08576.append screenA148300Block08576_08704

def screenA148300Rows08192_08704 : List CellEndpoint := screenA148300Rows08192_08448++screenA148300Rows08448_08704
theorem screenA148300Block08192_08704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary08704 screenA148300Rows08192_08704 :=
  screenA148300Block08192_08448.append screenA148300Block08448_08704

end V8.RealModel.ScreenGrid
