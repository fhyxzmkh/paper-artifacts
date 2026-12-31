import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows07680_07712 : List CellEndpoint := [
  ⟨3486584,3771190⟩,
  ⟨3486513,3771125⟩,
  ⟨3486443,3771061⟩,
  ⟨3486373,3770996⟩,
  ⟨3486302,3770931⟩,
  ⟨3486232,3770866⟩,
  ⟨3486162,3770801⟩,
  ⟨3486092,3770736⟩,
  ⟨3486022,3770671⟩,
  ⟨3485951,3770606⟩,
  ⟨3485881,3770541⟩,
  ⟨3485811,3770476⟩,
  ⟨3485741,3770411⟩,
  ⟨3485671,3770346⟩,
  ⟨3485601,3770282⟩,
  ⟨3485530,3770217⟩,
  ⟨3485460,3770152⟩,
  ⟨3485390,3770087⟩,
  ⟨3485320,3770022⟩,
  ⟨3485250,3769957⟩,
  ⟨3485180,3769892⟩,
  ⟨3485110,3769828⟩,
  ⟨3485039,3769763⟩,
  ⟨3484969,3769698⟩,
  ⟨3484899,3769633⟩,
  ⟨3484829,3769568⟩,
  ⟨3484759,3769504⟩,
  ⟨3484689,3769439⟩,
  ⟨3484619,3769374⟩,
  ⟨3484549,3769309⟩,
  ⟨3484479,3769245⟩,
  ⟨3484409,3769180⟩
]

theorem screenA130300Block07680_07712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07680 screenA130300Boundary07712 screenA130300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7680 screenA130300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07712_07744 : List CellEndpoint := [
  ⟨3484339,3769115⟩,
  ⟨3484269,3769050⟩,
  ⟨3484199,3768986⟩,
  ⟨3484129,3768921⟩,
  ⟨3484059,3768856⟩,
  ⟨3483989,3768791⟩,
  ⟨3483919,3768727⟩,
  ⟨3483849,3768662⟩,
  ⟨3483779,3768597⟩,
  ⟨3483709,3768533⟩,
  ⟨3483639,3768468⟩,
  ⟨3483569,3768403⟩,
  ⟨3483499,3768339⟩,
  ⟨3483429,3768274⟩,
  ⟨3483359,3768209⟩,
  ⟨3483289,3768145⟩,
  ⟨3483220,3768080⟩,
  ⟨3483150,3768016⟩,
  ⟨3483080,3767951⟩,
  ⟨3483010,3767886⟩,
  ⟨3482940,3767822⟩,
  ⟨3482870,3767757⟩,
  ⟨3482800,3767693⟩,
  ⟨3482730,3767628⟩,
  ⟨3482661,3767564⟩,
  ⟨3482591,3767499⟩,
  ⟨3482521,3767434⟩,
  ⟨3482451,3767370⟩,
  ⟨3482381,3767305⟩,
  ⟨3482312,3767241⟩,
  ⟨3482242,3767176⟩,
  ⟨3482172,3767112⟩
]

theorem screenA130300Block07712_07744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07712 screenA130300Boundary07744 screenA130300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7712 screenA130300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07744_07776 : List CellEndpoint := [
  ⟨3482102,3767047⟩,
  ⟨3482032,3766983⟩,
  ⟨3481963,3766918⟩,
  ⟨3481893,3766854⟩,
  ⟨3481823,3766789⟩,
  ⟨3481753,3766725⟩,
  ⟨3481684,3766660⟩,
  ⟨3481614,3766596⟩,
  ⟨3481544,3766532⟩,
  ⟨3481475,3766467⟩,
  ⟨3481405,3766403⟩,
  ⟨3481335,3766338⟩,
  ⟨3481265,3766274⟩,
  ⟨3481196,3766209⟩,
  ⟨3481126,3766145⟩,
  ⟨3481056,3766081⟩,
  ⟨3480987,3766016⟩,
  ⟨3480917,3765952⟩,
  ⟨3480847,3765887⟩,
  ⟨3480778,3765823⟩,
  ⟨3480708,3765759⟩,
  ⟨3480638,3765694⟩,
  ⟨3480569,3765630⟩,
  ⟨3480499,3765566⟩,
  ⟨3480430,3765501⟩,
  ⟨3480360,3765437⟩,
  ⟨3480290,3765373⟩,
  ⟨3480221,3765308⟩,
  ⟨3480151,3765244⟩,
  ⟨3480082,3765180⟩,
  ⟨3480012,3765116⟩,
  ⟨3479942,3765051⟩
]

theorem screenA130300Block07744_07776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07744 screenA130300Boundary07776 screenA130300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7744 screenA130300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07776_07808 : List CellEndpoint := [
  ⟨3479873,3764987⟩,
  ⟨3479803,3764923⟩,
  ⟨3479734,3764858⟩,
  ⟨3479664,3764794⟩,
  ⟨3479595,3764730⟩,
  ⟨3479525,3764666⟩,
  ⟨3479456,3764602⟩,
  ⟨3479386,3764537⟩,
  ⟨3479317,3764473⟩,
  ⟨3479247,3764409⟩,
  ⟨3479178,3764345⟩,
  ⟨3479108,3764280⟩,
  ⟨3479039,3764216⟩,
  ⟨3478969,3764152⟩,
  ⟨3478900,3764088⟩,
  ⟨3478830,3764024⟩,
  ⟨3478761,3763960⟩,
  ⟨3478692,3763896⟩,
  ⟨3478622,3763831⟩,
  ⟨3478553,3763767⟩,
  ⟨3478483,3763703⟩,
  ⟨3478414,3763639⟩,
  ⟨3478345,3763575⟩,
  ⟨3478275,3763511⟩,
  ⟨3478206,3763447⟩,
  ⟨3478136,3763383⟩,
  ⟨3478067,3763319⟩,
  ⟨3477998,3763254⟩,
  ⟨3477928,3763190⟩,
  ⟨3477859,3763126⟩,
  ⟨3477790,3763062⟩,
  ⟨3477720,3762998⟩
]

theorem screenA130300Block07776_07808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07776 screenA130300Boundary07808 screenA130300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7776 screenA130300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07808_07840 : List CellEndpoint := [
  ⟨3477651,3762934⟩,
  ⟨3477582,3762870⟩,
  ⟨3477512,3762806⟩,
  ⟨3477443,3762742⟩,
  ⟨3477374,3762678⟩,
  ⟨3477305,3762614⟩,
  ⟨3477235,3762550⟩,
  ⟨3477166,3762486⟩,
  ⟨3477097,3762422⟩,
  ⟨3477028,3762358⟩,
  ⟨3476958,3762294⟩,
  ⟨3476889,3762230⟩,
  ⟨3476820,3762166⟩,
  ⟨3476751,3762102⟩,
  ⟨3476681,3762038⟩,
  ⟨3476612,3761974⟩,
  ⟨3476543,3761911⟩,
  ⟨3476474,3761847⟩,
  ⟨3476405,3761783⟩,
  ⟨3476335,3761719⟩,
  ⟨3476266,3761655⟩,
  ⟨3476197,3761591⟩,
  ⟨3476128,3761527⟩,
  ⟨3476059,3761463⟩,
  ⟨3475990,3761399⟩,
  ⟨3475921,3761336⟩,
  ⟨3475851,3761272⟩,
  ⟨3475782,3761208⟩,
  ⟨3475713,3761144⟩,
  ⟨3475644,3761080⟩,
  ⟨3475575,3761016⟩,
  ⟨3475506,3760953⟩
]

theorem screenA130300Block07808_07840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07808 screenA130300Boundary07840 screenA130300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7808 screenA130300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07840_07872 : List CellEndpoint := [
  ⟨3475437,3760889⟩,
  ⟨3475368,3760825⟩,
  ⟨3475299,3760761⟩,
  ⟨3475230,3760697⟩,
  ⟨3475161,3760634⟩,
  ⟨3475092,3760570⟩,
  ⟨3475023,3760506⟩,
  ⟨3474953,3760442⟩,
  ⟨3474884,3760379⟩,
  ⟨3474815,3760315⟩,
  ⟨3474746,3760251⟩,
  ⟨3474677,3760187⟩,
  ⟨3474608,3760124⟩,
  ⟨3474539,3760060⟩,
  ⟨3474470,3759996⟩,
  ⟨3474402,3759932⟩,
  ⟨3474333,3759869⟩,
  ⟨3474264,3759805⟩,
  ⟨3474195,3759741⟩,
  ⟨3474126,3759678⟩,
  ⟨3474057,3759614⟩,
  ⟨3473988,3759550⟩,
  ⟨3473919,3759487⟩,
  ⟨3473850,3759423⟩,
  ⟨3473781,3759359⟩,
  ⟨3473712,3759296⟩,
  ⟨3473643,3759232⟩,
  ⟨3473574,3759169⟩,
  ⟨3473506,3759105⟩,
  ⟨3473437,3759041⟩,
  ⟨3473368,3758978⟩,
  ⟨3473299,3758914⟩
]

theorem screenA130300Block07840_07872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07840 screenA130300Boundary07872 screenA130300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7840 screenA130300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07872_07904 : List CellEndpoint := [
  ⟨3473230,3758851⟩,
  ⟨3473161,3758787⟩,
  ⟨3473092,3758724⟩,
  ⟨3473024,3758660⟩,
  ⟨3472955,3758596⟩,
  ⟨3472886,3758533⟩,
  ⟨3472817,3758469⟩,
  ⟨3472748,3758406⟩,
  ⟨3472680,3758342⟩,
  ⟨3472611,3758279⟩,
  ⟨3472542,3758215⟩,
  ⟨3472473,3758152⟩,
  ⟨3472404,3758088⟩,
  ⟨3472336,3758025⟩,
  ⟨3472267,3757961⟩,
  ⟨3472198,3757898⟩,
  ⟨3472129,3757834⟩,
  ⟨3472061,3757771⟩,
  ⟨3471992,3757707⟩,
  ⟨3471923,3757644⟩,
  ⟨3471854,3757581⟩,
  ⟨3471786,3757517⟩,
  ⟨3471717,3757454⟩,
  ⟨3471648,3757390⟩,
  ⟨3471580,3757327⟩,
  ⟨3471511,3757263⟩,
  ⟨3471442,3757200⟩,
  ⟨3471374,3757137⟩,
  ⟨3471305,3757073⟩,
  ⟨3471236,3757010⟩,
  ⟨3471168,3756947⟩,
  ⟨3471099,3756883⟩
]

theorem screenA130300Block07872_07904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07872 screenA130300Boundary07904 screenA130300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7872 screenA130300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07904_07936 : List CellEndpoint := [
  ⟨3471031,3756820⟩,
  ⟨3470962,3756757⟩,
  ⟨3470893,3756693⟩,
  ⟨3470825,3756630⟩,
  ⟨3470756,3756567⟩,
  ⟨3470688,3756503⟩,
  ⟨3470619,3756440⟩,
  ⟨3470550,3756377⟩,
  ⟨3470482,3756313⟩,
  ⟨3470413,3756250⟩,
  ⟨3470345,3756187⟩,
  ⟨3470276,3756123⟩,
  ⟨3470208,3756060⟩,
  ⟨3470139,3755997⟩,
  ⟨3470071,3755934⟩,
  ⟨3470002,3755870⟩,
  ⟨3469934,3755807⟩,
  ⟨3469865,3755744⟩,
  ⟨3469797,3755681⟩,
  ⟨3469728,3755618⟩,
  ⟨3469660,3755554⟩,
  ⟨3469591,3755491⟩,
  ⟨3469523,3755428⟩,
  ⟨3469454,3755365⟩,
  ⟨3469386,3755302⟩,
  ⟨3469317,3755238⟩,
  ⟨3469249,3755175⟩,
  ⟨3469180,3755112⟩,
  ⟨3469112,3755049⟩,
  ⟨3469044,3754986⟩,
  ⟨3468975,3754923⟩,
  ⟨3468907,3754859⟩
]

theorem screenA130300Block07904_07936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07904 screenA130300Boundary07936 screenA130300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7904 screenA130300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07936_07968 : List CellEndpoint := [
  ⟨3468838,3754796⟩,
  ⟨3468770,3754733⟩,
  ⟨3468702,3754670⟩,
  ⟨3468633,3754607⟩,
  ⟨3468565,3754544⟩,
  ⟨3468496,3754481⟩,
  ⟨3468428,3754418⟩,
  ⟨3468360,3754355⟩,
  ⟨3468291,3754292⟩,
  ⟨3468223,3754228⟩,
  ⟨3468155,3754165⟩,
  ⟨3468086,3754102⟩,
  ⟨3468018,3754039⟩,
  ⟨3467950,3753976⟩,
  ⟨3467882,3753913⟩,
  ⟨3467813,3753850⟩,
  ⟨3467745,3753787⟩,
  ⟨3467677,3753724⟩,
  ⟨3467608,3753661⟩,
  ⟨3467540,3753598⟩,
  ⟨3467472,3753535⟩,
  ⟨3467404,3753472⟩,
  ⟨3467335,3753409⟩,
  ⟨3467267,3753346⟩,
  ⟨3467199,3753283⟩,
  ⟨3467131,3753220⟩,
  ⟨3467063,3753157⟩,
  ⟨3466994,3753095⟩,
  ⟨3466926,3753032⟩,
  ⟨3466858,3752969⟩,
  ⟨3466790,3752906⟩,
  ⟨3466722,3752843⟩
]

theorem screenA130300Block07936_07968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07936 screenA130300Boundary07968 screenA130300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7936 screenA130300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07968_08000 : List CellEndpoint := [
  ⟨3466653,3752780⟩,
  ⟨3466585,3752717⟩,
  ⟨3466517,3752654⟩,
  ⟨3466449,3752591⟩,
  ⟨3466381,3752528⟩,
  ⟨3466313,3752466⟩,
  ⟨3466245,3752403⟩,
  ⟨3466176,3752340⟩,
  ⟨3466108,3752277⟩,
  ⟨3466040,3752214⟩,
  ⟨3465972,3752151⟩,
  ⟨3465904,3752088⟩,
  ⟨3465836,3752026⟩,
  ⟨3465768,3751963⟩,
  ⟨3465700,3751900⟩,
  ⟨3465632,3751837⟩,
  ⟨3465564,3751774⟩,
  ⟨3465496,3751712⟩,
  ⟨3465428,3751649⟩,
  ⟨3465360,3751586⟩,
  ⟨3465291,3751523⟩,
  ⟨3465223,3751461⟩,
  ⟨3465155,3751398⟩,
  ⟨3465087,3751335⟩,
  ⟨3465019,3751272⟩,
  ⟨3464951,3751210⟩,
  ⟨3464883,3751147⟩,
  ⟨3464815,3751084⟩,
  ⟨3464748,3751021⟩,
  ⟨3464680,3750959⟩,
  ⟨3464612,3750896⟩,
  ⟨3464544,3750833⟩
]

theorem screenA130300Block07968_08000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07968 screenA130300Boundary08000 screenA130300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7968 screenA130300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08000_08032 : List CellEndpoint := [
  ⟨3464476,3750771⟩,
  ⟨3464408,3750708⟩,
  ⟨3464340,3750645⟩,
  ⟨3464272,3750583⟩,
  ⟨3464204,3750520⟩,
  ⟨3464136,3750457⟩,
  ⟨3464068,3750395⟩,
  ⟨3464000,3750332⟩,
  ⟨3463932,3750269⟩,
  ⟨3463864,3750207⟩,
  ⟨3463797,3750144⟩,
  ⟨3463729,3750082⟩,
  ⟨3463661,3750019⟩,
  ⟨3463593,3749956⟩,
  ⟨3463525,3749894⟩,
  ⟨3463457,3749831⟩,
  ⟨3463390,3749769⟩,
  ⟨3463322,3749706⟩,
  ⟨3463254,3749644⟩,
  ⟨3463186,3749581⟩,
  ⟨3463118,3749518⟩,
  ⟨3463050,3749456⟩,
  ⟨3462983,3749393⟩,
  ⟨3462915,3749331⟩,
  ⟨3462847,3749268⟩,
  ⟨3462779,3749206⟩,
  ⟨3462711,3749143⟩,
  ⟨3462644,3749081⟩,
  ⟨3462576,3749018⟩,
  ⟨3462508,3748956⟩,
  ⟨3462440,3748893⟩,
  ⟨3462373,3748831⟩
]

theorem screenA130300Block08000_08032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08000 screenA130300Boundary08032 screenA130300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8000 screenA130300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08032_08064 : List CellEndpoint := [
  ⟨3462305,3748768⟩,
  ⟨3462237,3748706⟩,
  ⟨3462170,3748644⟩,
  ⟨3462102,3748581⟩,
  ⟨3462034,3748519⟩,
  ⟨3461967,3748456⟩,
  ⟨3461899,3748394⟩,
  ⟨3461831,3748331⟩,
  ⟨3461763,3748269⟩,
  ⟨3461696,3748207⟩,
  ⟨3461628,3748144⟩,
  ⟨3461561,3748082⟩,
  ⟨3461493,3748019⟩,
  ⟨3461425,3747957⟩,
  ⟨3461358,3747895⟩,
  ⟨3461290,3747832⟩,
  ⟨3461222,3747770⟩,
  ⟨3461155,3747708⟩,
  ⟨3461087,3747645⟩,
  ⟨3461020,3747583⟩,
  ⟨3460952,3747521⟩,
  ⟨3460884,3747458⟩,
  ⟨3460817,3747396⟩,
  ⟨3460749,3747334⟩,
  ⟨3460682,3747271⟩,
  ⟨3460614,3747209⟩,
  ⟨3460547,3747147⟩,
  ⟨3460479,3747085⟩,
  ⟨3460412,3747022⟩,
  ⟨3460344,3746960⟩,
  ⟨3460276,3746898⟩,
  ⟨3460209,3746836⟩
]

theorem screenA130300Block08032_08064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08032 screenA130300Boundary08064 screenA130300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8032 screenA130300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08064_08096 : List CellEndpoint := [
  ⟨3460141,3746773⟩,
  ⟨3460074,3746711⟩,
  ⟨3460006,3746649⟩,
  ⟨3459939,3746587⟩,
  ⟨3459871,3746524⟩,
  ⟨3459804,3746462⟩,
  ⟨3459737,3746400⟩,
  ⟨3459669,3746338⟩,
  ⟨3459602,3746276⟩,
  ⟨3459534,3746213⟩,
  ⟨3459467,3746151⟩,
  ⟨3459399,3746089⟩,
  ⟨3459332,3746027⟩,
  ⟨3459265,3745965⟩,
  ⟨3459197,3745903⟩,
  ⟨3459130,3745840⟩,
  ⟨3459062,3745778⟩,
  ⟨3458995,3745716⟩,
  ⟨3458928,3745654⟩,
  ⟨3458860,3745592⟩,
  ⟨3458793,3745530⟩,
  ⟨3458725,3745468⟩,
  ⟨3458658,3745406⟩,
  ⟨3458591,3745344⟩,
  ⟨3458523,3745281⟩,
  ⟨3458456,3745219⟩,
  ⟨3458389,3745157⟩,
  ⟨3458321,3745095⟩,
  ⟨3458254,3745033⟩,
  ⟨3458187,3744971⟩,
  ⟨3458119,3744909⟩,
  ⟨3458052,3744847⟩
]

theorem screenA130300Block08064_08096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08064 screenA130300Boundary08096 screenA130300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8064 screenA130300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08096_08128 : List CellEndpoint := [
  ⟨3457985,3744785⟩,
  ⟨3457918,3744723⟩,
  ⟨3457850,3744661⟩,
  ⟨3457783,3744599⟩,
  ⟨3457716,3744537⟩,
  ⟨3457649,3744475⟩,
  ⟨3457581,3744413⟩,
  ⟨3457514,3744351⟩,
  ⟨3457447,3744289⟩,
  ⟨3457380,3744227⟩,
  ⟨3457312,3744165⟩,
  ⟨3457245,3744103⟩,
  ⟨3457178,3744041⟩,
  ⟨3457111,3743979⟩,
  ⟨3457044,3743917⟩,
  ⟨3456976,3743855⟩,
  ⟨3456909,3743794⟩,
  ⟨3456842,3743732⟩,
  ⟨3456775,3743670⟩,
  ⟨3456708,3743608⟩,
  ⟨3456641,3743546⟩,
  ⟨3456573,3743484⟩,
  ⟨3456506,3743422⟩,
  ⟨3456439,3743360⟩,
  ⟨3456372,3743298⟩,
  ⟨3456305,3743237⟩,
  ⟨3456238,3743175⟩,
  ⟨3456171,3743113⟩,
  ⟨3456104,3743051⟩,
  ⟨3456037,3742989⟩,
  ⟨3455969,3742927⟩,
  ⟨3455902,3742866⟩
]

theorem screenA130300Block08096_08128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08096 screenA130300Boundary08128 screenA130300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8096 screenA130300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08128_08160 : List CellEndpoint := [
  ⟨3455835,3742804⟩,
  ⟨3455768,3742742⟩,
  ⟨3455701,3742680⟩,
  ⟨3455634,3742618⟩,
  ⟨3455567,3742557⟩,
  ⟨3455500,3742495⟩,
  ⟨3455433,3742433⟩,
  ⟨3455366,3742371⟩,
  ⟨3455299,3742309⟩,
  ⟨3455232,3742248⟩,
  ⟨3455165,3742186⟩,
  ⟨3455098,3742124⟩,
  ⟨3455031,3742063⟩,
  ⟨3454964,3742001⟩,
  ⟨3454897,3741939⟩,
  ⟨3454830,3741877⟩,
  ⟨3454763,3741816⟩,
  ⟨3454696,3741754⟩,
  ⟨3454629,3741692⟩,
  ⟨3454562,3741631⟩,
  ⟨3454495,3741569⟩,
  ⟨3454428,3741507⟩,
  ⟨3454361,3741446⟩,
  ⟨3454294,3741384⟩,
  ⟨3454228,3741322⟩,
  ⟨3454161,3741261⟩,
  ⟨3454094,3741199⟩,
  ⟨3454027,3741137⟩,
  ⟨3453960,3741076⟩,
  ⟨3453893,3741014⟩,
  ⟨3453826,3740952⟩,
  ⟨3453759,3740891⟩
]

theorem screenA130300Block08128_08160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08128 screenA130300Boundary08160 screenA130300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8128 screenA130300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows08160_08192 : List CellEndpoint := [
  ⟨3453693,3740829⟩,
  ⟨3453626,3740768⟩,
  ⟨3453559,3740706⟩,
  ⟨3453492,3740645⟩,
  ⟨3453425,3740583⟩,
  ⟨3453358,3740521⟩,
  ⟨3453292,3740460⟩,
  ⟨3453225,3740398⟩,
  ⟨3453158,3740337⟩,
  ⟨3453091,3740275⟩,
  ⟨3453024,3740214⟩,
  ⟨3452958,3740152⟩,
  ⟨3452891,3740091⟩,
  ⟨3452824,3740029⟩,
  ⟨3452757,3739968⟩,
  ⟨3452691,3739906⟩,
  ⟨3452624,3739845⟩,
  ⟨3452557,3739783⟩,
  ⟨3452490,3739722⟩,
  ⟨3452424,3739660⟩,
  ⟨3452357,3739599⟩,
  ⟨3452290,3739537⟩,
  ⟨3452223,3739476⟩,
  ⟨3452157,3739414⟩,
  ⟨3452090,3739353⟩,
  ⟨3452023,3739291⟩,
  ⟨3451957,3739230⟩,
  ⟨3451890,3739169⟩,
  ⟨3451823,3739107⟩,
  ⟨3451757,3739046⟩,
  ⟨3451690,3738984⟩,
  ⟨3451623,3738923⟩
]

theorem screenA130300Block08160_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08160 screenA130300Boundary08192 screenA130300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 8160 screenA130300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07680_07744 : List CellEndpoint := screenA130300Rows07680_07712++screenA130300Rows07712_07744
theorem screenA130300Block07680_07744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07680 screenA130300Boundary07744 screenA130300Rows07680_07744 :=
  screenA130300Block07680_07712.append screenA130300Block07712_07744

def screenA130300Rows07744_07808 : List CellEndpoint := screenA130300Rows07744_07776++screenA130300Rows07776_07808
theorem screenA130300Block07744_07808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07744 screenA130300Boundary07808 screenA130300Rows07744_07808 :=
  screenA130300Block07744_07776.append screenA130300Block07776_07808

def screenA130300Rows07680_07808 : List CellEndpoint := screenA130300Rows07680_07744++screenA130300Rows07744_07808
theorem screenA130300Block07680_07808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07680 screenA130300Boundary07808 screenA130300Rows07680_07808 :=
  screenA130300Block07680_07744.append screenA130300Block07744_07808

def screenA130300Rows07808_07872 : List CellEndpoint := screenA130300Rows07808_07840++screenA130300Rows07840_07872
theorem screenA130300Block07808_07872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07808 screenA130300Boundary07872 screenA130300Rows07808_07872 :=
  screenA130300Block07808_07840.append screenA130300Block07840_07872

def screenA130300Rows07872_07936 : List CellEndpoint := screenA130300Rows07872_07904++screenA130300Rows07904_07936
theorem screenA130300Block07872_07936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07872 screenA130300Boundary07936 screenA130300Rows07872_07936 :=
  screenA130300Block07872_07904.append screenA130300Block07904_07936

def screenA130300Rows07808_07936 : List CellEndpoint := screenA130300Rows07808_07872++screenA130300Rows07872_07936
theorem screenA130300Block07808_07936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07808 screenA130300Boundary07936 screenA130300Rows07808_07936 :=
  screenA130300Block07808_07872.append screenA130300Block07872_07936

def screenA130300Rows07680_07936 : List CellEndpoint := screenA130300Rows07680_07808++screenA130300Rows07808_07936
theorem screenA130300Block07680_07936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07680 screenA130300Boundary07936 screenA130300Rows07680_07936 :=
  screenA130300Block07680_07808.append screenA130300Block07808_07936

def screenA130300Rows07936_08000 : List CellEndpoint := screenA130300Rows07936_07968++screenA130300Rows07968_08000
theorem screenA130300Block07936_08000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07936 screenA130300Boundary08000 screenA130300Rows07936_08000 :=
  screenA130300Block07936_07968.append screenA130300Block07968_08000

def screenA130300Rows08000_08064 : List CellEndpoint := screenA130300Rows08000_08032++screenA130300Rows08032_08064
theorem screenA130300Block08000_08064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08000 screenA130300Boundary08064 screenA130300Rows08000_08064 :=
  screenA130300Block08000_08032.append screenA130300Block08032_08064

def screenA130300Rows07936_08064 : List CellEndpoint := screenA130300Rows07936_08000++screenA130300Rows08000_08064
theorem screenA130300Block07936_08064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07936 screenA130300Boundary08064 screenA130300Rows07936_08064 :=
  screenA130300Block07936_08000.append screenA130300Block08000_08064

def screenA130300Rows08064_08128 : List CellEndpoint := screenA130300Rows08064_08096++screenA130300Rows08096_08128
theorem screenA130300Block08064_08128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08064 screenA130300Boundary08128 screenA130300Rows08064_08128 :=
  screenA130300Block08064_08096.append screenA130300Block08096_08128

def screenA130300Rows08128_08192 : List CellEndpoint := screenA130300Rows08128_08160++screenA130300Rows08160_08192
theorem screenA130300Block08128_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08128 screenA130300Boundary08192 screenA130300Rows08128_08192 :=
  screenA130300Block08128_08160.append screenA130300Block08160_08192

def screenA130300Rows08064_08192 : List CellEndpoint := screenA130300Rows08064_08128++screenA130300Rows08128_08192
theorem screenA130300Block08064_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08064 screenA130300Boundary08192 screenA130300Rows08064_08192 :=
  screenA130300Block08064_08128.append screenA130300Block08128_08192

def screenA130300Rows07936_08192 : List CellEndpoint := screenA130300Rows07936_08064++screenA130300Rows08064_08192
theorem screenA130300Block07936_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07936 screenA130300Boundary08192 screenA130300Rows07936_08192 :=
  screenA130300Block07936_08064.append screenA130300Block08064_08192

def screenA130300Rows07680_08192 : List CellEndpoint := screenA130300Rows07680_07936++screenA130300Rows07936_08192
theorem screenA130300Block07680_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07680 screenA130300Boundary08192 screenA130300Rows07680_08192 :=
  screenA130300Block07680_07936.append screenA130300Block07936_08192

end V8.RealModel.ScreenGrid
