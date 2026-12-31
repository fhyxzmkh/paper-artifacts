import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows07680_07712 : List CellEndpoint := [
  ⟨3421412,3710585⟩,
  ⟨3421341,3710519⟩,
  ⟨3421269,3710453⟩,
  ⟨3421198,3710387⟩,
  ⟨3421126,3710321⟩,
  ⟨3421055,3710256⟩,
  ⟨3420983,3710190⟩,
  ⟨3420912,3710124⟩,
  ⟨3420841,3710058⟩,
  ⟨3420769,3709992⟩,
  ⟨3420698,3709926⟩,
  ⟨3420626,3709860⟩,
  ⟨3420555,3709795⟩,
  ⟨3420483,3709729⟩,
  ⟨3420412,3709663⟩,
  ⟨3420340,3709597⟩,
  ⟨3420269,3709531⟩,
  ⟨3420198,3709466⟩,
  ⟨3420126,3709400⟩,
  ⟨3420055,3709334⟩,
  ⟨3419984,3709268⟩,
  ⟨3419912,3709202⟩,
  ⟨3419841,3709137⟩,
  ⟨3419769,3709071⟩,
  ⟨3419698,3709005⟩,
  ⟨3419627,3708939⟩,
  ⟨3419556,3708874⟩,
  ⟨3419484,3708808⟩,
  ⟨3419413,3708742⟩,
  ⟨3419342,3708677⟩,
  ⟨3419270,3708611⟩,
  ⟨3419199,3708545⟩
]

theorem screenA104000Block07680_07712 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07680 screenA104000Boundary07712 screenA104000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7680 screenA104000Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07712_07744 : List CellEndpoint := [
  ⟨3419128,3708479⟩,
  ⟨3419056,3708414⟩,
  ⟨3418985,3708348⟩,
  ⟨3418914,3708282⟩,
  ⟨3418843,3708217⟩,
  ⟨3418771,3708151⟩,
  ⟨3418700,3708086⟩,
  ⟨3418629,3708020⟩,
  ⟨3418558,3707954⟩,
  ⟨3418487,3707889⟩,
  ⟨3418415,3707823⟩,
  ⟨3418344,3707757⟩,
  ⟨3418273,3707692⟩,
  ⟨3418202,3707626⟩,
  ⟨3418131,3707561⟩,
  ⟨3418059,3707495⟩,
  ⟨3417988,3707430⟩,
  ⟨3417917,3707364⟩,
  ⟨3417846,3707298⟩,
  ⟨3417775,3707233⟩,
  ⟨3417704,3707167⟩,
  ⟨3417633,3707102⟩,
  ⟨3417561,3707036⟩,
  ⟨3417490,3706971⟩,
  ⟨3417419,3706905⟩,
  ⟨3417348,3706840⟩,
  ⟨3417277,3706774⟩,
  ⟨3417206,3706709⟩,
  ⟨3417135,3706643⟩,
  ⟨3417064,3706578⟩,
  ⟨3416993,3706512⟩,
  ⟨3416922,3706447⟩
]

theorem screenA104000Block07712_07744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07712 screenA104000Boundary07744 screenA104000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7712 screenA104000Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07744_07776 : List CellEndpoint := [
  ⟨3416851,3706382⟩,
  ⟨3416780,3706316⟩,
  ⟨3416709,3706251⟩,
  ⟨3416638,3706185⟩,
  ⟨3416567,3706120⟩,
  ⟨3416496,3706054⟩,
  ⟨3416425,3705989⟩,
  ⟨3416354,3705924⟩,
  ⟨3416283,3705858⟩,
  ⟨3416212,3705793⟩,
  ⟨3416141,3705728⟩,
  ⟨3416070,3705662⟩,
  ⟨3415999,3705597⟩,
  ⟨3415928,3705531⟩,
  ⟨3415857,3705466⟩,
  ⟨3415786,3705401⟩,
  ⟨3415715,3705335⟩,
  ⟨3415644,3705270⟩,
  ⟨3415573,3705205⟩,
  ⟨3415502,3705140⟩,
  ⟨3415431,3705074⟩,
  ⟨3415361,3705009⟩,
  ⟨3415290,3704944⟩,
  ⟨3415219,3704878⟩,
  ⟨3415148,3704813⟩,
  ⟨3415077,3704748⟩,
  ⟨3415006,3704683⟩,
  ⟨3414935,3704617⟩,
  ⟨3414865,3704552⟩,
  ⟨3414794,3704487⟩,
  ⟨3414723,3704422⟩,
  ⟨3414652,3704356⟩
]

theorem screenA104000Block07744_07776 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07744 screenA104000Boundary07776 screenA104000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7744 screenA104000Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07776_07808 : List CellEndpoint := [
  ⟨3414581,3704291⟩,
  ⟨3414511,3704226⟩,
  ⟨3414440,3704161⟩,
  ⟨3414369,3704096⟩,
  ⟨3414298,3704030⟩,
  ⟨3414228,3703965⟩,
  ⟨3414157,3703900⟩,
  ⟨3414086,3703835⟩,
  ⟨3414015,3703770⟩,
  ⟨3413945,3703705⟩,
  ⟨3413874,3703640⟩,
  ⟨3413803,3703574⟩,
  ⟨3413732,3703509⟩,
  ⟨3413662,3703444⟩,
  ⟨3413591,3703379⟩,
  ⟨3413520,3703314⟩,
  ⟨3413450,3703249⟩,
  ⟨3413379,3703184⟩,
  ⟨3413308,3703119⟩,
  ⟨3413238,3703054⟩,
  ⟨3413167,3702989⟩,
  ⟨3413096,3702924⟩,
  ⟨3413026,3702858⟩,
  ⟨3412955,3702793⟩,
  ⟨3412884,3702728⟩,
  ⟨3412814,3702663⟩,
  ⟨3412743,3702598⟩,
  ⟨3412673,3702533⟩,
  ⟨3412602,3702468⟩,
  ⟨3412531,3702403⟩,
  ⟨3412461,3702338⟩,
  ⟨3412390,3702273⟩
]

theorem screenA104000Block07776_07808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07776 screenA104000Boundary07808 screenA104000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7776 screenA104000Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07808_07840 : List CellEndpoint := [
  ⟨3412320,3702208⟩,
  ⟨3412249,3702143⟩,
  ⟨3412179,3702079⟩,
  ⟨3412108,3702014⟩,
  ⟨3412037,3701949⟩,
  ⟨3411967,3701884⟩,
  ⟨3411896,3701819⟩,
  ⟨3411826,3701754⟩,
  ⟨3411755,3701689⟩,
  ⟨3411685,3701624⟩,
  ⟨3411614,3701559⟩,
  ⟨3411544,3701494⟩,
  ⟨3411473,3701429⟩,
  ⟨3411403,3701364⟩,
  ⟨3411333,3701300⟩,
  ⟨3411262,3701235⟩,
  ⟨3411192,3701170⟩,
  ⟨3411121,3701105⟩,
  ⟨3411051,3701040⟩,
  ⟨3410980,3700975⟩,
  ⟨3410910,3700910⟩,
  ⟨3410839,3700846⟩,
  ⟨3410769,3700781⟩,
  ⟨3410699,3700716⟩,
  ⟨3410628,3700651⟩,
  ⟨3410558,3700586⟩,
  ⟨3410488,3700522⟩,
  ⟨3410417,3700457⟩,
  ⟨3410347,3700392⟩,
  ⟨3410276,3700327⟩,
  ⟨3410206,3700263⟩,
  ⟨3410136,3700198⟩
]

theorem screenA104000Block07808_07840 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07808 screenA104000Boundary07840 screenA104000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7808 screenA104000Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07840_07872 : List CellEndpoint := [
  ⟨3410065,3700133⟩,
  ⟨3409995,3700068⟩,
  ⟨3409925,3700004⟩,
  ⟨3409854,3699939⟩,
  ⟨3409784,3699874⟩,
  ⟨3409714,3699810⟩,
  ⟨3409644,3699745⟩,
  ⟨3409573,3699680⟩,
  ⟨3409503,3699615⟩,
  ⟨3409433,3699551⟩,
  ⟨3409363,3699486⟩,
  ⟨3409292,3699421⟩,
  ⟨3409222,3699357⟩,
  ⟨3409152,3699292⟩,
  ⟨3409082,3699228⟩,
  ⟨3409011,3699163⟩,
  ⟨3408941,3699098⟩,
  ⟨3408871,3699034⟩,
  ⟨3408801,3698969⟩,
  ⟨3408731,3698904⟩,
  ⟨3408660,3698840⟩,
  ⟨3408590,3698775⟩,
  ⟨3408520,3698711⟩,
  ⟨3408450,3698646⟩,
  ⟨3408380,3698582⟩,
  ⟨3408310,3698517⟩,
  ⟨3408239,3698452⟩,
  ⟨3408169,3698388⟩,
  ⟨3408099,3698323⟩,
  ⟨3408029,3698259⟩,
  ⟨3407959,3698194⟩,
  ⟨3407889,3698130⟩
]

theorem screenA104000Block07840_07872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07840 screenA104000Boundary07872 screenA104000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7840 screenA104000Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07872_07904 : List CellEndpoint := [
  ⟨3407819,3698065⟩,
  ⟨3407749,3698001⟩,
  ⟨3407679,3697936⟩,
  ⟨3407608,3697872⟩,
  ⟨3407538,3697807⟩,
  ⟨3407468,3697743⟩,
  ⟨3407398,3697678⟩,
  ⟨3407328,3697614⟩,
  ⟨3407258,3697549⟩,
  ⟨3407188,3697485⟩,
  ⟨3407118,3697421⟩,
  ⟨3407048,3697356⟩,
  ⟨3406978,3697292⟩,
  ⟨3406908,3697227⟩,
  ⟨3406838,3697163⟩,
  ⟨3406768,3697098⟩,
  ⟨3406698,3697034⟩,
  ⟨3406628,3696970⟩,
  ⟨3406558,3696905⟩,
  ⟨3406488,3696841⟩,
  ⟨3406418,3696777⟩,
  ⟨3406348,3696712⟩,
  ⟨3406278,3696648⟩,
  ⟨3406208,3696583⟩,
  ⟨3406139,3696519⟩,
  ⟨3406069,3696455⟩,
  ⟨3405999,3696391⟩,
  ⟨3405929,3696326⟩,
  ⟨3405859,3696262⟩,
  ⟨3405789,3696198⟩,
  ⟨3405719,3696133⟩,
  ⟨3405649,3696069⟩
]

theorem screenA104000Block07872_07904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07872 screenA104000Boundary07904 screenA104000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7872 screenA104000Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07904_07936 : List CellEndpoint := [
  ⟨3405579,3696005⟩,
  ⟨3405510,3695940⟩,
  ⟨3405440,3695876⟩,
  ⟨3405370,3695812⟩,
  ⟨3405300,3695748⟩,
  ⟨3405230,3695683⟩,
  ⟨3405160,3695619⟩,
  ⟨3405091,3695555⟩,
  ⟨3405021,3695491⟩,
  ⟨3404951,3695427⟩,
  ⟨3404881,3695362⟩,
  ⟨3404811,3695298⟩,
  ⟨3404742,3695234⟩,
  ⟨3404672,3695170⟩,
  ⟨3404602,3695106⟩,
  ⟨3404532,3695041⟩,
  ⟨3404462,3694977⟩,
  ⟨3404393,3694913⟩,
  ⟨3404323,3694849⟩,
  ⟨3404253,3694785⟩,
  ⟨3404184,3694721⟩,
  ⟨3404114,3694656⟩,
  ⟨3404044,3694592⟩,
  ⟨3403974,3694528⟩,
  ⟨3403905,3694464⟩,
  ⟨3403835,3694400⟩,
  ⟨3403765,3694336⟩,
  ⟨3403696,3694272⟩,
  ⟨3403626,3694208⟩,
  ⟨3403556,3694144⟩,
  ⟨3403487,3694080⟩,
  ⟨3403417,3694016⟩
]

theorem screenA104000Block07904_07936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07904 screenA104000Boundary07936 screenA104000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7904 screenA104000Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07936_07968 : List CellEndpoint := [
  ⟨3403347,3693952⟩,
  ⟨3403278,3693887⟩,
  ⟨3403208,3693823⟩,
  ⟨3403139,3693759⟩,
  ⟨3403069,3693695⟩,
  ⟨3402999,3693631⟩,
  ⟨3402930,3693567⟩,
  ⟨3402860,3693503⟩,
  ⟨3402791,3693439⟩,
  ⟨3402721,3693375⟩,
  ⟨3402651,3693311⟩,
  ⟨3402582,3693247⟩,
  ⟨3402512,3693183⟩,
  ⟨3402443,3693119⟩,
  ⟨3402373,3693056⟩,
  ⟨3402304,3692992⟩,
  ⟨3402234,3692928⟩,
  ⟨3402165,3692864⟩,
  ⟨3402095,3692800⟩,
  ⟨3402026,3692736⟩,
  ⟨3401956,3692672⟩,
  ⟨3401887,3692608⟩,
  ⟨3401817,3692544⟩,
  ⟨3401748,3692480⟩,
  ⟨3401678,3692416⟩,
  ⟨3401609,3692352⟩,
  ⟨3401539,3692289⟩,
  ⟨3401470,3692225⟩,
  ⟨3401401,3692161⟩,
  ⟨3401331,3692097⟩,
  ⟨3401262,3692033⟩,
  ⟨3401192,3691969⟩
]

theorem screenA104000Block07936_07968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07936 screenA104000Boundary07968 screenA104000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7936 screenA104000Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07968_08000 : List CellEndpoint := [
  ⟨3401123,3691906⟩,
  ⟨3401053,3691842⟩,
  ⟨3400984,3691778⟩,
  ⟨3400915,3691714⟩,
  ⟨3400845,3691650⟩,
  ⟨3400776,3691587⟩,
  ⟨3400706,3691523⟩,
  ⟨3400637,3691459⟩,
  ⟨3400568,3691395⟩,
  ⟨3400498,3691331⟩,
  ⟨3400429,3691268⟩,
  ⟨3400360,3691204⟩,
  ⟨3400290,3691140⟩,
  ⟨3400221,3691076⟩,
  ⟨3400152,3691013⟩,
  ⟨3400082,3690949⟩,
  ⟨3400013,3690885⟩,
  ⟨3399944,3690822⟩,
  ⟨3399875,3690758⟩,
  ⟨3399805,3690694⟩,
  ⟨3399736,3690630⟩,
  ⟨3399667,3690567⟩,
  ⟨3399597,3690503⟩,
  ⟨3399528,3690439⟩,
  ⟨3399459,3690376⟩,
  ⟨3399390,3690312⟩,
  ⟨3399321,3690249⟩,
  ⟨3399251,3690185⟩,
  ⟨3399182,3690121⟩,
  ⟨3399113,3690058⟩,
  ⟨3399044,3689994⟩,
  ⟨3398975,3689930⟩
]

theorem screenA104000Block07968_08000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07968 screenA104000Boundary08000 screenA104000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 7968 screenA104000Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08000_08032 : List CellEndpoint := [
  ⟨3398905,3689867⟩,
  ⟨3398836,3689803⟩,
  ⟨3398767,3689740⟩,
  ⟨3398698,3689676⟩,
  ⟨3398629,3689612⟩,
  ⟨3398560,3689549⟩,
  ⟨3398490,3689485⟩,
  ⟨3398421,3689422⟩,
  ⟨3398352,3689358⟩,
  ⟨3398283,3689295⟩,
  ⟨3398214,3689231⟩,
  ⟨3398145,3689168⟩,
  ⟨3398076,3689104⟩,
  ⟨3398007,3689041⟩,
  ⟨3397937,3688977⟩,
  ⟨3397868,3688914⟩,
  ⟨3397799,3688850⟩,
  ⟨3397730,3688787⟩,
  ⟨3397661,3688723⟩,
  ⟨3397592,3688660⟩,
  ⟨3397523,3688596⟩,
  ⟨3397454,3688533⟩,
  ⟨3397385,3688469⟩,
  ⟨3397316,3688406⟩,
  ⟨3397247,3688342⟩,
  ⟨3397178,3688279⟩,
  ⟨3397109,3688216⟩,
  ⟨3397040,3688152⟩,
  ⟨3396971,3688089⟩,
  ⟨3396902,3688025⟩,
  ⟨3396833,3687962⟩,
  ⟨3396764,3687899⟩
]

theorem screenA104000Block08000_08032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08000 screenA104000Boundary08032 screenA104000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8000 screenA104000Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08032_08064 : List CellEndpoint := [
  ⟨3396695,3687835⟩,
  ⟨3396626,3687772⟩,
  ⟨3396557,3687708⟩,
  ⟨3396488,3687645⟩,
  ⟨3396419,3687582⟩,
  ⟨3396350,3687518⟩,
  ⟨3396281,3687455⟩,
  ⟨3396212,3687392⟩,
  ⟨3396144,3687328⟩,
  ⟨3396075,3687265⟩,
  ⟨3396006,3687202⟩,
  ⟨3395937,3687138⟩,
  ⟨3395868,3687075⟩,
  ⟨3395799,3687012⟩,
  ⟨3395730,3686949⟩,
  ⟨3395661,3686885⟩,
  ⟨3395593,3686822⟩,
  ⟨3395524,3686759⟩,
  ⟨3395455,3686695⟩,
  ⟨3395386,3686632⟩,
  ⟨3395317,3686569⟩,
  ⟨3395248,3686506⟩,
  ⟨3395180,3686443⟩,
  ⟨3395111,3686379⟩,
  ⟨3395042,3686316⟩,
  ⟨3394973,3686253⟩,
  ⟨3394904,3686190⟩,
  ⟨3394836,3686127⟩,
  ⟨3394767,3686063⟩,
  ⟨3394698,3686000⟩,
  ⟨3394629,3685937⟩,
  ⟨3394561,3685874⟩
]

theorem screenA104000Block08032_08064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08032 screenA104000Boundary08064 screenA104000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8032 screenA104000Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08064_08096 : List CellEndpoint := [
  ⟨3394492,3685811⟩,
  ⟨3394423,3685747⟩,
  ⟨3394354,3685684⟩,
  ⟨3394286,3685621⟩,
  ⟨3394217,3685558⟩,
  ⟨3394148,3685495⟩,
  ⟨3394080,3685432⟩,
  ⟨3394011,3685369⟩,
  ⟨3393942,3685306⟩,
  ⟨3393873,3685243⟩,
  ⟨3393805,3685179⟩,
  ⟨3393736,3685116⟩,
  ⟨3393667,3685053⟩,
  ⟨3393599,3684990⟩,
  ⟨3393530,3684927⟩,
  ⟨3393462,3684864⟩,
  ⟨3393393,3684801⟩,
  ⟨3393324,3684738⟩,
  ⟨3393256,3684675⟩,
  ⟨3393187,3684612⟩,
  ⟨3393118,3684549⟩,
  ⟨3393050,3684486⟩,
  ⟨3392981,3684423⟩,
  ⟨3392913,3684360⟩,
  ⟨3392844,3684297⟩,
  ⟨3392776,3684234⟩,
  ⟨3392707,3684171⟩,
  ⟨3392638,3684108⟩,
  ⟨3392570,3684045⟩,
  ⟨3392501,3683982⟩,
  ⟨3392433,3683919⟩,
  ⟨3392364,3683856⟩
]

theorem screenA104000Block08064_08096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08064 screenA104000Boundary08096 screenA104000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8064 screenA104000Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08096_08128 : List CellEndpoint := [
  ⟨3392296,3683793⟩,
  ⟨3392227,3683730⟩,
  ⟨3392159,3683667⟩,
  ⟨3392090,3683604⟩,
  ⟨3392022,3683541⟩,
  ⟨3391953,3683479⟩,
  ⟨3391885,3683416⟩,
  ⟨3391816,3683353⟩,
  ⟨3391748,3683290⟩,
  ⟨3391679,3683227⟩,
  ⟨3391611,3683164⟩,
  ⟨3391542,3683101⟩,
  ⟨3391474,3683038⟩,
  ⟨3391406,3682976⟩,
  ⟨3391337,3682913⟩,
  ⟨3391269,3682850⟩,
  ⟨3391200,3682787⟩,
  ⟨3391132,3682724⟩,
  ⟨3391064,3682661⟩,
  ⟨3390995,3682599⟩,
  ⟨3390927,3682536⟩,
  ⟨3390858,3682473⟩,
  ⟨3390790,3682410⟩,
  ⟨3390722,3682347⟩,
  ⟨3390653,3682285⟩,
  ⟨3390585,3682222⟩,
  ⟨3390517,3682159⟩,
  ⟨3390448,3682096⟩,
  ⟨3390380,3682034⟩,
  ⟨3390312,3681971⟩,
  ⟨3390243,3681908⟩,
  ⟨3390175,3681845⟩
]

theorem screenA104000Block08096_08128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08096 screenA104000Boundary08128 screenA104000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8096 screenA104000Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08128_08160 : List CellEndpoint := [
  ⟨3390107,3681783⟩,
  ⟨3390038,3681720⟩,
  ⟨3389970,3681657⟩,
  ⟨3389902,3681594⟩,
  ⟨3389833,3681532⟩,
  ⟨3389765,3681469⟩,
  ⟨3389697,3681406⟩,
  ⟨3389629,3681344⟩,
  ⟨3389560,3681281⟩,
  ⟨3389492,3681218⟩,
  ⟨3389424,3681156⟩,
  ⟨3389356,3681093⟩,
  ⟨3389288,3681030⟩,
  ⟨3389219,3680968⟩,
  ⟨3389151,3680905⟩,
  ⟨3389083,3680843⟩,
  ⟨3389015,3680780⟩,
  ⟨3388946,3680717⟩,
  ⟨3388878,3680655⟩,
  ⟨3388810,3680592⟩,
  ⟨3388742,3680530⟩,
  ⟨3388674,3680467⟩,
  ⟨3388606,3680404⟩,
  ⟨3388537,3680342⟩,
  ⟨3388469,3680279⟩,
  ⟨3388401,3680217⟩,
  ⟨3388333,3680154⟩,
  ⟨3388265,3680092⟩,
  ⟨3388197,3680029⟩,
  ⟨3388129,3679967⟩,
  ⟨3388061,3679904⟩,
  ⟨3387993,3679842⟩
]

theorem screenA104000Block08128_08160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08128 screenA104000Boundary08160 screenA104000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8128 screenA104000Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08160_08192 : List CellEndpoint := [
  ⟨3387924,3679779⟩,
  ⟨3387856,3679717⟩,
  ⟨3387788,3679654⟩,
  ⟨3387720,3679592⟩,
  ⟨3387652,3679529⟩,
  ⟨3387584,3679467⟩,
  ⟨3387516,3679404⟩,
  ⟨3387448,3679342⟩,
  ⟨3387380,3679279⟩,
  ⟨3387312,3679217⟩,
  ⟨3387244,3679154⟩,
  ⟨3387176,3679092⟩,
  ⟨3387108,3679029⟩,
  ⟨3387040,3678967⟩,
  ⟨3386972,3678905⟩,
  ⟨3386904,3678842⟩,
  ⟨3386836,3678780⟩,
  ⟨3386768,3678717⟩,
  ⟨3386700,3678655⟩,
  ⟨3386632,3678593⟩,
  ⟨3386564,3678530⟩,
  ⟨3386496,3678468⟩,
  ⟨3386428,3678406⟩,
  ⟨3386360,3678343⟩,
  ⟨3386292,3678281⟩,
  ⟨3386224,3678219⟩,
  ⟨3386156,3678156⟩,
  ⟨3386089,3678094⟩,
  ⟨3386021,3678032⟩,
  ⟨3385953,3677969⟩,
  ⟨3385885,3677907⟩,
  ⟨3385817,3677845⟩
]

theorem screenA104000Block08160_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08160 screenA104000Boundary08192 screenA104000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8160 screenA104000Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows07680_07744 : List CellEndpoint := screenA104000Rows07680_07712++screenA104000Rows07712_07744
theorem screenA104000Block07680_07744 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07680 screenA104000Boundary07744 screenA104000Rows07680_07744 :=
  screenA104000Block07680_07712.append screenA104000Block07712_07744

def screenA104000Rows07744_07808 : List CellEndpoint := screenA104000Rows07744_07776++screenA104000Rows07776_07808
theorem screenA104000Block07744_07808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07744 screenA104000Boundary07808 screenA104000Rows07744_07808 :=
  screenA104000Block07744_07776.append screenA104000Block07776_07808

def screenA104000Rows07680_07808 : List CellEndpoint := screenA104000Rows07680_07744++screenA104000Rows07744_07808
theorem screenA104000Block07680_07808 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07680 screenA104000Boundary07808 screenA104000Rows07680_07808 :=
  screenA104000Block07680_07744.append screenA104000Block07744_07808

def screenA104000Rows07808_07872 : List CellEndpoint := screenA104000Rows07808_07840++screenA104000Rows07840_07872
theorem screenA104000Block07808_07872 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07808 screenA104000Boundary07872 screenA104000Rows07808_07872 :=
  screenA104000Block07808_07840.append screenA104000Block07840_07872

def screenA104000Rows07872_07936 : List CellEndpoint := screenA104000Rows07872_07904++screenA104000Rows07904_07936
theorem screenA104000Block07872_07936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07872 screenA104000Boundary07936 screenA104000Rows07872_07936 :=
  screenA104000Block07872_07904.append screenA104000Block07904_07936

def screenA104000Rows07808_07936 : List CellEndpoint := screenA104000Rows07808_07872++screenA104000Rows07872_07936
theorem screenA104000Block07808_07936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07808 screenA104000Boundary07936 screenA104000Rows07808_07936 :=
  screenA104000Block07808_07872.append screenA104000Block07872_07936

def screenA104000Rows07680_07936 : List CellEndpoint := screenA104000Rows07680_07808++screenA104000Rows07808_07936
theorem screenA104000Block07680_07936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07680 screenA104000Boundary07936 screenA104000Rows07680_07936 :=
  screenA104000Block07680_07808.append screenA104000Block07808_07936

def screenA104000Rows07936_08000 : List CellEndpoint := screenA104000Rows07936_07968++screenA104000Rows07968_08000
theorem screenA104000Block07936_08000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07936 screenA104000Boundary08000 screenA104000Rows07936_08000 :=
  screenA104000Block07936_07968.append screenA104000Block07968_08000

def screenA104000Rows08000_08064 : List CellEndpoint := screenA104000Rows08000_08032++screenA104000Rows08032_08064
theorem screenA104000Block08000_08064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08000 screenA104000Boundary08064 screenA104000Rows08000_08064 :=
  screenA104000Block08000_08032.append screenA104000Block08032_08064

def screenA104000Rows07936_08064 : List CellEndpoint := screenA104000Rows07936_08000++screenA104000Rows08000_08064
theorem screenA104000Block07936_08064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07936 screenA104000Boundary08064 screenA104000Rows07936_08064 :=
  screenA104000Block07936_08000.append screenA104000Block08000_08064

def screenA104000Rows08064_08128 : List CellEndpoint := screenA104000Rows08064_08096++screenA104000Rows08096_08128
theorem screenA104000Block08064_08128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08064 screenA104000Boundary08128 screenA104000Rows08064_08128 :=
  screenA104000Block08064_08096.append screenA104000Block08096_08128

def screenA104000Rows08128_08192 : List CellEndpoint := screenA104000Rows08128_08160++screenA104000Rows08160_08192
theorem screenA104000Block08128_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08128 screenA104000Boundary08192 screenA104000Rows08128_08192 :=
  screenA104000Block08128_08160.append screenA104000Block08160_08192

def screenA104000Rows08064_08192 : List CellEndpoint := screenA104000Rows08064_08128++screenA104000Rows08128_08192
theorem screenA104000Block08064_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08064 screenA104000Boundary08192 screenA104000Rows08064_08192 :=
  screenA104000Block08064_08128.append screenA104000Block08128_08192

def screenA104000Rows07936_08192 : List CellEndpoint := screenA104000Rows07936_08064++screenA104000Rows08064_08192
theorem screenA104000Block07936_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07936 screenA104000Boundary08192 screenA104000Rows07936_08192 :=
  screenA104000Block07936_08064.append screenA104000Block08064_08192

def screenA104000Rows07680_08192 : List CellEndpoint := screenA104000Rows07680_07936++screenA104000Rows07936_08192
theorem screenA104000Block07680_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07680 screenA104000Boundary08192 screenA104000Rows07680_08192 :=
  screenA104000Block07680_07936.append screenA104000Block07936_08192

end V8.RealModel.ScreenGrid
