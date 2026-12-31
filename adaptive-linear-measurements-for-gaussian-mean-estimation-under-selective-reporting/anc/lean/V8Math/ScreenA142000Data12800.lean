import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows12800_12832 : List CellEndpoint := [
  ⟨3222405,3531412⟩,
  ⟨3222359,3531371⟩,
  ⟨3222312,3531330⟩,
  ⟨3222265,3531288⟩,
  ⟨3222219,3531247⟩,
  ⟨3222172,3531206⟩,
  ⟨3222126,3531164⟩,
  ⟨3222079,3531123⟩,
  ⟨3222032,3531082⟩,
  ⟨3221986,3531040⟩,
  ⟨3221939,3530999⟩,
  ⟨3221893,3530958⟩,
  ⟨3221846,3530917⟩,
  ⟨3221800,3530875⟩,
  ⟨3221753,3530834⟩,
  ⟨3221706,3530793⟩,
  ⟨3221660,3530751⟩,
  ⟨3221613,3530710⟩,
  ⟨3221567,3530669⟩,
  ⟨3221520,3530628⟩,
  ⟨3221474,3530586⟩,
  ⟨3221427,3530545⟩,
  ⟨3221380,3530504⟩,
  ⟨3221334,3530463⟩,
  ⟨3221287,3530421⟩,
  ⟨3221241,3530380⟩,
  ⟨3221194,3530339⟩,
  ⟨3221148,3530298⟩,
  ⟨3221101,3530256⟩,
  ⟨3221055,3530215⟩,
  ⟨3221008,3530174⟩,
  ⟨3220962,3530133⟩
]

theorem screenA142000Block12800_12832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12800 screenA142000Boundary12832 screenA142000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12800 screenA142000Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12832_12864 : List CellEndpoint := [
  ⟨3220915,3530091⟩,
  ⟨3220869,3530050⟩,
  ⟨3220822,3530009⟩,
  ⟨3220776,3529968⟩,
  ⟨3220729,3529926⟩,
  ⟨3220682,3529885⟩,
  ⟨3220636,3529844⟩,
  ⟨3220589,3529803⟩,
  ⟨3220543,3529762⟩,
  ⟨3220496,3529720⟩,
  ⟨3220450,3529679⟩,
  ⟨3220403,3529638⟩,
  ⟨3220357,3529597⟩,
  ⟨3220311,3529555⟩,
  ⟨3220264,3529514⟩,
  ⟨3220218,3529473⟩,
  ⟨3220171,3529432⟩,
  ⟨3220125,3529391⟩,
  ⟨3220078,3529350⟩,
  ⟨3220032,3529308⟩,
  ⟨3219985,3529267⟩,
  ⟨3219939,3529226⟩,
  ⟨3219892,3529185⟩,
  ⟨3219846,3529144⟩,
  ⟨3219799,3529102⟩,
  ⟨3219753,3529061⟩,
  ⟨3219706,3529020⟩,
  ⟨3219660,3528979⟩,
  ⟨3219614,3528938⟩,
  ⟨3219567,3528897⟩,
  ⟨3219521,3528856⟩,
  ⟨3219474,3528814⟩
]

theorem screenA142000Block12832_12864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12832 screenA142000Boundary12864 screenA142000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12832 screenA142000Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12864_12896 : List CellEndpoint := [
  ⟨3219428,3528773⟩,
  ⟨3219381,3528732⟩,
  ⟨3219335,3528691⟩,
  ⟨3219288,3528650⟩,
  ⟨3219242,3528609⟩,
  ⟨3219196,3528568⟩,
  ⟨3219149,3528526⟩,
  ⟨3219103,3528485⟩,
  ⟨3219056,3528444⟩,
  ⟨3219010,3528403⟩,
  ⟨3218964,3528362⟩,
  ⟨3218917,3528321⟩,
  ⟨3218871,3528280⟩,
  ⟨3218824,3528239⟩,
  ⟨3218778,3528197⟩,
  ⟨3218732,3528156⟩,
  ⟨3218685,3528115⟩,
  ⟨3218639,3528074⟩,
  ⟨3218592,3528033⟩,
  ⟨3218546,3527992⟩,
  ⟨3218500,3527951⟩,
  ⟨3218453,3527910⟩,
  ⟨3218407,3527869⟩,
  ⟨3218360,3527828⟩,
  ⟨3218314,3527786⟩,
  ⟨3218268,3527745⟩,
  ⟨3218221,3527704⟩,
  ⟨3218175,3527663⟩,
  ⟨3218129,3527622⟩,
  ⟨3218082,3527581⟩,
  ⟨3218036,3527540⟩,
  ⟨3217990,3527499⟩
]

theorem screenA142000Block12864_12896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12864 screenA142000Boundary12896 screenA142000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12864 screenA142000Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12896_12928 : List CellEndpoint := [
  ⟨3217943,3527458⟩,
  ⟨3217897,3527417⟩,
  ⟨3217851,3527376⟩,
  ⟨3217804,3527335⟩,
  ⟨3217758,3527294⟩,
  ⟨3217712,3527253⟩,
  ⟨3217665,3527212⟩,
  ⟨3217619,3527171⟩,
  ⟨3217573,3527130⟩,
  ⟨3217526,3527089⟩,
  ⟨3217480,3527048⟩,
  ⟨3217434,3527006⟩,
  ⟨3217387,3526965⟩,
  ⟨3217341,3526924⟩,
  ⟨3217295,3526883⟩,
  ⟨3217248,3526842⟩,
  ⟨3217202,3526801⟩,
  ⟨3217156,3526760⟩,
  ⟨3217109,3526719⟩,
  ⟨3217063,3526678⟩,
  ⟨3217017,3526637⟩,
  ⟨3216971,3526596⟩,
  ⟨3216924,3526555⟩,
  ⟨3216878,3526514⟩,
  ⟨3216832,3526473⟩,
  ⟨3216785,3526432⟩,
  ⟨3216739,3526391⟩,
  ⟨3216693,3526350⟩,
  ⟨3216647,3526309⟩,
  ⟨3216600,3526268⟩,
  ⟨3216554,3526227⟩,
  ⟨3216508,3526186⟩
]

theorem screenA142000Block12896_12928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12896 screenA142000Boundary12928 screenA142000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12896 screenA142000Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12928_12960 : List CellEndpoint := [
  ⟨3216462,3526146⟩,
  ⟨3216415,3526105⟩,
  ⟨3216369,3526064⟩,
  ⟨3216323,3526023⟩,
  ⟨3216276,3525982⟩,
  ⟨3216230,3525941⟩,
  ⟨3216184,3525900⟩,
  ⟨3216138,3525859⟩,
  ⟨3216091,3525818⟩,
  ⟨3216045,3525777⟩,
  ⟨3215999,3525736⟩,
  ⟨3215953,3525695⟩,
  ⟨3215907,3525654⟩,
  ⟨3215860,3525613⟩,
  ⟨3215814,3525572⟩,
  ⟨3215768,3525531⟩,
  ⟨3215722,3525490⟩,
  ⟨3215675,3525449⟩,
  ⟨3215629,3525409⟩,
  ⟨3215583,3525368⟩,
  ⟨3215537,3525327⟩,
  ⟨3215491,3525286⟩,
  ⟨3215444,3525245⟩,
  ⟨3215398,3525204⟩,
  ⟨3215352,3525163⟩,
  ⟨3215306,3525122⟩,
  ⟨3215259,3525081⟩,
  ⟨3215213,3525040⟩,
  ⟨3215167,3524999⟩,
  ⟨3215121,3524959⟩,
  ⟨3215075,3524918⟩,
  ⟨3215029,3524877⟩
]

theorem screenA142000Block12928_12960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12928 screenA142000Boundary12960 screenA142000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12928 screenA142000Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12960_12992 : List CellEndpoint := [
  ⟨3214982,3524836⟩,
  ⟨3214936,3524795⟩,
  ⟨3214890,3524754⟩,
  ⟨3214844,3524713⟩,
  ⟨3214798,3524672⟩,
  ⟨3214751,3524632⟩,
  ⟨3214705,3524591⟩,
  ⟨3214659,3524550⟩,
  ⟨3214613,3524509⟩,
  ⟨3214567,3524468⟩,
  ⟨3214521,3524427⟩,
  ⟨3214474,3524386⟩,
  ⟨3214428,3524346⟩,
  ⟨3214382,3524305⟩,
  ⟨3214336,3524264⟩,
  ⟨3214290,3524223⟩,
  ⟨3214244,3524182⟩,
  ⟨3214198,3524141⟩,
  ⟨3214151,3524100⟩,
  ⟨3214105,3524060⟩,
  ⟨3214059,3524019⟩,
  ⟨3214013,3523978⟩,
  ⟨3213967,3523937⟩,
  ⟨3213921,3523896⟩,
  ⟨3213875,3523856⟩,
  ⟨3213829,3523815⟩,
  ⟨3213782,3523774⟩,
  ⟨3213736,3523733⟩,
  ⟨3213690,3523692⟩,
  ⟨3213644,3523651⟩,
  ⟨3213598,3523611⟩,
  ⟨3213552,3523570⟩
]

theorem screenA142000Block12960_12992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12960 screenA142000Boundary12992 screenA142000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12960 screenA142000Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12992_13024 : List CellEndpoint := [
  ⟨3213506,3523529⟩,
  ⟨3213460,3523488⟩,
  ⟨3213414,3523447⟩,
  ⟨3213368,3523407⟩,
  ⟨3213322,3523366⟩,
  ⟨3213275,3523325⟩,
  ⟨3213229,3523284⟩,
  ⟨3213183,3523244⟩,
  ⟨3213137,3523203⟩,
  ⟨3213091,3523162⟩,
  ⟨3213045,3523121⟩,
  ⟨3212999,3523081⟩,
  ⟨3212953,3523040⟩,
  ⟨3212907,3522999⟩,
  ⟨3212861,3522958⟩,
  ⟨3212815,3522917⟩,
  ⟨3212769,3522877⟩,
  ⟨3212723,3522836⟩,
  ⟨3212677,3522795⟩,
  ⟨3212631,3522754⟩,
  ⟨3212585,3522714⟩,
  ⟨3212539,3522673⟩,
  ⟨3212492,3522632⟩,
  ⟨3212446,3522592⟩,
  ⟨3212400,3522551⟩,
  ⟨3212354,3522510⟩,
  ⟨3212308,3522469⟩,
  ⟨3212262,3522429⟩,
  ⟨3212216,3522388⟩,
  ⟨3212170,3522347⟩,
  ⟨3212124,3522306⟩,
  ⟨3212078,3522266⟩
]

theorem screenA142000Block12992_13024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12992 screenA142000Boundary13024 screenA142000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 12992 screenA142000Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13024_13056 : List CellEndpoint := [
  ⟨3212032,3522225⟩,
  ⟨3211986,3522184⟩,
  ⟨3211940,3522144⟩,
  ⟨3211894,3522103⟩,
  ⟨3211848,3522062⟩,
  ⟨3211802,3522022⟩,
  ⟨3211756,3521981⟩,
  ⟨3211710,3521940⟩,
  ⟨3211664,3521899⟩,
  ⟨3211618,3521859⟩,
  ⟨3211572,3521818⟩,
  ⟨3211526,3521777⟩,
  ⟨3211480,3521737⟩,
  ⟨3211434,3521696⟩,
  ⟨3211388,3521655⟩,
  ⟨3211342,3521615⟩,
  ⟨3211296,3521574⟩,
  ⟨3211251,3521533⟩,
  ⟨3211205,3521493⟩,
  ⟨3211159,3521452⟩,
  ⟨3211113,3521411⟩,
  ⟨3211067,3521371⟩,
  ⟨3211021,3521330⟩,
  ⟨3210975,3521290⟩,
  ⟨3210929,3521249⟩,
  ⟨3210883,3521208⟩,
  ⟨3210837,3521168⟩,
  ⟨3210791,3521127⟩,
  ⟨3210745,3521086⟩,
  ⟨3210699,3521046⟩,
  ⟨3210653,3521005⟩,
  ⟨3210607,3520964⟩
]

theorem screenA142000Block13024_13056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13024 screenA142000Boundary13056 screenA142000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13024 screenA142000Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13056_13088 : List CellEndpoint := [
  ⟨3210561,3520924⟩,
  ⟨3210515,3520883⟩,
  ⟨3210469,3520843⟩,
  ⟨3210424,3520802⟩,
  ⟨3210378,3520761⟩,
  ⟨3210332,3520721⟩,
  ⟨3210286,3520680⟩,
  ⟨3210240,3520640⟩,
  ⟨3210194,3520599⟩,
  ⟨3210148,3520558⟩,
  ⟨3210102,3520518⟩,
  ⟨3210056,3520477⟩,
  ⟨3210010,3520437⟩,
  ⟨3209965,3520396⟩,
  ⟨3209919,3520355⟩,
  ⟨3209873,3520315⟩,
  ⟨3209827,3520274⟩,
  ⟨3209781,3520234⟩,
  ⟨3209735,3520193⟩,
  ⟨3209689,3520152⟩,
  ⟨3209643,3520112⟩,
  ⟨3209597,3520071⟩,
  ⟨3209552,3520031⟩,
  ⟨3209506,3519990⟩,
  ⟨3209460,3519950⟩,
  ⟨3209414,3519909⟩,
  ⟨3209368,3519869⟩,
  ⟨3209322,3519828⟩,
  ⟨3209276,3519787⟩,
  ⟨3209231,3519747⟩,
  ⟨3209185,3519706⟩,
  ⟨3209139,3519666⟩
]

theorem screenA142000Block13056_13088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13056 screenA142000Boundary13088 screenA142000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13056 screenA142000Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13088_13120 : List CellEndpoint := [
  ⟨3209093,3519625⟩,
  ⟨3209047,3519585⟩,
  ⟨3209001,3519544⟩,
  ⟨3208956,3519504⟩,
  ⟨3208910,3519463⟩,
  ⟨3208864,3519423⟩,
  ⟨3208818,3519382⟩,
  ⟨3208772,3519342⟩,
  ⟨3208726,3519301⟩,
  ⟨3208681,3519261⟩,
  ⟨3208635,3519220⟩,
  ⟨3208589,3519180⟩,
  ⟨3208543,3519139⟩,
  ⟨3208497,3519099⟩,
  ⟨3208451,3519058⟩,
  ⟨3208406,3519018⟩,
  ⟨3208360,3518977⟩,
  ⟨3208314,3518937⟩,
  ⟨3208268,3518896⟩,
  ⟨3208222,3518856⟩,
  ⟨3208177,3518815⟩,
  ⟨3208131,3518775⟩,
  ⟨3208085,3518734⟩,
  ⟨3208039,3518694⟩,
  ⟨3207993,3518653⟩,
  ⟨3207948,3518613⟩,
  ⟨3207902,3518572⟩,
  ⟨3207856,3518532⟩,
  ⟨3207810,3518491⟩,
  ⟨3207765,3518451⟩,
  ⟨3207719,3518410⟩,
  ⟨3207673,3518370⟩
]

theorem screenA142000Block13088_13120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13088 screenA142000Boundary13120 screenA142000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13088 screenA142000Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13120_13152 : List CellEndpoint := [
  ⟨3207627,3518330⟩,
  ⟨3207582,3518289⟩,
  ⟨3207536,3518249⟩,
  ⟨3207490,3518208⟩,
  ⟨3207444,3518168⟩,
  ⟨3207399,3518127⟩,
  ⟨3207353,3518087⟩,
  ⟨3207307,3518047⟩,
  ⟨3207261,3518006⟩,
  ⟨3207216,3517966⟩,
  ⟨3207170,3517925⟩,
  ⟨3207124,3517885⟩,
  ⟨3207078,3517844⟩,
  ⟨3207033,3517804⟩,
  ⟨3206987,3517764⟩,
  ⟨3206941,3517723⟩,
  ⟨3206896,3517683⟩,
  ⟨3206850,3517642⟩,
  ⟨3206804,3517602⟩,
  ⟨3206758,3517562⟩,
  ⟨3206713,3517521⟩,
  ⟨3206667,3517481⟩,
  ⟨3206621,3517440⟩,
  ⟨3206576,3517400⟩,
  ⟨3206530,3517360⟩,
  ⟨3206484,3517319⟩,
  ⟨3206438,3517279⟩,
  ⟨3206393,3517238⟩,
  ⟨3206347,3517198⟩,
  ⟨3206301,3517158⟩,
  ⟨3206256,3517117⟩,
  ⟨3206210,3517077⟩
]

theorem screenA142000Block13120_13152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13120 screenA142000Boundary13152 screenA142000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13120 screenA142000Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13152_13184 : List CellEndpoint := [
  ⟨3206164,3517037⟩,
  ⟨3206119,3516996⟩,
  ⟨3206073,3516956⟩,
  ⟨3206027,3516916⟩,
  ⟨3205982,3516875⟩,
  ⟨3205936,3516835⟩,
  ⟨3205890,3516794⟩,
  ⟨3205845,3516754⟩,
  ⟨3205799,3516714⟩,
  ⟨3205753,3516673⟩,
  ⟨3205708,3516633⟩,
  ⟨3205662,3516593⟩,
  ⟨3205616,3516552⟩,
  ⟨3205571,3516512⟩,
  ⟨3205525,3516472⟩,
  ⟨3205479,3516431⟩,
  ⟨3205434,3516391⟩,
  ⟨3205388,3516351⟩,
  ⟨3205342,3516310⟩,
  ⟨3205297,3516270⟩,
  ⟨3205251,3516230⟩,
  ⟨3205206,3516190⟩,
  ⟨3205160,3516149⟩,
  ⟨3205114,3516109⟩,
  ⟨3205069,3516069⟩,
  ⟨3205023,3516028⟩,
  ⟨3204977,3515988⟩,
  ⟨3204932,3515948⟩,
  ⟨3204886,3515907⟩,
  ⟨3204841,3515867⟩,
  ⟨3204795,3515827⟩,
  ⟨3204749,3515787⟩
]

theorem screenA142000Block13152_13184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13152 screenA142000Boundary13184 screenA142000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13152 screenA142000Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13184_13216 : List CellEndpoint := [
  ⟨3204704,3515746⟩,
  ⟨3204658,3515706⟩,
  ⟨3204613,3515666⟩,
  ⟨3204567,3515625⟩,
  ⟨3204522,3515585⟩,
  ⟨3204476,3515545⟩,
  ⟨3204430,3515505⟩,
  ⟨3204385,3515464⟩,
  ⟨3204339,3515424⟩,
  ⟨3204294,3515384⟩,
  ⟨3204248,3515344⟩,
  ⟨3204202,3515303⟩,
  ⟨3204157,3515263⟩,
  ⟨3204111,3515223⟩,
  ⟨3204066,3515183⟩,
  ⟨3204020,3515142⟩,
  ⟨3203975,3515102⟩,
  ⟨3203929,3515062⟩,
  ⟨3203884,3515022⟩,
  ⟨3203838,3514981⟩,
  ⟨3203793,3514941⟩,
  ⟨3203747,3514901⟩,
  ⟨3203701,3514861⟩,
  ⟨3203656,3514821⟩,
  ⟨3203610,3514780⟩,
  ⟨3203565,3514740⟩,
  ⟨3203519,3514700⟩,
  ⟨3203474,3514660⟩,
  ⟨3203428,3514620⟩,
  ⟨3203383,3514579⟩,
  ⟨3203337,3514539⟩,
  ⟨3203292,3514499⟩
]

theorem screenA142000Block13184_13216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13184 screenA142000Boundary13216 screenA142000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13184 screenA142000Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13216_13248 : List CellEndpoint := [
  ⟨3203246,3514459⟩,
  ⟨3203201,3514419⟩,
  ⟨3203155,3514378⟩,
  ⟨3203110,3514338⟩,
  ⟨3203064,3514298⟩,
  ⟨3203019,3514258⟩,
  ⟨3202973,3514218⟩,
  ⟨3202928,3514177⟩,
  ⟨3202882,3514137⟩,
  ⟨3202837,3514097⟩,
  ⟨3202791,3514057⟩,
  ⟨3202746,3514017⟩,
  ⟨3202700,3513977⟩,
  ⟨3202655,3513936⟩,
  ⟨3202609,3513896⟩,
  ⟨3202564,3513856⟩,
  ⟨3202518,3513816⟩,
  ⟨3202473,3513776⟩,
  ⟨3202427,3513736⟩,
  ⟨3202382,3513696⟩,
  ⟨3202336,3513655⟩,
  ⟨3202291,3513615⟩,
  ⟨3202246,3513575⟩,
  ⟨3202200,3513535⟩,
  ⟨3202155,3513495⟩,
  ⟨3202109,3513455⟩,
  ⟨3202064,3513415⟩,
  ⟨3202018,3513374⟩,
  ⟨3201973,3513334⟩,
  ⟨3201927,3513294⟩,
  ⟨3201882,3513254⟩,
  ⟨3201837,3513214⟩
]

theorem screenA142000Block13216_13248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13216 screenA142000Boundary13248 screenA142000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13216 screenA142000Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13248_13280 : List CellEndpoint := [
  ⟨3201791,3513174⟩,
  ⟨3201746,3513134⟩,
  ⟨3201700,3513094⟩,
  ⟨3201655,3513054⟩,
  ⟨3201609,3513013⟩,
  ⟨3201564,3512973⟩,
  ⟨3201519,3512933⟩,
  ⟨3201473,3512893⟩,
  ⟨3201428,3512853⟩,
  ⟨3201382,3512813⟩,
  ⟨3201337,3512773⟩,
  ⟨3201292,3512733⟩,
  ⟨3201246,3512693⟩,
  ⟨3201201,3512653⟩,
  ⟨3201155,3512613⟩,
  ⟨3201110,3512573⟩,
  ⟨3201064,3512532⟩,
  ⟨3201019,3512492⟩,
  ⟨3200974,3512452⟩,
  ⟨3200928,3512412⟩,
  ⟨3200883,3512372⟩,
  ⟨3200838,3512332⟩,
  ⟨3200792,3512292⟩,
  ⟨3200747,3512252⟩,
  ⟨3200701,3512212⟩,
  ⟨3200656,3512172⟩,
  ⟨3200611,3512132⟩,
  ⟨3200565,3512092⟩,
  ⟨3200520,3512052⟩,
  ⟨3200475,3512012⟩,
  ⟨3200429,3511972⟩,
  ⟨3200384,3511932⟩
]

theorem screenA142000Block13248_13280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13248 screenA142000Boundary13280 screenA142000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13248 screenA142000Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13280_13312 : List CellEndpoint := [
  ⟨3200338,3511892⟩,
  ⟨3200293,3511852⟩,
  ⟨3200248,3511812⟩,
  ⟨3200202,3511772⟩,
  ⟨3200157,3511732⟩,
  ⟨3200112,3511692⟩,
  ⟨3200066,3511652⟩,
  ⟨3200021,3511612⟩,
  ⟨3199976,3511572⟩,
  ⟨3199930,3511532⟩,
  ⟨3199885,3511492⟩,
  ⟨3199840,3511452⟩,
  ⟨3199794,3511412⟩,
  ⟨3199749,3511372⟩,
  ⟨3199704,3511332⟩,
  ⟨3199658,3511292⟩,
  ⟨3199613,3511252⟩,
  ⟨3199568,3511212⟩,
  ⟨3199523,3511172⟩,
  ⟨3199477,3511132⟩,
  ⟨3199432,3511092⟩,
  ⟨3199387,3511052⟩,
  ⟨3199341,3511012⟩,
  ⟨3199296,3510972⟩,
  ⟨3199251,3510932⟩,
  ⟨3199205,3510892⟩,
  ⟨3199160,3510852⟩,
  ⟨3199115,3510812⟩,
  ⟨3199070,3510772⟩,
  ⟨3199024,3510732⟩,
  ⟨3198979,3510692⟩,
  ⟨3198934,3510652⟩
]

theorem screenA142000Block13280_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13280 screenA142000Boundary13312 screenA142000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13280 screenA142000Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows12800_12864 : List CellEndpoint := screenA142000Rows12800_12832++screenA142000Rows12832_12864
theorem screenA142000Block12800_12864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12800 screenA142000Boundary12864 screenA142000Rows12800_12864 :=
  screenA142000Block12800_12832.append screenA142000Block12832_12864

def screenA142000Rows12864_12928 : List CellEndpoint := screenA142000Rows12864_12896++screenA142000Rows12896_12928
theorem screenA142000Block12864_12928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12864 screenA142000Boundary12928 screenA142000Rows12864_12928 :=
  screenA142000Block12864_12896.append screenA142000Block12896_12928

def screenA142000Rows12800_12928 : List CellEndpoint := screenA142000Rows12800_12864++screenA142000Rows12864_12928
theorem screenA142000Block12800_12928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12800 screenA142000Boundary12928 screenA142000Rows12800_12928 :=
  screenA142000Block12800_12864.append screenA142000Block12864_12928

def screenA142000Rows12928_12992 : List CellEndpoint := screenA142000Rows12928_12960++screenA142000Rows12960_12992
theorem screenA142000Block12928_12992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12928 screenA142000Boundary12992 screenA142000Rows12928_12992 :=
  screenA142000Block12928_12960.append screenA142000Block12960_12992

def screenA142000Rows12992_13056 : List CellEndpoint := screenA142000Rows12992_13024++screenA142000Rows13024_13056
theorem screenA142000Block12992_13056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12992 screenA142000Boundary13056 screenA142000Rows12992_13056 :=
  screenA142000Block12992_13024.append screenA142000Block13024_13056

def screenA142000Rows12928_13056 : List CellEndpoint := screenA142000Rows12928_12992++screenA142000Rows12992_13056
theorem screenA142000Block12928_13056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12928 screenA142000Boundary13056 screenA142000Rows12928_13056 :=
  screenA142000Block12928_12992.append screenA142000Block12992_13056

def screenA142000Rows12800_13056 : List CellEndpoint := screenA142000Rows12800_12928++screenA142000Rows12928_13056
theorem screenA142000Block12800_13056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12800 screenA142000Boundary13056 screenA142000Rows12800_13056 :=
  screenA142000Block12800_12928.append screenA142000Block12928_13056

def screenA142000Rows13056_13120 : List CellEndpoint := screenA142000Rows13056_13088++screenA142000Rows13088_13120
theorem screenA142000Block13056_13120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13056 screenA142000Boundary13120 screenA142000Rows13056_13120 :=
  screenA142000Block13056_13088.append screenA142000Block13088_13120

def screenA142000Rows13120_13184 : List CellEndpoint := screenA142000Rows13120_13152++screenA142000Rows13152_13184
theorem screenA142000Block13120_13184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13120 screenA142000Boundary13184 screenA142000Rows13120_13184 :=
  screenA142000Block13120_13152.append screenA142000Block13152_13184

def screenA142000Rows13056_13184 : List CellEndpoint := screenA142000Rows13056_13120++screenA142000Rows13120_13184
theorem screenA142000Block13056_13184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13056 screenA142000Boundary13184 screenA142000Rows13056_13184 :=
  screenA142000Block13056_13120.append screenA142000Block13120_13184

def screenA142000Rows13184_13248 : List CellEndpoint := screenA142000Rows13184_13216++screenA142000Rows13216_13248
theorem screenA142000Block13184_13248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13184 screenA142000Boundary13248 screenA142000Rows13184_13248 :=
  screenA142000Block13184_13216.append screenA142000Block13216_13248

def screenA142000Rows13248_13312 : List CellEndpoint := screenA142000Rows13248_13280++screenA142000Rows13280_13312
theorem screenA142000Block13248_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13248 screenA142000Boundary13312 screenA142000Rows13248_13312 :=
  screenA142000Block13248_13280.append screenA142000Block13280_13312

def screenA142000Rows13184_13312 : List CellEndpoint := screenA142000Rows13184_13248++screenA142000Rows13248_13312
theorem screenA142000Block13184_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13184 screenA142000Boundary13312 screenA142000Rows13184_13312 :=
  screenA142000Block13184_13248.append screenA142000Block13248_13312

def screenA142000Rows13056_13312 : List CellEndpoint := screenA142000Rows13056_13184++screenA142000Rows13184_13312
theorem screenA142000Block13056_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13056 screenA142000Boundary13312 screenA142000Rows13056_13312 :=
  screenA142000Block13056_13184.append screenA142000Block13184_13312

def screenA142000Rows12800_13312 : List CellEndpoint := screenA142000Rows12800_13056++screenA142000Rows13056_13312
theorem screenA142000Block12800_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12800 screenA142000Boundary13312 screenA142000Rows12800_13312 :=
  screenA142000Block12800_13056.append screenA142000Block13056_13312

end V8.RealModel.ScreenGrid
