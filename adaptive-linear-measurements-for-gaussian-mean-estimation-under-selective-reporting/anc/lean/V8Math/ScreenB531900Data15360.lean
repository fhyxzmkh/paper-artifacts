import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows15360_15392 : List CellEndpoint := [
  ⟨3505977,3797080⟩,
  ⟨3505941,3797048⟩,
  ⟨3505904,3797016⟩,
  ⟨3505868,3796984⟩,
  ⟨3505831,3796951⟩,
  ⟨3505795,3796919⟩,
  ⟨3505758,3796887⟩,
  ⟨3505722,3796854⟩,
  ⟨3505686,3796822⟩,
  ⟨3505649,3796790⟩,
  ⟨3505613,3796758⟩,
  ⟨3505576,3796725⟩,
  ⟨3505540,3796693⟩,
  ⟨3505503,3796661⟩,
  ⟨3505467,3796629⟩,
  ⟨3505431,3796596⟩,
  ⟨3505394,3796564⟩,
  ⟨3505358,3796532⟩,
  ⟨3505321,3796500⟩,
  ⟨3505285,3796467⟩,
  ⟨3505248,3796435⟩,
  ⟨3505212,3796403⟩,
  ⟨3505176,3796371⟩,
  ⟨3505139,3796338⟩,
  ⟨3505103,3796306⟩,
  ⟨3505066,3796274⟩,
  ⟨3505030,3796242⟩,
  ⟨3504994,3796209⟩,
  ⟨3504957,3796177⟩,
  ⟨3504921,3796145⟩,
  ⟨3504884,3796113⟩,
  ⟨3504848,3796080⟩
]

theorem screenB531900Block15360_15392 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary15392 screenB531900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15360 screenB531900Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15392_15424 : List CellEndpoint := [
  ⟨3504812,3796048⟩,
  ⟨3504775,3796016⟩,
  ⟨3504739,3795984⟩,
  ⟨3504703,3795951⟩,
  ⟨3504666,3795919⟩,
  ⟨3504630,3795887⟩,
  ⟨3504593,3795855⟩,
  ⟨3504557,3795823⟩,
  ⟨3504521,3795790⟩,
  ⟨3504484,3795758⟩,
  ⟨3504448,3795726⟩,
  ⟨3504412,3795694⟩,
  ⟨3504375,3795662⟩,
  ⟨3504339,3795629⟩,
  ⟨3504303,3795597⟩,
  ⟨3504266,3795565⟩,
  ⟨3504230,3795533⟩,
  ⟨3504193,3795500⟩,
  ⟨3504157,3795468⟩,
  ⟨3504121,3795436⟩,
  ⟨3504084,3795404⟩,
  ⟨3504048,3795372⟩,
  ⟨3504012,3795340⟩,
  ⟨3503975,3795307⟩,
  ⟨3503939,3795275⟩,
  ⟨3503903,3795243⟩,
  ⟨3503866,3795211⟩,
  ⟨3503830,3795179⟩,
  ⟨3503794,3795146⟩,
  ⟨3503757,3795114⟩,
  ⟨3503721,3795082⟩,
  ⟨3503685,3795050⟩
]

theorem screenB531900Block15392_15424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15392 screenB531900Boundary15424 screenB531900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15392 screenB531900Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15424_15456 : List CellEndpoint := [
  ⟨3503648,3795018⟩,
  ⟨3503612,3794986⟩,
  ⟨3503576,3794953⟩,
  ⟨3503539,3794921⟩,
  ⟨3503503,3794889⟩,
  ⟨3503467,3794857⟩,
  ⟨3503430,3794825⟩,
  ⟨3503394,3794793⟩,
  ⟨3503358,3794760⟩,
  ⟨3503322,3794728⟩,
  ⟨3503285,3794696⟩,
  ⟨3503249,3794664⟩,
  ⟨3503213,3794632⟩,
  ⟨3503176,3794600⟩,
  ⟨3503140,3794568⟩,
  ⟨3503104,3794535⟩,
  ⟨3503067,3794503⟩,
  ⟨3503031,3794471⟩,
  ⟨3502995,3794439⟩,
  ⟨3502959,3794407⟩,
  ⟨3502922,3794375⟩,
  ⟨3502886,3794343⟩,
  ⟨3502850,3794310⟩,
  ⟨3502813,3794278⟩,
  ⟨3502777,3794246⟩,
  ⟨3502741,3794214⟩,
  ⟨3502705,3794182⟩,
  ⟨3502668,3794150⟩,
  ⟨3502632,3794118⟩,
  ⟨3502596,3794086⟩,
  ⟨3502559,3794053⟩,
  ⟨3502523,3794021⟩
]

theorem screenB531900Block15424_15456 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15424 screenB531900Boundary15456 screenB531900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15424 screenB531900Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15456_15488 : List CellEndpoint := [
  ⟨3502487,3793989⟩,
  ⟨3502451,3793957⟩,
  ⟨3502414,3793925⟩,
  ⟨3502378,3793893⟩,
  ⟨3502342,3793861⟩,
  ⟨3502306,3793829⟩,
  ⟨3502269,3793797⟩,
  ⟨3502233,3793764⟩,
  ⟨3502197,3793732⟩,
  ⟨3502161,3793700⟩,
  ⟨3502124,3793668⟩,
  ⟨3502088,3793636⟩,
  ⟨3502052,3793604⟩,
  ⟨3502016,3793572⟩,
  ⟨3501979,3793540⟩,
  ⟨3501943,3793508⟩,
  ⟨3501907,3793476⟩,
  ⟨3501871,3793444⟩,
  ⟨3501834,3793411⟩,
  ⟨3501798,3793379⟩,
  ⟨3501762,3793347⟩,
  ⟨3501726,3793315⟩,
  ⟨3501689,3793283⟩,
  ⟨3501653,3793251⟩,
  ⟨3501617,3793219⟩,
  ⟨3501581,3793187⟩,
  ⟨3501545,3793155⟩,
  ⟨3501508,3793123⟩,
  ⟨3501472,3793091⟩,
  ⟨3501436,3793059⟩,
  ⟨3501400,3793027⟩,
  ⟨3501364,3792995⟩
]

theorem screenB531900Block15456_15488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15456 screenB531900Boundary15488 screenB531900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15456 screenB531900Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15488_15520 : List CellEndpoint := [
  ⟨3501327,3792963⟩,
  ⟨3501291,3792930⟩,
  ⟨3501255,3792898⟩,
  ⟨3501219,3792866⟩,
  ⟨3501182,3792834⟩,
  ⟨3501146,3792802⟩,
  ⟨3501110,3792770⟩,
  ⟨3501074,3792738⟩,
  ⟨3501038,3792706⟩,
  ⟨3501002,3792674⟩,
  ⟨3500965,3792642⟩,
  ⟨3500929,3792610⟩,
  ⟨3500893,3792578⟩,
  ⟨3500857,3792546⟩,
  ⟨3500821,3792514⟩,
  ⟨3500784,3792482⟩,
  ⟨3500748,3792450⟩,
  ⟨3500712,3792418⟩,
  ⟨3500676,3792386⟩,
  ⟨3500640,3792354⟩,
  ⟨3500603,3792322⟩,
  ⟨3500567,3792290⟩,
  ⟨3500531,3792258⟩,
  ⟨3500495,3792226⟩,
  ⟨3500459,3792194⟩,
  ⟨3500423,3792162⟩,
  ⟨3500386,3792130⟩,
  ⟨3500350,3792098⟩,
  ⟨3500314,3792066⟩,
  ⟨3500278,3792034⟩,
  ⟨3500242,3792002⟩,
  ⟨3500206,3791970⟩
]

theorem screenB531900Block15488_15520 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15488 screenB531900Boundary15520 screenB531900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15488 screenB531900Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15520_15552 : List CellEndpoint := [
  ⟨3500170,3791938⟩,
  ⟨3500133,3791906⟩,
  ⟨3500097,3791874⟩,
  ⟨3500061,3791842⟩,
  ⟨3500025,3791810⟩,
  ⟨3499989,3791778⟩,
  ⟨3499953,3791746⟩,
  ⟨3499916,3791714⟩,
  ⟨3499880,3791682⟩,
  ⟨3499844,3791650⟩,
  ⟨3499808,3791618⟩,
  ⟨3499772,3791586⟩,
  ⟨3499736,3791554⟩,
  ⟨3499700,3791522⟩,
  ⟨3499664,3791490⟩,
  ⟨3499627,3791458⟩,
  ⟨3499591,3791426⟩,
  ⟨3499555,3791394⟩,
  ⟨3499519,3791362⟩,
  ⟨3499483,3791330⟩,
  ⟨3499447,3791298⟩,
  ⟨3499411,3791266⟩,
  ⟨3499375,3791234⟩,
  ⟨3499338,3791202⟩,
  ⟨3499302,3791170⟩,
  ⟨3499266,3791138⟩,
  ⟨3499230,3791106⟩,
  ⟨3499194,3791075⟩,
  ⟨3499158,3791043⟩,
  ⟨3499122,3791011⟩,
  ⟨3499086,3790979⟩,
  ⟨3499050,3790947⟩
]

theorem screenB531900Block15520_15552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15520 screenB531900Boundary15552 screenB531900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15520 screenB531900Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15552_15584 : List CellEndpoint := [
  ⟨3499013,3790915⟩,
  ⟨3498977,3790883⟩,
  ⟨3498941,3790851⟩,
  ⟨3498905,3790819⟩,
  ⟨3498869,3790787⟩,
  ⟨3498833,3790755⟩,
  ⟨3498797,3790723⟩,
  ⟨3498761,3790691⟩,
  ⟨3498725,3790659⟩,
  ⟨3498689,3790627⟩,
  ⟨3498653,3790596⟩,
  ⟨3498617,3790564⟩,
  ⟨3498580,3790532⟩,
  ⟨3498544,3790500⟩,
  ⟨3498508,3790468⟩,
  ⟨3498472,3790436⟩,
  ⟨3498436,3790404⟩,
  ⟨3498400,3790372⟩,
  ⟨3498364,3790340⟩,
  ⟨3498328,3790308⟩,
  ⟨3498292,3790276⟩,
  ⟨3498256,3790245⟩,
  ⟨3498220,3790213⟩,
  ⟨3498184,3790181⟩,
  ⟨3498148,3790149⟩,
  ⟨3498112,3790117⟩,
  ⟨3498076,3790085⟩,
  ⟨3498040,3790053⟩,
  ⟨3498004,3790021⟩,
  ⟨3497967,3789989⟩,
  ⟨3497931,3789958⟩,
  ⟨3497895,3789926⟩
]

theorem screenB531900Block15552_15584 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15552 screenB531900Boundary15584 screenB531900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15552 screenB531900Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15584_15616 : List CellEndpoint := [
  ⟨3497859,3789894⟩,
  ⟨3497823,3789862⟩,
  ⟨3497787,3789830⟩,
  ⟨3497751,3789798⟩,
  ⟨3497715,3789766⟩,
  ⟨3497679,3789734⟩,
  ⟨3497643,3789703⟩,
  ⟨3497607,3789671⟩,
  ⟨3497571,3789639⟩,
  ⟨3497535,3789607⟩,
  ⟨3497499,3789575⟩,
  ⟨3497463,3789543⟩,
  ⟨3497427,3789511⟩,
  ⟨3497391,3789479⟩,
  ⟨3497355,3789448⟩,
  ⟨3497319,3789416⟩,
  ⟨3497283,3789384⟩,
  ⟨3497247,3789352⟩,
  ⟨3497211,3789320⟩,
  ⟨3497175,3789288⟩,
  ⟨3497139,3789257⟩,
  ⟨3497103,3789225⟩,
  ⟨3497067,3789193⟩,
  ⟨3497031,3789161⟩,
  ⟨3496995,3789129⟩,
  ⟨3496959,3789097⟩,
  ⟨3496923,3789066⟩,
  ⟨3496887,3789034⟩,
  ⟨3496851,3789002⟩,
  ⟨3496815,3788970⟩,
  ⟨3496779,3788938⟩,
  ⟨3496743,3788906⟩
]

theorem screenB531900Block15584_15616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15584 screenB531900Boundary15616 screenB531900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15584 screenB531900Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15616_15648 : List CellEndpoint := [
  ⟨3496707,3788875⟩,
  ⟨3496671,3788843⟩,
  ⟨3496635,3788811⟩,
  ⟨3496599,3788779⟩,
  ⟨3496563,3788747⟩,
  ⟨3496527,3788715⟩,
  ⟨3496491,3788684⟩,
  ⟨3496455,3788652⟩,
  ⟨3496419,3788620⟩,
  ⟨3496383,3788588⟩,
  ⟨3496347,3788556⟩,
  ⟨3496311,3788525⟩,
  ⟨3496276,3788493⟩,
  ⟨3496240,3788461⟩,
  ⟨3496204,3788429⟩,
  ⟨3496168,3788397⟩,
  ⟨3496132,3788366⟩,
  ⟨3496096,3788334⟩,
  ⟨3496060,3788302⟩,
  ⟨3496024,3788270⟩,
  ⟨3495988,3788238⟩,
  ⟨3495952,3788207⟩,
  ⟨3495916,3788175⟩,
  ⟨3495880,3788143⟩,
  ⟨3495844,3788111⟩,
  ⟨3495808,3788080⟩,
  ⟨3495772,3788048⟩,
  ⟨3495736,3788016⟩,
  ⟨3495700,3787984⟩,
  ⟨3495665,3787952⟩,
  ⟨3495629,3787921⟩,
  ⟨3495593,3787889⟩
]

theorem screenB531900Block15616_15648 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15616 screenB531900Boundary15648 screenB531900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15616 screenB531900Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15648_15680 : List CellEndpoint := [
  ⟨3495557,3787857⟩,
  ⟨3495521,3787825⟩,
  ⟨3495485,3787794⟩,
  ⟨3495449,3787762⟩,
  ⟨3495413,3787730⟩,
  ⟨3495377,3787698⟩,
  ⟨3495341,3787667⟩,
  ⟨3495305,3787635⟩,
  ⟨3495269,3787603⟩,
  ⟨3495234,3787571⟩,
  ⟨3495198,3787540⟩,
  ⟨3495162,3787508⟩,
  ⟨3495126,3787476⟩,
  ⟨3495090,3787444⟩,
  ⟨3495054,3787413⟩,
  ⟨3495018,3787381⟩,
  ⟨3494982,3787349⟩,
  ⟨3494946,3787317⟩,
  ⟨3494910,3787286⟩,
  ⟨3494875,3787254⟩,
  ⟨3494839,3787222⟩,
  ⟨3494803,3787191⟩,
  ⟨3494767,3787159⟩,
  ⟨3494731,3787127⟩,
  ⟨3494695,3787095⟩,
  ⟨3494659,3787064⟩,
  ⟨3494623,3787032⟩,
  ⟨3494587,3787000⟩,
  ⟨3494552,3786968⟩,
  ⟨3494516,3786937⟩,
  ⟨3494480,3786905⟩,
  ⟨3494444,3786873⟩
]

theorem screenB531900Block15648_15680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15648 screenB531900Boundary15680 screenB531900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15648 screenB531900Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15680_15712 : List CellEndpoint := [
  ⟨3494408,3786842⟩,
  ⟨3494372,3786810⟩,
  ⟨3494336,3786778⟩,
  ⟨3494300,3786747⟩,
  ⟨3494265,3786715⟩,
  ⟨3494229,3786683⟩,
  ⟨3494193,3786651⟩,
  ⟨3494157,3786620⟩,
  ⟨3494121,3786588⟩,
  ⟨3494085,3786556⟩,
  ⟨3494049,3786525⟩,
  ⟨3494014,3786493⟩,
  ⟨3493978,3786461⟩,
  ⟨3493942,3786430⟩,
  ⟨3493906,3786398⟩,
  ⟨3493870,3786366⟩,
  ⟨3493834,3786335⟩,
  ⟨3493798,3786303⟩,
  ⟨3493763,3786271⟩,
  ⟨3493727,3786240⟩,
  ⟨3493691,3786208⟩,
  ⟨3493655,3786176⟩,
  ⟨3493619,3786145⟩,
  ⟨3493583,3786113⟩,
  ⟨3493548,3786081⟩,
  ⟨3493512,3786050⟩,
  ⟨3493476,3786018⟩,
  ⟨3493440,3785986⟩,
  ⟨3493404,3785955⟩,
  ⟨3493369,3785923⟩,
  ⟨3493333,3785891⟩,
  ⟨3493297,3785860⟩
]

theorem screenB531900Block15680_15712 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15680 screenB531900Boundary15712 screenB531900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15680 screenB531900Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15712_15744 : List CellEndpoint := [
  ⟨3493261,3785828⟩,
  ⟨3493225,3785796⟩,
  ⟨3493189,3785765⟩,
  ⟨3493154,3785733⟩,
  ⟨3493118,3785701⟩,
  ⟨3493082,3785670⟩,
  ⟨3493046,3785638⟩,
  ⟨3493010,3785606⟩,
  ⟨3492975,3785575⟩,
  ⟨3492939,3785543⟩,
  ⟨3492903,3785512⟩,
  ⟨3492867,3785480⟩,
  ⟨3492831,3785448⟩,
  ⟨3492796,3785417⟩,
  ⟨3492760,3785385⟩,
  ⟨3492724,3785353⟩,
  ⟨3492688,3785322⟩,
  ⟨3492653,3785290⟩,
  ⟨3492617,3785259⟩,
  ⟨3492581,3785227⟩,
  ⟨3492545,3785195⟩,
  ⟨3492509,3785164⟩,
  ⟨3492474,3785132⟩,
  ⟨3492438,3785100⟩,
  ⟨3492402,3785069⟩,
  ⟨3492366,3785037⟩,
  ⟨3492331,3785006⟩,
  ⟨3492295,3784974⟩,
  ⟨3492259,3784942⟩,
  ⟨3492223,3784911⟩,
  ⟨3492187,3784879⟩,
  ⟨3492152,3784848⟩
]

theorem screenB531900Block15712_15744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15712 screenB531900Boundary15744 screenB531900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15712 screenB531900Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15744_15776 : List CellEndpoint := [
  ⟨3492116,3784816⟩,
  ⟨3492080,3784784⟩,
  ⟨3492044,3784753⟩,
  ⟨3492009,3784721⟩,
  ⟨3491973,3784690⟩,
  ⟨3491937,3784658⟩,
  ⟨3491901,3784627⟩,
  ⟨3491866,3784595⟩,
  ⟨3491830,3784563⟩,
  ⟨3491794,3784532⟩,
  ⟨3491759,3784500⟩,
  ⟨3491723,3784469⟩,
  ⟨3491687,3784437⟩,
  ⟨3491651,3784405⟩,
  ⟨3491616,3784374⟩,
  ⟨3491580,3784342⟩,
  ⟨3491544,3784311⟩,
  ⟨3491508,3784279⟩,
  ⟨3491473,3784248⟩,
  ⟨3491437,3784216⟩,
  ⟨3491401,3784185⟩,
  ⟨3491366,3784153⟩,
  ⟨3491330,3784121⟩,
  ⟨3491294,3784090⟩,
  ⟨3491258,3784058⟩,
  ⟨3491223,3784027⟩,
  ⟨3491187,3783995⟩,
  ⟨3491151,3783964⟩,
  ⟨3491116,3783932⟩,
  ⟨3491080,3783901⟩,
  ⟨3491044,3783869⟩,
  ⟨3491008,3783838⟩
]

theorem screenB531900Block15744_15776 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15744 screenB531900Boundary15776 screenB531900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15744 screenB531900Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15776_15808 : List CellEndpoint := [
  ⟨3490973,3783806⟩,
  ⟨3490937,3783774⟩,
  ⟨3490901,3783743⟩,
  ⟨3490866,3783711⟩,
  ⟨3490830,3783680⟩,
  ⟨3490794,3783648⟩,
  ⟨3490759,3783617⟩,
  ⟨3490723,3783585⟩,
  ⟨3490687,3783554⟩,
  ⟨3490652,3783522⟩,
  ⟨3490616,3783491⟩,
  ⟨3490580,3783459⟩,
  ⟨3490544,3783428⟩,
  ⟨3490509,3783396⟩,
  ⟨3490473,3783365⟩,
  ⟨3490437,3783333⟩,
  ⟨3490402,3783302⟩,
  ⟨3490366,3783270⟩,
  ⟨3490330,3783239⟩,
  ⟨3490295,3783207⟩,
  ⟨3490259,3783176⟩,
  ⟨3490223,3783144⟩,
  ⟨3490188,3783113⟩,
  ⟨3490152,3783081⟩,
  ⟨3490116,3783050⟩,
  ⟨3490081,3783018⟩,
  ⟨3490045,3782987⟩,
  ⟨3490010,3782955⟩,
  ⟨3489974,3782924⟩,
  ⟨3489938,3782892⟩,
  ⟨3489903,3782861⟩,
  ⟨3489867,3782829⟩
]

theorem screenB531900Block15776_15808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15776 screenB531900Boundary15808 screenB531900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15776 screenB531900Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15808_15840 : List CellEndpoint := [
  ⟨3489831,3782798⟩,
  ⟨3489796,3782766⟩,
  ⟨3489760,3782735⟩,
  ⟨3489724,3782703⟩,
  ⟨3489689,3782672⟩,
  ⟨3489653,3782640⟩,
  ⟨3489617,3782609⟩,
  ⟨3489582,3782577⟩,
  ⟨3489546,3782546⟩,
  ⟨3489511,3782514⟩,
  ⟨3489475,3782483⟩,
  ⟨3489439,3782452⟩,
  ⟨3489404,3782420⟩,
  ⟨3489368,3782389⟩,
  ⟨3489332,3782357⟩,
  ⟨3489297,3782326⟩,
  ⟨3489261,3782294⟩,
  ⟨3489226,3782263⟩,
  ⟨3489190,3782231⟩,
  ⟨3489154,3782200⟩,
  ⟨3489119,3782168⟩,
  ⟨3489083,3782137⟩,
  ⟨3489048,3782106⟩,
  ⟨3489012,3782074⟩,
  ⟨3488976,3782043⟩,
  ⟨3488941,3782011⟩,
  ⟨3488905,3781980⟩,
  ⟨3488870,3781948⟩,
  ⟨3488834,3781917⟩,
  ⟨3488798,3781886⟩,
  ⟨3488763,3781854⟩,
  ⟨3488727,3781823⟩
]

theorem screenB531900Block15808_15840 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15808 screenB531900Boundary15840 screenB531900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15808 screenB531900Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15840_15872 : List CellEndpoint := [
  ⟨3488692,3781791⟩,
  ⟨3488656,3781760⟩,
  ⟨3488620,3781728⟩,
  ⟨3488585,3781697⟩,
  ⟨3488549,3781666⟩,
  ⟨3488514,3781634⟩,
  ⟨3488478,3781603⟩,
  ⟨3488443,3781571⟩,
  ⟨3488407,3781540⟩,
  ⟨3488371,3781509⟩,
  ⟨3488336,3781477⟩,
  ⟨3488300,3781446⟩,
  ⟨3488265,3781414⟩,
  ⟨3488229,3781383⟩,
  ⟨3488194,3781351⟩,
  ⟨3488158,3781320⟩,
  ⟨3488122,3781289⟩,
  ⟨3488087,3781257⟩,
  ⟨3488051,3781226⟩,
  ⟨3488016,3781195⟩,
  ⟨3487980,3781163⟩,
  ⟨3487945,3781132⟩,
  ⟨3487909,3781100⟩,
  ⟨3487874,3781069⟩,
  ⟨3487838,3781038⟩,
  ⟨3487802,3781006⟩,
  ⟨3487767,3780975⟩,
  ⟨3487731,3780943⟩,
  ⟨3487696,3780912⟩,
  ⟨3487660,3780881⟩,
  ⟨3487625,3780849⟩,
  ⟨3487589,3780818⟩
]

theorem screenB531900Block15840_15872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15840 screenB531900Boundary15872 screenB531900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15840 screenB531900Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15872_15904 : List CellEndpoint := [
  ⟨3487554,3780787⟩,
  ⟨3487518,3780755⟩,
  ⟨3487483,3780724⟩,
  ⟨3487447,3780692⟩,
  ⟨3487412,3780661⟩,
  ⟨3487376,3780630⟩,
  ⟨3487340,3780598⟩,
  ⟨3487305,3780567⟩,
  ⟨3487269,3780536⟩,
  ⟨3487234,3780504⟩,
  ⟨3487198,3780473⟩,
  ⟨3487163,3780442⟩,
  ⟨3487127,3780410⟩,
  ⟨3487092,3780379⟩,
  ⟨3487056,3780348⟩,
  ⟨3487021,3780316⟩,
  ⟨3486985,3780285⟩,
  ⟨3486950,3780254⟩,
  ⟨3486914,3780222⟩,
  ⟨3486879,3780191⟩,
  ⟨3486843,3780160⟩,
  ⟨3486808,3780128⟩,
  ⟨3486772,3780097⟩,
  ⟨3486737,3780066⟩,
  ⟨3486701,3780034⟩,
  ⟨3486666,3780003⟩,
  ⟨3486630,3779972⟩,
  ⟨3486595,3779940⟩,
  ⟨3486559,3779909⟩,
  ⟨3486524,3779878⟩,
  ⟨3486488,3779846⟩,
  ⟨3486453,3779815⟩
]

theorem screenB531900Block15872_15904 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15872 screenB531900Boundary15904 screenB531900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15872 screenB531900Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15904_15936 : List CellEndpoint := [
  ⟨3486417,3779784⟩,
  ⟨3486382,3779752⟩,
  ⟨3486346,3779721⟩,
  ⟨3486311,3779690⟩,
  ⟨3486275,3779658⟩,
  ⟨3486240,3779627⟩,
  ⟨3486205,3779596⟩,
  ⟨3486169,3779565⟩,
  ⟨3486134,3779533⟩,
  ⟨3486098,3779502⟩,
  ⟨3486063,3779471⟩,
  ⟨3486027,3779439⟩,
  ⟨3485992,3779408⟩,
  ⟨3485956,3779377⟩,
  ⟨3485921,3779345⟩,
  ⟨3485885,3779314⟩,
  ⟨3485850,3779283⟩,
  ⟨3485814,3779252⟩,
  ⟨3485779,3779220⟩,
  ⟨3485744,3779189⟩,
  ⟨3485708,3779158⟩,
  ⟨3485673,3779127⟩,
  ⟨3485637,3779095⟩,
  ⟨3485602,3779064⟩,
  ⟨3485566,3779033⟩,
  ⟨3485531,3779001⟩,
  ⟨3485495,3778970⟩,
  ⟨3485460,3778939⟩,
  ⟨3485425,3778908⟩,
  ⟨3485389,3778876⟩,
  ⟨3485354,3778845⟩,
  ⟨3485318,3778814⟩
]

theorem screenB531900Block15904_15936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15904 screenB531900Boundary15936 screenB531900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15904 screenB531900Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15936_15968 : List CellEndpoint := [
  ⟨3485283,3778783⟩,
  ⟨3485247,3778751⟩,
  ⟨3485212,3778720⟩,
  ⟨3485177,3778689⟩,
  ⟨3485141,3778658⟩,
  ⟨3485106,3778626⟩,
  ⟨3485070,3778595⟩,
  ⟨3485035,3778564⟩,
  ⟨3485000,3778533⟩,
  ⟨3484964,3778501⟩,
  ⟨3484929,3778470⟩,
  ⟨3484893,3778439⟩,
  ⟨3484858,3778408⟩,
  ⟨3484823,3778376⟩,
  ⟨3484787,3778345⟩,
  ⟨3484752,3778314⟩,
  ⟨3484716,3778283⟩,
  ⟨3484681,3778251⟩,
  ⟨3484646,3778220⟩,
  ⟨3484610,3778189⟩,
  ⟨3484575,3778158⟩,
  ⟨3484539,3778127⟩,
  ⟨3484504,3778095⟩,
  ⟨3484469,3778064⟩,
  ⟨3484433,3778033⟩,
  ⟨3484398,3778002⟩,
  ⟨3484363,3777970⟩,
  ⟨3484327,3777939⟩,
  ⟨3484292,3777908⟩,
  ⟨3484256,3777877⟩,
  ⟨3484221,3777846⟩,
  ⟨3484186,3777814⟩
]

theorem screenB531900Block15936_15968 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15936 screenB531900Boundary15968 screenB531900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15936 screenB531900Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15968_16000 : List CellEndpoint := [
  ⟨3484150,3777783⟩,
  ⟨3484115,3777752⟩,
  ⟨3484080,3777721⟩,
  ⟨3484044,3777690⟩,
  ⟨3484009,3777658⟩,
  ⟨3483973,3777627⟩,
  ⟨3483938,3777596⟩,
  ⟨3483903,3777565⟩,
  ⟨3483867,3777534⟩,
  ⟨3483832,3777502⟩,
  ⟨3483797,3777471⟩,
  ⟨3483761,3777440⟩,
  ⟨3483726,3777409⟩,
  ⟨3483691,3777378⟩,
  ⟨3483655,3777347⟩,
  ⟨3483620,3777315⟩,
  ⟨3483585,3777284⟩,
  ⟨3483549,3777253⟩,
  ⟨3483514,3777222⟩,
  ⟨3483479,3777191⟩,
  ⟨3483443,3777160⟩,
  ⟨3483408,3777128⟩,
  ⟨3483373,3777097⟩,
  ⟨3483337,3777066⟩,
  ⟨3483302,3777035⟩,
  ⟨3483267,3777004⟩,
  ⟨3483231,3776973⟩,
  ⟨3483196,3776941⟩,
  ⟨3483161,3776910⟩,
  ⟨3483125,3776879⟩,
  ⟨3483090,3776848⟩,
  ⟨3483055,3776817⟩
]

theorem screenB531900Block15968_16000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15968 screenB531900Boundary16000 screenB531900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15968 screenB531900Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16000_16032 : List CellEndpoint := [
  ⟨3483019,3776786⟩,
  ⟨3482984,3776755⟩,
  ⟨3482949,3776723⟩,
  ⟨3482913,3776692⟩,
  ⟨3482878,3776661⟩,
  ⟨3482843,3776630⟩,
  ⟨3482807,3776599⟩,
  ⟨3482772,3776568⟩,
  ⟨3482737,3776537⟩,
  ⟨3482702,3776505⟩,
  ⟨3482666,3776474⟩,
  ⟨3482631,3776443⟩,
  ⟨3482596,3776412⟩,
  ⟨3482560,3776381⟩,
  ⟨3482525,3776350⟩,
  ⟨3482490,3776319⟩,
  ⟨3482455,3776288⟩,
  ⟨3482419,3776256⟩,
  ⟨3482384,3776225⟩,
  ⟨3482349,3776194⟩,
  ⟨3482313,3776163⟩,
  ⟨3482278,3776132⟩,
  ⟨3482243,3776101⟩,
  ⟨3482208,3776070⟩,
  ⟨3482172,3776039⟩,
  ⟨3482137,3776008⟩,
  ⟨3482102,3775976⟩,
  ⟨3482066,3775945⟩,
  ⟨3482031,3775914⟩,
  ⟨3481996,3775883⟩,
  ⟨3481961,3775852⟩,
  ⟨3481925,3775821⟩
]

theorem screenB531900Block16000_16032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16000 screenB531900Boundary16032 screenB531900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16000 screenB531900Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16032_16064 : List CellEndpoint := [
  ⟨3481890,3775790⟩,
  ⟨3481855,3775759⟩,
  ⟨3481820,3775728⟩,
  ⟨3481784,3775697⟩,
  ⟨3481749,3775665⟩,
  ⟨3481714,3775634⟩,
  ⟨3481679,3775603⟩,
  ⟨3481643,3775572⟩,
  ⟨3481608,3775541⟩,
  ⟨3481573,3775510⟩,
  ⟨3481538,3775479⟩,
  ⟨3481502,3775448⟩,
  ⟨3481467,3775417⟩,
  ⟨3481432,3775386⟩,
  ⟨3481397,3775355⟩,
  ⟨3481361,3775324⟩,
  ⟨3481326,3775293⟩,
  ⟨3481291,3775262⟩,
  ⟨3481256,3775230⟩,
  ⟨3481220,3775199⟩,
  ⟨3481185,3775168⟩,
  ⟨3481150,3775137⟩,
  ⟨3481115,3775106⟩,
  ⟨3481080,3775075⟩,
  ⟨3481044,3775044⟩,
  ⟨3481009,3775013⟩,
  ⟨3480974,3774982⟩,
  ⟨3480939,3774951⟩,
  ⟨3480904,3774920⟩,
  ⟨3480868,3774889⟩,
  ⟨3480833,3774858⟩,
  ⟨3480798,3774827⟩
]

theorem screenB531900Block16032_16064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16032 screenB531900Boundary16064 screenB531900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16032 screenB531900Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16064_16096 : List CellEndpoint := [
  ⟨3480763,3774796⟩,
  ⟨3480727,3774765⟩,
  ⟨3480692,3774734⟩,
  ⟨3480657,3774703⟩,
  ⟨3480622,3774672⟩,
  ⟨3480587,3774641⟩,
  ⟨3480551,3774610⟩,
  ⟨3480516,3774579⟩,
  ⟨3480481,3774548⟩,
  ⟨3480446,3774517⟩,
  ⟨3480411,3774486⟩,
  ⟨3480376,3774454⟩,
  ⟨3480340,3774423⟩,
  ⟨3480305,3774392⟩,
  ⟨3480270,3774361⟩,
  ⟨3480235,3774330⟩,
  ⟨3480200,3774299⟩,
  ⟨3480164,3774268⟩,
  ⟨3480129,3774237⟩,
  ⟨3480094,3774206⟩,
  ⟨3480059,3774175⟩,
  ⟨3480024,3774144⟩,
  ⟨3479989,3774113⟩,
  ⟨3479953,3774082⟩,
  ⟨3479918,3774051⟩,
  ⟨3479883,3774020⟩,
  ⟨3479848,3773989⟩,
  ⟨3479813,3773958⟩,
  ⟨3479778,3773927⟩,
  ⟨3479742,3773896⟩,
  ⟨3479707,3773865⟩,
  ⟨3479672,3773834⟩
]

theorem screenB531900Block16064_16096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16064 screenB531900Boundary16096 screenB531900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16064 screenB531900Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16096_16128 : List CellEndpoint := [
  ⟨3479637,3773803⟩,
  ⟨3479602,3773772⟩,
  ⟨3479567,3773742⟩,
  ⟨3479531,3773711⟩,
  ⟨3479496,3773680⟩,
  ⟨3479461,3773649⟩,
  ⟨3479426,3773618⟩,
  ⟨3479391,3773587⟩,
  ⟨3479356,3773556⟩,
  ⟨3479321,3773525⟩,
  ⟨3479285,3773494⟩,
  ⟨3479250,3773463⟩,
  ⟨3479215,3773432⟩,
  ⟨3479180,3773401⟩,
  ⟨3479145,3773370⟩,
  ⟨3479110,3773339⟩,
  ⟨3479075,3773308⟩,
  ⟨3479040,3773277⟩,
  ⟨3479004,3773246⟩,
  ⟨3478969,3773215⟩,
  ⟨3478934,3773184⟩,
  ⟨3478899,3773153⟩,
  ⟨3478864,3773122⟩,
  ⟨3478829,3773091⟩,
  ⟨3478794,3773060⟩,
  ⟨3478759,3773029⟩,
  ⟨3478723,3772998⟩,
  ⟨3478688,3772968⟩,
  ⟨3478653,3772937⟩,
  ⟨3478618,3772906⟩,
  ⟨3478583,3772875⟩,
  ⟨3478548,3772844⟩
]

theorem screenB531900Block16096_16128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16096 screenB531900Boundary16128 screenB531900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16096 screenB531900Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16128_16160 : List CellEndpoint := [
  ⟨3478513,3772813⟩,
  ⟨3478478,3772782⟩,
  ⟨3478443,3772751⟩,
  ⟨3478408,3772720⟩,
  ⟨3478372,3772689⟩,
  ⟨3478337,3772658⟩,
  ⟨3478302,3772627⟩,
  ⟨3478267,3772596⟩,
  ⟨3478232,3772566⟩,
  ⟨3478197,3772535⟩,
  ⟨3478162,3772504⟩,
  ⟨3478127,3772473⟩,
  ⟨3478092,3772442⟩,
  ⟨3478057,3772411⟩,
  ⟨3478022,3772380⟩,
  ⟨3477987,3772349⟩,
  ⟨3477951,3772318⟩,
  ⟨3477916,3772287⟩,
  ⟨3477881,3772256⟩,
  ⟨3477846,3772226⟩,
  ⟨3477811,3772195⟩,
  ⟨3477776,3772164⟩,
  ⟨3477741,3772133⟩,
  ⟨3477706,3772102⟩,
  ⟨3477671,3772071⟩,
  ⟨3477636,3772040⟩,
  ⟨3477601,3772009⟩,
  ⟨3477566,3771978⟩,
  ⟨3477531,3771948⟩,
  ⟨3477496,3771917⟩,
  ⟨3477461,3771886⟩,
  ⟨3477426,3771855⟩
]

theorem screenB531900Block16128_16160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16128 screenB531900Boundary16160 screenB531900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16128 screenB531900Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16160_16192 : List CellEndpoint := [
  ⟨3477390,3771824⟩,
  ⟨3477355,3771793⟩,
  ⟨3477320,3771762⟩,
  ⟨3477285,3771731⟩,
  ⟨3477250,3771701⟩,
  ⟨3477215,3771670⟩,
  ⟨3477180,3771639⟩,
  ⟨3477145,3771608⟩,
  ⟨3477110,3771577⟩,
  ⟨3477075,3771546⟩,
  ⟨3477040,3771515⟩,
  ⟨3477005,3771485⟩,
  ⟨3476970,3771454⟩,
  ⟨3476935,3771423⟩,
  ⟨3476900,3771392⟩,
  ⟨3476865,3771361⟩,
  ⟨3476830,3771330⟩,
  ⟨3476795,3771299⟩,
  ⟨3476760,3771269⟩,
  ⟨3476725,3771238⟩,
  ⟨3476690,3771207⟩,
  ⟨3476655,3771176⟩,
  ⟨3476620,3771145⟩,
  ⟨3476585,3771114⟩,
  ⟨3476550,3771084⟩,
  ⟨3476515,3771053⟩,
  ⟨3476480,3771022⟩,
  ⟨3476445,3770991⟩,
  ⟨3476410,3770960⟩,
  ⟨3476375,3770929⟩,
  ⟨3476340,3770899⟩,
  ⟨3476305,3770868⟩
]

theorem screenB531900Block16160_16192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16160 screenB531900Boundary16192 screenB531900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16160 screenB531900Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16192_16224 : List CellEndpoint := [
  ⟨3476270,3770837⟩,
  ⟨3476235,3770806⟩,
  ⟨3476200,3770775⟩,
  ⟨3476165,3770744⟩,
  ⟨3476130,3770714⟩,
  ⟨3476095,3770683⟩,
  ⟨3476060,3770652⟩,
  ⟨3476025,3770621⟩,
  ⟨3475990,3770590⟩,
  ⟨3475955,3770560⟩,
  ⟨3475920,3770529⟩,
  ⟨3475885,3770498⟩,
  ⟨3475850,3770467⟩,
  ⟨3475815,3770436⟩,
  ⟨3475780,3770406⟩,
  ⟨3475745,3770375⟩,
  ⟨3475710,3770344⟩,
  ⟨3475675,3770313⟩,
  ⟨3475640,3770282⟩,
  ⟨3475605,3770252⟩,
  ⟨3475570,3770221⟩,
  ⟨3475535,3770190⟩,
  ⟨3475500,3770159⟩,
  ⟨3475465,3770128⟩,
  ⟨3475430,3770098⟩,
  ⟨3475395,3770067⟩,
  ⟨3475361,3770036⟩,
  ⟨3475326,3770005⟩,
  ⟨3475291,3769975⟩,
  ⟨3475256,3769944⟩,
  ⟨3475221,3769913⟩,
  ⟨3475186,3769882⟩
]

theorem screenB531900Block16192_16224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16192 screenB531900Boundary16224 screenB531900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16192 screenB531900Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16224_16256 : List CellEndpoint := [
  ⟨3475151,3769852⟩,
  ⟨3475116,3769821⟩,
  ⟨3475081,3769790⟩,
  ⟨3475046,3769759⟩,
  ⟨3475011,3769728⟩,
  ⟨3474976,3769698⟩,
  ⟨3474941,3769667⟩,
  ⟨3474906,3769636⟩,
  ⟨3474871,3769605⟩,
  ⟨3474836,3769575⟩,
  ⟨3474802,3769544⟩,
  ⟨3474767,3769513⟩,
  ⟨3474732,3769482⟩,
  ⟨3474697,3769452⟩,
  ⟨3474662,3769421⟩,
  ⟨3474627,3769390⟩,
  ⟨3474592,3769359⟩,
  ⟨3474557,3769329⟩,
  ⟨3474522,3769298⟩,
  ⟨3474487,3769267⟩,
  ⟨3474452,3769237⟩,
  ⟨3474418,3769206⟩,
  ⟨3474383,3769175⟩,
  ⟨3474348,3769144⟩,
  ⟨3474313,3769114⟩,
  ⟨3474278,3769083⟩,
  ⟨3474243,3769052⟩,
  ⟨3474208,3769021⟩,
  ⟨3474173,3768991⟩,
  ⟨3474138,3768960⟩,
  ⟨3474103,3768929⟩,
  ⟨3474069,3768899⟩
]

theorem screenB531900Block16224_16256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16224 screenB531900Boundary16256 screenB531900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16224 screenB531900Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16256_16288 : List CellEndpoint := [
  ⟨3474034,3768868⟩,
  ⟨3473999,3768837⟩,
  ⟨3473964,3768806⟩,
  ⟨3473929,3768776⟩,
  ⟨3473894,3768745⟩,
  ⟨3473859,3768714⟩,
  ⟨3473824,3768684⟩,
  ⟨3473790,3768653⟩,
  ⟨3473755,3768622⟩,
  ⟨3473720,3768591⟩,
  ⟨3473685,3768561⟩,
  ⟨3473650,3768530⟩,
  ⟨3473615,3768499⟩,
  ⟨3473580,3768469⟩,
  ⟨3473545,3768438⟩,
  ⟨3473511,3768407⟩,
  ⟨3473476,3768377⟩,
  ⟨3473441,3768346⟩,
  ⟨3473406,3768315⟩,
  ⟨3473371,3768285⟩,
  ⟨3473336,3768254⟩,
  ⟨3473301,3768223⟩,
  ⟨3473267,3768193⟩,
  ⟨3473232,3768162⟩,
  ⟨3473197,3768131⟩,
  ⟨3473162,3768101⟩,
  ⟨3473127,3768070⟩,
  ⟨3473092,3768039⟩,
  ⟨3473058,3768008⟩,
  ⟨3473023,3767978⟩,
  ⟨3472988,3767947⟩,
  ⟨3472953,3767917⟩
]

theorem screenB531900Block16256_16288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16256 screenB531900Boundary16288 screenB531900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16256 screenB531900Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16288_16320 : List CellEndpoint := [
  ⟨3472918,3767886⟩,
  ⟨3472883,3767855⟩,
  ⟨3472849,3767825⟩,
  ⟨3472814,3767794⟩,
  ⟨3472779,3767763⟩,
  ⟨3472744,3767733⟩,
  ⟨3472709,3767702⟩,
  ⟨3472674,3767671⟩,
  ⟨3472640,3767641⟩,
  ⟨3472605,3767610⟩,
  ⟨3472570,3767579⟩,
  ⟨3472535,3767549⟩,
  ⟨3472500,3767518⟩,
  ⟨3472465,3767487⟩,
  ⟨3472431,3767457⟩,
  ⟨3472396,3767426⟩,
  ⟨3472361,3767395⟩,
  ⟨3472326,3767365⟩,
  ⟨3472291,3767334⟩,
  ⟨3472257,3767304⟩,
  ⟨3472222,3767273⟩,
  ⟨3472187,3767242⟩,
  ⟨3472152,3767212⟩,
  ⟨3472117,3767181⟩,
  ⟨3472083,3767150⟩,
  ⟨3472048,3767120⟩,
  ⟨3472013,3767089⟩,
  ⟨3471978,3767059⟩,
  ⟨3471943,3767028⟩,
  ⟨3471909,3766997⟩,
  ⟨3471874,3766967⟩,
  ⟨3471839,3766936⟩
]

theorem screenB531900Block16288_16320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16288 screenB531900Boundary16320 screenB531900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16288 screenB531900Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16320_16352 : List CellEndpoint := [
  ⟨3471804,3766906⟩,
  ⟨3471769,3766875⟩,
  ⟨3471735,3766844⟩,
  ⟨3471700,3766814⟩,
  ⟨3471665,3766783⟩,
  ⟨3471630,3766753⟩,
  ⟨3471596,3766722⟩,
  ⟨3471561,3766691⟩,
  ⟨3471526,3766661⟩,
  ⟨3471491,3766630⟩,
  ⟨3471456,3766600⟩,
  ⟨3471422,3766569⟩,
  ⟨3471387,3766538⟩,
  ⟨3471352,3766508⟩,
  ⟨3471317,3766477⟩,
  ⟨3471283,3766447⟩,
  ⟨3471248,3766416⟩,
  ⟨3471213,3766385⟩,
  ⟨3471178,3766355⟩,
  ⟨3471144,3766324⟩,
  ⟨3471109,3766294⟩,
  ⟨3471074,3766263⟩,
  ⟨3471039,3766233⟩,
  ⟨3471005,3766202⟩,
  ⟨3470970,3766171⟩,
  ⟨3470935,3766141⟩,
  ⟨3470900,3766110⟩,
  ⟨3470866,3766080⟩,
  ⟨3470831,3766049⟩,
  ⟨3470796,3766019⟩,
  ⟨3470761,3765988⟩,
  ⟨3470727,3765958⟩
]

theorem screenB531900Block16320_16352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16320 screenB531900Boundary16352 screenB531900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16320 screenB531900Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows16352_16384 : List CellEndpoint := [
  ⟨3470692,3765927⟩,
  ⟨3470657,3765896⟩,
  ⟨3470622,3765866⟩,
  ⟨3470588,3765835⟩,
  ⟨3470553,3765805⟩,
  ⟨3470518,3765774⟩,
  ⟨3470484,3765744⟩,
  ⟨3470449,3765713⟩,
  ⟨3470414,3765683⟩,
  ⟨3470379,3765652⟩,
  ⟨3470345,3765621⟩,
  ⟨3470310,3765591⟩,
  ⟨3470275,3765560⟩,
  ⟨3470241,3765530⟩,
  ⟨3470206,3765499⟩,
  ⟨3470171,3765469⟩,
  ⟨3470136,3765438⟩,
  ⟨3470102,3765408⟩,
  ⟨3470067,3765377⟩,
  ⟨3470032,3765347⟩,
  ⟨3469998,3765316⟩,
  ⟨3469963,3765286⟩,
  ⟨3469928,3765255⟩,
  ⟨3469894,3765225⟩,
  ⟨3469859,3765194⟩,
  ⟨3469824,3765164⟩,
  ⟨3469789,3765133⟩,
  ⟨3469755,3765103⟩,
  ⟨3469720,3765072⟩,
  ⟨3469685,3765042⟩,
  ⟨3469651,3765011⟩,
  ⟨3469616,3764981⟩
]

theorem screenB531900Block16352_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16352 screenB531900Boundary16384 screenB531900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 16352 screenB531900Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15360_15424 : List CellEndpoint := screenB531900Rows15360_15392++screenB531900Rows15392_15424
theorem screenB531900Block15360_15424 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary15424 screenB531900Rows15360_15424 :=
  screenB531900Block15360_15392.append screenB531900Block15392_15424

def screenB531900Rows15424_15488 : List CellEndpoint := screenB531900Rows15424_15456++screenB531900Rows15456_15488
theorem screenB531900Block15424_15488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15424 screenB531900Boundary15488 screenB531900Rows15424_15488 :=
  screenB531900Block15424_15456.append screenB531900Block15456_15488

def screenB531900Rows15360_15488 : List CellEndpoint := screenB531900Rows15360_15424++screenB531900Rows15424_15488
theorem screenB531900Block15360_15488 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary15488 screenB531900Rows15360_15488 :=
  screenB531900Block15360_15424.append screenB531900Block15424_15488

def screenB531900Rows15488_15552 : List CellEndpoint := screenB531900Rows15488_15520++screenB531900Rows15520_15552
theorem screenB531900Block15488_15552 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15488 screenB531900Boundary15552 screenB531900Rows15488_15552 :=
  screenB531900Block15488_15520.append screenB531900Block15520_15552

def screenB531900Rows15552_15616 : List CellEndpoint := screenB531900Rows15552_15584++screenB531900Rows15584_15616
theorem screenB531900Block15552_15616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15552 screenB531900Boundary15616 screenB531900Rows15552_15616 :=
  screenB531900Block15552_15584.append screenB531900Block15584_15616

def screenB531900Rows15488_15616 : List CellEndpoint := screenB531900Rows15488_15552++screenB531900Rows15552_15616
theorem screenB531900Block15488_15616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15488 screenB531900Boundary15616 screenB531900Rows15488_15616 :=
  screenB531900Block15488_15552.append screenB531900Block15552_15616

def screenB531900Rows15360_15616 : List CellEndpoint := screenB531900Rows15360_15488++screenB531900Rows15488_15616
theorem screenB531900Block15360_15616 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary15616 screenB531900Rows15360_15616 :=
  screenB531900Block15360_15488.append screenB531900Block15488_15616

def screenB531900Rows15616_15680 : List CellEndpoint := screenB531900Rows15616_15648++screenB531900Rows15648_15680
theorem screenB531900Block15616_15680 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15616 screenB531900Boundary15680 screenB531900Rows15616_15680 :=
  screenB531900Block15616_15648.append screenB531900Block15648_15680

def screenB531900Rows15680_15744 : List CellEndpoint := screenB531900Rows15680_15712++screenB531900Rows15712_15744
theorem screenB531900Block15680_15744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15680 screenB531900Boundary15744 screenB531900Rows15680_15744 :=
  screenB531900Block15680_15712.append screenB531900Block15712_15744

def screenB531900Rows15616_15744 : List CellEndpoint := screenB531900Rows15616_15680++screenB531900Rows15680_15744
theorem screenB531900Block15616_15744 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15616 screenB531900Boundary15744 screenB531900Rows15616_15744 :=
  screenB531900Block15616_15680.append screenB531900Block15680_15744

def screenB531900Rows15744_15808 : List CellEndpoint := screenB531900Rows15744_15776++screenB531900Rows15776_15808
theorem screenB531900Block15744_15808 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15744 screenB531900Boundary15808 screenB531900Rows15744_15808 :=
  screenB531900Block15744_15776.append screenB531900Block15776_15808

def screenB531900Rows15808_15872 : List CellEndpoint := screenB531900Rows15808_15840++screenB531900Rows15840_15872
theorem screenB531900Block15808_15872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15808 screenB531900Boundary15872 screenB531900Rows15808_15872 :=
  screenB531900Block15808_15840.append screenB531900Block15840_15872

def screenB531900Rows15744_15872 : List CellEndpoint := screenB531900Rows15744_15808++screenB531900Rows15808_15872
theorem screenB531900Block15744_15872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15744 screenB531900Boundary15872 screenB531900Rows15744_15872 :=
  screenB531900Block15744_15808.append screenB531900Block15808_15872

def screenB531900Rows15616_15872 : List CellEndpoint := screenB531900Rows15616_15744++screenB531900Rows15744_15872
theorem screenB531900Block15616_15872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15616 screenB531900Boundary15872 screenB531900Rows15616_15872 :=
  screenB531900Block15616_15744.append screenB531900Block15744_15872

def screenB531900Rows15360_15872 : List CellEndpoint := screenB531900Rows15360_15616++screenB531900Rows15616_15872
theorem screenB531900Block15360_15872 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary15872 screenB531900Rows15360_15872 :=
  screenB531900Block15360_15616.append screenB531900Block15616_15872

def screenB531900Rows15872_15936 : List CellEndpoint := screenB531900Rows15872_15904++screenB531900Rows15904_15936
theorem screenB531900Block15872_15936 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15872 screenB531900Boundary15936 screenB531900Rows15872_15936 :=
  screenB531900Block15872_15904.append screenB531900Block15904_15936

def screenB531900Rows15936_16000 : List CellEndpoint := screenB531900Rows15936_15968++screenB531900Rows15968_16000
theorem screenB531900Block15936_16000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15936 screenB531900Boundary16000 screenB531900Rows15936_16000 :=
  screenB531900Block15936_15968.append screenB531900Block15968_16000

def screenB531900Rows15872_16000 : List CellEndpoint := screenB531900Rows15872_15936++screenB531900Rows15936_16000
theorem screenB531900Block15872_16000 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15872 screenB531900Boundary16000 screenB531900Rows15872_16000 :=
  screenB531900Block15872_15936.append screenB531900Block15936_16000

def screenB531900Rows16000_16064 : List CellEndpoint := screenB531900Rows16000_16032++screenB531900Rows16032_16064
theorem screenB531900Block16000_16064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16000 screenB531900Boundary16064 screenB531900Rows16000_16064 :=
  screenB531900Block16000_16032.append screenB531900Block16032_16064

def screenB531900Rows16064_16128 : List CellEndpoint := screenB531900Rows16064_16096++screenB531900Rows16096_16128
theorem screenB531900Block16064_16128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16064 screenB531900Boundary16128 screenB531900Rows16064_16128 :=
  screenB531900Block16064_16096.append screenB531900Block16096_16128

def screenB531900Rows16000_16128 : List CellEndpoint := screenB531900Rows16000_16064++screenB531900Rows16064_16128
theorem screenB531900Block16000_16128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16000 screenB531900Boundary16128 screenB531900Rows16000_16128 :=
  screenB531900Block16000_16064.append screenB531900Block16064_16128

def screenB531900Rows15872_16128 : List CellEndpoint := screenB531900Rows15872_16000++screenB531900Rows16000_16128
theorem screenB531900Block15872_16128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15872 screenB531900Boundary16128 screenB531900Rows15872_16128 :=
  screenB531900Block15872_16000.append screenB531900Block16000_16128

def screenB531900Rows16128_16192 : List CellEndpoint := screenB531900Rows16128_16160++screenB531900Rows16160_16192
theorem screenB531900Block16128_16192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16128 screenB531900Boundary16192 screenB531900Rows16128_16192 :=
  screenB531900Block16128_16160.append screenB531900Block16160_16192

def screenB531900Rows16192_16256 : List CellEndpoint := screenB531900Rows16192_16224++screenB531900Rows16224_16256
theorem screenB531900Block16192_16256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16192 screenB531900Boundary16256 screenB531900Rows16192_16256 :=
  screenB531900Block16192_16224.append screenB531900Block16224_16256

def screenB531900Rows16128_16256 : List CellEndpoint := screenB531900Rows16128_16192++screenB531900Rows16192_16256
theorem screenB531900Block16128_16256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16128 screenB531900Boundary16256 screenB531900Rows16128_16256 :=
  screenB531900Block16128_16192.append screenB531900Block16192_16256

def screenB531900Rows16256_16320 : List CellEndpoint := screenB531900Rows16256_16288++screenB531900Rows16288_16320
theorem screenB531900Block16256_16320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16256 screenB531900Boundary16320 screenB531900Rows16256_16320 :=
  screenB531900Block16256_16288.append screenB531900Block16288_16320

def screenB531900Rows16320_16384 : List CellEndpoint := screenB531900Rows16320_16352++screenB531900Rows16352_16384
theorem screenB531900Block16320_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16320 screenB531900Boundary16384 screenB531900Rows16320_16384 :=
  screenB531900Block16320_16352.append screenB531900Block16352_16384

def screenB531900Rows16256_16384 : List CellEndpoint := screenB531900Rows16256_16320++screenB531900Rows16320_16384
theorem screenB531900Block16256_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16256 screenB531900Boundary16384 screenB531900Rows16256_16384 :=
  screenB531900Block16256_16320.append screenB531900Block16320_16384

def screenB531900Rows16128_16384 : List CellEndpoint := screenB531900Rows16128_16256++screenB531900Rows16256_16384
theorem screenB531900Block16128_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary16128 screenB531900Boundary16384 screenB531900Rows16128_16384 :=
  screenB531900Block16128_16256.append screenB531900Block16256_16384

def screenB531900Rows15872_16384 : List CellEndpoint := screenB531900Rows15872_16128++screenB531900Rows16128_16384
theorem screenB531900Block15872_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15872 screenB531900Boundary16384 screenB531900Rows15872_16384 :=
  screenB531900Block15872_16128.append screenB531900Block16128_16384

def screenB531900Rows15360_16384 : List CellEndpoint := screenB531900Rows15360_15872++screenB531900Rows15872_16384
theorem screenB531900Block15360_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15360 screenB531900Boundary16384 screenB531900Rows15360_16384 :=
  screenB531900Block15360_15872.append screenB531900Block15872_16384

end V8.RealModel.ScreenGrid
