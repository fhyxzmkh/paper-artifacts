import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows02560_02592 : List CellEndpoint := [
  ⟨3976661,4230879⟩,
  ⟨3976475,4230704⟩,
  ⟨3976290,4230528⟩,
  ⟨3976104,4230353⟩,
  ⟨3975918,4230177⟩,
  ⟨3975733,4230002⟩,
  ⟨3975547,4229826⟩,
  ⟨3975362,4229651⟩,
  ⟨3975177,4229476⟩,
  ⟨3974992,4229301⟩,
  ⟨3974806,4229125⟩,
  ⟨3974621,4228950⟩,
  ⟨3974436,4228775⟩,
  ⟨3974251,4228600⟩,
  ⟨3974066,4228426⟩,
  ⟨3973881,4228251⟩,
  ⟨3973697,4228076⟩,
  ⟨3973512,4227901⟩,
  ⟨3973327,4227727⟩,
  ⟨3973143,4227552⟩,
  ⟨3972958,4227378⟩,
  ⟨3972774,4227203⟩,
  ⟨3972589,4227029⟩,
  ⟨3972405,4226854⟩,
  ⟨3972221,4226680⟩,
  ⟨3972036,4226506⟩,
  ⟨3971852,4226332⟩,
  ⟨3971668,4226158⟩,
  ⟨3971484,4225984⟩,
  ⟨3971300,4225810⟩,
  ⟨3971116,4225636⟩,
  ⟨3970932,4225462⟩
]

theorem screenA102700Block02560_02592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02560 screenA102700Boundary02592 screenA102700Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2560 screenA102700Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02592_02624 : List CellEndpoint := [
  ⟨3970749,4225288⟩,
  ⟨3970565,4225114⟩,
  ⟨3970381,4224941⟩,
  ⟨3970198,4224767⟩,
  ⟨3970014,4224594⟩,
  ⟨3969831,4224420⟩,
  ⟨3969647,4224247⟩,
  ⟨3969464,4224073⟩,
  ⟨3969281,4223900⟩,
  ⟨3969097,4223727⟩,
  ⟨3968914,4223554⟩,
  ⟨3968731,4223381⟩,
  ⟨3968548,4223207⟩,
  ⟨3968365,4223034⟩,
  ⟨3968182,4222862⟩,
  ⟨3967999,4222689⟩,
  ⟨3967817,4222516⟩,
  ⟨3967634,4222343⟩,
  ⟨3967451,4222170⟩,
  ⟨3967269,4221998⟩,
  ⟨3967086,4221825⟩,
  ⟨3966904,4221653⟩,
  ⟨3966721,4221480⟩,
  ⟨3966539,4221308⟩,
  ⟨3966357,4221135⟩,
  ⟨3966175,4220963⟩,
  ⟨3965992,4220791⟩,
  ⟨3965810,4220619⟩,
  ⟨3965628,4220447⟩,
  ⟨3965446,4220275⟩,
  ⟨3965264,4220103⟩,
  ⟨3965083,4219931⟩
]

theorem screenA102700Block02592_02624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02592 screenA102700Boundary02624 screenA102700Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2592 screenA102700Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02624_02656 : List CellEndpoint := [
  ⟨3964901,4219759⟩,
  ⟨3964719,4219587⟩,
  ⟨3964537,4219415⟩,
  ⟨3964356,4219244⟩,
  ⟨3964174,4219072⟩,
  ⟨3963993,4218900⟩,
  ⟨3963811,4218729⟩,
  ⟨3963630,4218557⟩,
  ⟨3963449,4218386⟩,
  ⟨3963268,4218215⟩,
  ⟨3963086,4218043⟩,
  ⟨3962905,4217872⟩,
  ⟨3962724,4217701⟩,
  ⟨3962543,4217530⟩,
  ⟨3962362,4217359⟩,
  ⟨3962182,4217188⟩,
  ⟨3962001,4217017⟩,
  ⟨3961820,4216846⟩,
  ⟨3961639,4216675⟩,
  ⟨3961459,4216504⟩,
  ⟨3961278,4216334⟩,
  ⟨3961098,4216163⟩,
  ⟨3960917,4215993⟩,
  ⟨3960737,4215822⟩,
  ⟨3960557,4215652⟩,
  ⟨3960376,4215481⟩,
  ⟨3960196,4215311⟩,
  ⟨3960016,4215141⟩,
  ⟨3959836,4214970⟩,
  ⟨3959656,4214800⟩,
  ⟨3959476,4214630⟩,
  ⟨3959296,4214460⟩
]

theorem screenA102700Block02624_02656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02624 screenA102700Boundary02656 screenA102700Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2624 screenA102700Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02656_02688 : List CellEndpoint := [
  ⟨3959116,4214290⟩,
  ⟨3958937,4214120⟩,
  ⟨3958757,4213950⟩,
  ⟨3958577,4213780⟩,
  ⟨3958398,4213611⟩,
  ⟨3958218,4213441⟩,
  ⟨3958039,4213271⟩,
  ⟨3957859,4213102⟩,
  ⟨3957680,4212932⟩,
  ⟨3957501,4212763⟩,
  ⟨3957321,4212593⟩,
  ⟨3957142,4212424⟩,
  ⟨3956963,4212255⟩,
  ⟨3956784,4212085⟩,
  ⟨3956605,4211916⟩,
  ⟨3956426,4211747⟩,
  ⟨3956247,4211578⟩,
  ⟨3956068,4211409⟩,
  ⟨3955890,4211240⟩,
  ⟨3955711,4211071⟩,
  ⟨3955532,4210902⟩,
  ⟨3955354,4210733⟩,
  ⟨3955175,4210565⟩,
  ⟨3954997,4210396⟩,
  ⟨3954818,4210227⟩,
  ⟨3954640,4210059⟩,
  ⟨3954462,4209890⟩,
  ⟨3954284,4209722⟩,
  ⟨3954106,4209553⟩,
  ⟨3953927,4209385⟩,
  ⟨3953749,4209217⟩,
  ⟨3953571,4209049⟩
]

theorem screenA102700Block02656_02688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02656 screenA102700Boundary02688 screenA102700Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2656 screenA102700Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02688_02720 : List CellEndpoint := [
  ⟨3953394,4208880⟩,
  ⟨3953216,4208712⟩,
  ⟨3953038,4208544⟩,
  ⟨3952860,4208376⟩,
  ⟨3952682,4208208⟩,
  ⟨3952505,4208040⟩,
  ⟨3952327,4207872⟩,
  ⟨3952150,4207705⟩,
  ⟨3951972,4207537⟩,
  ⟨3951795,4207369⟩,
  ⟨3951618,4207202⟩,
  ⟨3951440,4207034⟩,
  ⟨3951263,4206867⟩,
  ⟨3951086,4206699⟩,
  ⟨3950909,4206532⟩,
  ⟨3950732,4206365⟩,
  ⟨3950555,4206197⟩,
  ⟨3950378,4206030⟩,
  ⟨3950201,4205863⟩,
  ⟨3950024,4205696⟩,
  ⟨3949848,4205529⟩,
  ⟨3949671,4205362⟩,
  ⟨3949494,4205195⟩,
  ⟨3949318,4205028⟩,
  ⟨3949141,4204861⟩,
  ⟨3948965,4204694⟩,
  ⟨3948788,4204528⟩,
  ⟨3948612,4204361⟩,
  ⟨3948436,4204194⟩,
  ⟨3948259,4204028⟩,
  ⟨3948083,4203861⟩,
  ⟨3947907,4203695⟩
]

theorem screenA102700Block02688_02720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02688 screenA102700Boundary02720 screenA102700Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2688 screenA102700Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02720_02752 : List CellEndpoint := [
  ⟨3947731,4203528⟩,
  ⟨3947555,4203362⟩,
  ⟨3947379,4203196⟩,
  ⟨3947203,4203030⟩,
  ⟨3947027,4202863⟩,
  ⟨3946852,4202697⟩,
  ⟨3946676,4202531⟩,
  ⟨3946500,4202365⟩,
  ⟨3946325,4202199⟩,
  ⟨3946149,4202033⟩,
  ⟨3945974,4201868⟩,
  ⟨3945798,4201702⟩,
  ⟨3945623,4201536⟩,
  ⟨3945448,4201370⟩,
  ⟨3945272,4201205⟩,
  ⟨3945097,4201039⟩,
  ⟨3944922,4200874⟩,
  ⟨3944747,4200708⟩,
  ⟨3944572,4200543⟩,
  ⟨3944397,4200378⟩,
  ⟨3944222,4200212⟩,
  ⟨3944047,4200047⟩,
  ⟨3943872,4199882⟩,
  ⟨3943698,4199717⟩,
  ⟨3943523,4199552⟩,
  ⟨3943348,4199387⟩,
  ⟨3943174,4199222⟩,
  ⟨3942999,4199057⟩,
  ⟨3942825,4198892⟩,
  ⟨3942651,4198727⟩,
  ⟨3942476,4198562⟩,
  ⟨3942302,4198398⟩
]

theorem screenA102700Block02720_02752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02720 screenA102700Boundary02752 screenA102700Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2720 screenA102700Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02752_02784 : List CellEndpoint := [
  ⟨3942128,4198233⟩,
  ⟨3941954,4198069⟩,
  ⟨3941779,4197904⟩,
  ⟨3941605,4197740⟩,
  ⟨3941431,4197575⟩,
  ⟨3941257,4197411⟩,
  ⟨3941084,4197246⟩,
  ⟨3940910,4197082⟩,
  ⟨3940736,4196918⟩,
  ⟨3940562,4196754⟩,
  ⟨3940389,4196590⟩,
  ⟨3940215,4196426⟩,
  ⟨3940041,4196262⟩,
  ⟨3939868,4196098⟩,
  ⟨3939694,4195934⟩,
  ⟨3939521,4195770⟩,
  ⟨3939348,4195606⟩,
  ⟨3939174,4195442⟩,
  ⟨3939001,4195279⟩,
  ⟨3938828,4195115⟩,
  ⟨3938655,4194952⟩,
  ⟨3938482,4194788⟩,
  ⟨3938309,4194625⟩,
  ⟨3938136,4194461⟩,
  ⟨3937963,4194298⟩,
  ⟨3937790,4194135⟩,
  ⟨3937617,4193971⟩,
  ⟨3937445,4193808⟩,
  ⟨3937272,4193645⟩,
  ⟨3937099,4193482⟩,
  ⟨3936927,4193319⟩,
  ⟨3936754,4193156⟩
]

theorem screenA102700Block02752_02784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02752 screenA102700Boundary02784 screenA102700Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2752 screenA102700Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02784_02816 : List CellEndpoint := [
  ⟨3936582,4192993⟩,
  ⟨3936410,4192830⟩,
  ⟨3936237,4192667⟩,
  ⟨3936065,4192504⟩,
  ⟨3935893,4192342⟩,
  ⟨3935721,4192179⟩,
  ⟨3935548,4192016⟩,
  ⟨3935376,4191854⟩,
  ⟨3935204,4191691⟩,
  ⟨3935032,4191529⟩,
  ⟨3934861,4191367⟩,
  ⟨3934689,4191204⟩,
  ⟨3934517,4191042⟩,
  ⟨3934345,4190880⟩,
  ⟨3934174,4190717⟩,
  ⟨3934002,4190555⟩,
  ⟨3933830,4190393⟩,
  ⟨3933659,4190231⟩,
  ⟨3933487,4190069⟩,
  ⟨3933316,4189907⟩,
  ⟨3933145,4189745⟩,
  ⟨3932973,4189584⟩,
  ⟨3932802,4189422⟩,
  ⟨3932631,4189260⟩,
  ⟨3932460,4189098⟩,
  ⟨3932289,4188937⟩,
  ⟨3932118,4188775⟩,
  ⟨3931947,4188614⟩,
  ⟨3931776,4188452⟩,
  ⟨3931605,4188291⟩,
  ⟨3931434,4188129⟩,
  ⟨3931263,4187968⟩
]

theorem screenA102700Block02784_02816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02784 screenA102700Boundary02816 screenA102700Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2784 screenA102700Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02816_02848 : List CellEndpoint := [
  ⟨3931093,4187807⟩,
  ⟨3930922,4187646⟩,
  ⟨3930751,4187484⟩,
  ⟨3930581,4187323⟩,
  ⟨3930410,4187162⟩,
  ⟨3930240,4187001⟩,
  ⟨3930070,4186840⟩,
  ⟨3929899,4186679⟩,
  ⟨3929729,4186519⟩,
  ⟨3929559,4186358⟩,
  ⟨3929389,4186197⟩,
  ⟨3929219,4186036⟩,
  ⟨3929048,4185876⟩,
  ⟨3928878,4185715⟩,
  ⟨3928709,4185555⟩,
  ⟨3928539,4185394⟩,
  ⟨3928369,4185234⟩,
  ⟨3928199,4185073⟩,
  ⟨3928029,4184913⟩,
  ⟨3927860,4184753⟩,
  ⟨3927690,4184592⟩,
  ⟨3927520,4184432⟩,
  ⟨3927351,4184272⟩,
  ⟨3927181,4184112⟩,
  ⟨3927012,4183952⟩,
  ⟨3926843,4183792⟩,
  ⟨3926673,4183632⟩,
  ⟨3926504,4183472⟩,
  ⟨3926335,4183312⟩,
  ⟨3926166,4183153⟩,
  ⟨3925997,4182993⟩,
  ⟨3925828,4182833⟩
]

theorem screenA102700Block02816_02848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02816 screenA102700Boundary02848 screenA102700Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2816 screenA102700Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02848_02880 : List CellEndpoint := [
  ⟨3925659,4182674⟩,
  ⟨3925490,4182514⟩,
  ⟨3925321,4182355⟩,
  ⟨3925152,4182195⟩,
  ⟨3924983,4182036⟩,
  ⟨3924814,4181876⟩,
  ⟨3924646,4181717⟩,
  ⟨3924477,4181558⟩,
  ⟨3924309,4181398⟩,
  ⟨3924140,4181239⟩,
  ⟨3923972,4181080⟩,
  ⟨3923803,4180921⟩,
  ⟨3923635,4180762⟩,
  ⟨3923467,4180603⟩,
  ⟨3923298,4180444⟩,
  ⟨3923130,4180285⟩,
  ⟨3922962,4180126⟩,
  ⟨3922794,4179968⟩,
  ⟨3922626,4179809⟩,
  ⟨3922458,4179650⟩,
  ⟨3922290,4179492⟩,
  ⟨3922122,4179333⟩,
  ⟨3921954,4179175⟩,
  ⟨3921786,4179016⟩,
  ⟨3921619,4178858⟩,
  ⟨3921451,4178699⟩,
  ⟨3921283,4178541⟩,
  ⟨3921116,4178383⟩,
  ⟨3920948,4178224⟩,
  ⟨3920781,4178066⟩,
  ⟨3920613,4177908⟩,
  ⟨3920446,4177750⟩
]

theorem screenA102700Block02848_02880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02848 screenA102700Boundary02880 screenA102700Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2848 screenA102700Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02880_02912 : List CellEndpoint := [
  ⟨3920279,4177592⟩,
  ⟨3920111,4177434⟩,
  ⟨3919944,4177276⟩,
  ⟨3919777,4177118⟩,
  ⟨3919610,4176960⟩,
  ⟨3919443,4176803⟩,
  ⟨3919276,4176645⟩,
  ⟨3919109,4176487⟩,
  ⟨3918942,4176330⟩,
  ⟨3918775,4176172⟩,
  ⟨3918608,4176015⟩,
  ⟨3918441,4175857⟩,
  ⟨3918275,4175700⟩,
  ⟨3918108,4175542⟩,
  ⟨3917941,4175385⟩,
  ⟨3917775,4175228⟩,
  ⟨3917608,4175070⟩,
  ⟨3917442,4174913⟩,
  ⟨3917276,4174756⟩,
  ⟨3917109,4174599⟩,
  ⟨3916943,4174442⟩,
  ⟨3916777,4174285⟩,
  ⟨3916611,4174128⟩,
  ⟨3916444,4173971⟩,
  ⟨3916278,4173814⟩,
  ⟨3916112,4173657⟩,
  ⟨3915946,4173501⟩,
  ⟨3915780,4173344⟩,
  ⟨3915614,4173187⟩,
  ⟨3915449,4173031⟩,
  ⟨3915283,4172874⟩,
  ⟨3915117,4172718⟩
]

theorem screenA102700Block02880_02912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02880 screenA102700Boundary02912 screenA102700Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2880 screenA102700Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02912_02944 : List CellEndpoint := [
  ⟨3914951,4172561⟩,
  ⟨3914786,4172405⟩,
  ⟨3914620,4172248⟩,
  ⟨3914455,4172092⟩,
  ⟨3914289,4171936⟩,
  ⟨3914124,4171780⟩,
  ⟨3913958,4171623⟩,
  ⟨3913793,4171467⟩,
  ⟨3913628,4171311⟩,
  ⟨3913462,4171155⟩,
  ⟨3913297,4170999⟩,
  ⟨3913132,4170843⟩,
  ⟨3912967,4170687⟩,
  ⟨3912802,4170532⟩,
  ⟨3912637,4170376⟩,
  ⟨3912472,4170220⟩,
  ⟨3912307,4170064⟩,
  ⟨3912142,4169909⟩,
  ⟨3911978,4169753⟩,
  ⟨3911813,4169598⟩,
  ⟨3911648,4169442⟩,
  ⟨3911484,4169287⟩,
  ⟨3911319,4169131⟩,
  ⟨3911155,4168976⟩,
  ⟨3910990,4168821⟩,
  ⟨3910826,4168665⟩,
  ⟨3910661,4168510⟩,
  ⟨3910497,4168355⟩,
  ⟨3910333,4168200⟩,
  ⟨3910168,4168045⟩,
  ⟨3910004,4167890⟩,
  ⟨3909840,4167735⟩
]

theorem screenA102700Block02912_02944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02912 screenA102700Boundary02944 screenA102700Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2912 screenA102700Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02944_02976 : List CellEndpoint := [
  ⟨3909676,4167580⟩,
  ⟨3909512,4167425⟩,
  ⟨3909348,4167270⟩,
  ⟨3909184,4167115⟩,
  ⟨3909020,4166961⟩,
  ⟨3908856,4166806⟩,
  ⟨3908693,4166651⟩,
  ⟨3908529,4166497⟩,
  ⟨3908365,4166342⟩,
  ⟨3908201,4166188⟩,
  ⟨3908038,4166033⟩,
  ⟨3907874,4165879⟩,
  ⟨3907711,4165724⟩,
  ⟨3907547,4165570⟩,
  ⟨3907384,4165416⟩,
  ⟨3907221,4165262⟩,
  ⟨3907057,4165107⟩,
  ⟨3906894,4164953⟩,
  ⟨3906731,4164799⟩,
  ⟨3906568,4164645⟩,
  ⟨3906405,4164491⟩,
  ⟨3906242,4164337⟩,
  ⟨3906079,4164183⟩,
  ⟨3905916,4164029⟩,
  ⟨3905753,4163876⟩,
  ⟨3905590,4163722⟩,
  ⟨3905427,4163568⟩,
  ⟨3905264,4163415⟩,
  ⟨3905102,4163261⟩,
  ⟨3904939,4163107⟩,
  ⟨3904776,4162954⟩,
  ⟨3904614,4162800⟩
]

theorem screenA102700Block02944_02976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02944 screenA102700Boundary02976 screenA102700Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2944 screenA102700Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02976_03008 : List CellEndpoint := [
  ⟨3904451,4162647⟩,
  ⟨3904289,4162494⟩,
  ⟨3904126,4162340⟩,
  ⟨3903964,4162187⟩,
  ⟨3903802,4162034⟩,
  ⟨3903639,4161881⟩,
  ⟨3903477,4161727⟩,
  ⟨3903315,4161574⟩,
  ⟨3903153,4161421⟩,
  ⟨3902991,4161268⟩,
  ⟨3902829,4161115⟩,
  ⟨3902667,4160962⟩,
  ⟨3902505,4160809⟩,
  ⟨3902343,4160657⟩,
  ⟨3902181,4160504⟩,
  ⟨3902019,4160351⟩,
  ⟨3901858,4160198⟩,
  ⟨3901696,4160046⟩,
  ⟨3901534,4159893⟩,
  ⟨3901373,4159741⟩,
  ⟨3901211,4159588⟩,
  ⟨3901050,4159436⟩,
  ⟨3900888,4159283⟩,
  ⟨3900727,4159131⟩,
  ⟨3900565,4158979⟩,
  ⟨3900404,4158826⟩,
  ⟨3900243,4158674⟩,
  ⟨3900082,4158522⟩,
  ⟨3899920,4158370⟩,
  ⟨3899759,4158218⟩,
  ⟨3899598,4158066⟩,
  ⟨3899437,4157914⟩
]

theorem screenA102700Block02976_03008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02976 screenA102700Boundary03008 screenA102700Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 2976 screenA102700Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03008_03040 : List CellEndpoint := [
  ⟨3899276,4157762⟩,
  ⟨3899115,4157610⟩,
  ⟨3898954,4157458⟩,
  ⟨3898794,4157306⟩,
  ⟨3898633,4157154⟩,
  ⟨3898472,4157003⟩,
  ⟨3898311,4156851⟩,
  ⟨3898151,4156699⟩,
  ⟨3897990,4156548⟩,
  ⟨3897830,4156396⟩,
  ⟨3897669,4156245⟩,
  ⟨3897509,4156093⟩,
  ⟨3897348,4155942⟩,
  ⟨3897188,4155790⟩,
  ⟨3897028,4155639⟩,
  ⟨3896867,4155488⟩,
  ⟨3896707,4155337⟩,
  ⟨3896547,4155185⟩,
  ⟨3896387,4155034⟩,
  ⟨3896227,4154883⟩,
  ⟨3896067,4154732⟩,
  ⟨3895907,4154581⟩,
  ⟨3895747,4154430⟩,
  ⟨3895587,4154279⟩,
  ⟨3895427,4154128⟩,
  ⟨3895267,4153977⟩,
  ⟨3895107,4153827⟩,
  ⟨3894948,4153676⟩,
  ⟨3894788,4153525⟩,
  ⟨3894628,4153375⟩,
  ⟨3894469,4153224⟩,
  ⟨3894309,4153073⟩
]

theorem screenA102700Block03008_03040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03008 screenA102700Boundary03040 screenA102700Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3008 screenA102700Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03040_03072 : List CellEndpoint := [
  ⟨3894150,4152923⟩,
  ⟨3893990,4152772⟩,
  ⟨3893831,4152622⟩,
  ⟨3893672,4152472⟩,
  ⟨3893512,4152321⟩,
  ⟨3893353,4152171⟩,
  ⟨3893194,4152021⟩,
  ⟨3893035,4151871⟩,
  ⟨3892876,4151720⟩,
  ⟨3892717,4151570⟩,
  ⟨3892558,4151420⟩,
  ⟨3892399,4151270⟩,
  ⟨3892240,4151120⟩,
  ⟨3892081,4150970⟩,
  ⟨3891922,4150820⟩,
  ⟨3891763,4150671⟩,
  ⟨3891605,4150521⟩,
  ⟨3891446,4150371⟩,
  ⟨3891287,4150221⟩,
  ⟨3891129,4150072⟩,
  ⟨3890970,4149922⟩,
  ⟨3890812,4149772⟩,
  ⟨3890653,4149623⟩,
  ⟨3890495,4149473⟩,
  ⟨3890336,4149324⟩,
  ⟨3890178,4149174⟩,
  ⟨3890020,4149025⟩,
  ⟨3889862,4148876⟩,
  ⟨3889703,4148726⟩,
  ⟨3889545,4148577⟩,
  ⟨3889387,4148428⟩,
  ⟨3889229,4148279⟩
]

theorem screenA102700Block03040_03072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03040 screenA102700Boundary03072 screenA102700Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3040 screenA102700Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows02560_02624 : List CellEndpoint := screenA102700Rows02560_02592++screenA102700Rows02592_02624
theorem screenA102700Block02560_02624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02560 screenA102700Boundary02624 screenA102700Rows02560_02624 :=
  screenA102700Block02560_02592.append screenA102700Block02592_02624

def screenA102700Rows02624_02688 : List CellEndpoint := screenA102700Rows02624_02656++screenA102700Rows02656_02688
theorem screenA102700Block02624_02688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02624 screenA102700Boundary02688 screenA102700Rows02624_02688 :=
  screenA102700Block02624_02656.append screenA102700Block02656_02688

def screenA102700Rows02560_02688 : List CellEndpoint := screenA102700Rows02560_02624++screenA102700Rows02624_02688
theorem screenA102700Block02560_02688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02560 screenA102700Boundary02688 screenA102700Rows02560_02688 :=
  screenA102700Block02560_02624.append screenA102700Block02624_02688

def screenA102700Rows02688_02752 : List CellEndpoint := screenA102700Rows02688_02720++screenA102700Rows02720_02752
theorem screenA102700Block02688_02752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02688 screenA102700Boundary02752 screenA102700Rows02688_02752 :=
  screenA102700Block02688_02720.append screenA102700Block02720_02752

def screenA102700Rows02752_02816 : List CellEndpoint := screenA102700Rows02752_02784++screenA102700Rows02784_02816
theorem screenA102700Block02752_02816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02752 screenA102700Boundary02816 screenA102700Rows02752_02816 :=
  screenA102700Block02752_02784.append screenA102700Block02784_02816

def screenA102700Rows02688_02816 : List CellEndpoint := screenA102700Rows02688_02752++screenA102700Rows02752_02816
theorem screenA102700Block02688_02816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02688 screenA102700Boundary02816 screenA102700Rows02688_02816 :=
  screenA102700Block02688_02752.append screenA102700Block02752_02816

def screenA102700Rows02560_02816 : List CellEndpoint := screenA102700Rows02560_02688++screenA102700Rows02688_02816
theorem screenA102700Block02560_02816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02560 screenA102700Boundary02816 screenA102700Rows02560_02816 :=
  screenA102700Block02560_02688.append screenA102700Block02688_02816

def screenA102700Rows02816_02880 : List CellEndpoint := screenA102700Rows02816_02848++screenA102700Rows02848_02880
theorem screenA102700Block02816_02880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02816 screenA102700Boundary02880 screenA102700Rows02816_02880 :=
  screenA102700Block02816_02848.append screenA102700Block02848_02880

def screenA102700Rows02880_02944 : List CellEndpoint := screenA102700Rows02880_02912++screenA102700Rows02912_02944
theorem screenA102700Block02880_02944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02880 screenA102700Boundary02944 screenA102700Rows02880_02944 :=
  screenA102700Block02880_02912.append screenA102700Block02912_02944

def screenA102700Rows02816_02944 : List CellEndpoint := screenA102700Rows02816_02880++screenA102700Rows02880_02944
theorem screenA102700Block02816_02944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02816 screenA102700Boundary02944 screenA102700Rows02816_02944 :=
  screenA102700Block02816_02880.append screenA102700Block02880_02944

def screenA102700Rows02944_03008 : List CellEndpoint := screenA102700Rows02944_02976++screenA102700Rows02976_03008
theorem screenA102700Block02944_03008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02944 screenA102700Boundary03008 screenA102700Rows02944_03008 :=
  screenA102700Block02944_02976.append screenA102700Block02976_03008

def screenA102700Rows03008_03072 : List CellEndpoint := screenA102700Rows03008_03040++screenA102700Rows03040_03072
theorem screenA102700Block03008_03072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03008 screenA102700Boundary03072 screenA102700Rows03008_03072 :=
  screenA102700Block03008_03040.append screenA102700Block03040_03072

def screenA102700Rows02944_03072 : List CellEndpoint := screenA102700Rows02944_03008++screenA102700Rows03008_03072
theorem screenA102700Block02944_03072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02944 screenA102700Boundary03072 screenA102700Rows02944_03072 :=
  screenA102700Block02944_03008.append screenA102700Block03008_03072

def screenA102700Rows02816_03072 : List CellEndpoint := screenA102700Rows02816_02944++screenA102700Rows02944_03072
theorem screenA102700Block02816_03072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02816 screenA102700Boundary03072 screenA102700Rows02816_03072 :=
  screenA102700Block02816_02944.append screenA102700Block02944_03072

def screenA102700Rows02560_03072 : List CellEndpoint := screenA102700Rows02560_02816++screenA102700Rows02816_03072
theorem screenA102700Block02560_03072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary02560 screenA102700Boundary03072 screenA102700Rows02560_03072 :=
  screenA102700Block02560_02816.append screenA102700Block02816_03072

end V8.RealModel.ScreenGrid
