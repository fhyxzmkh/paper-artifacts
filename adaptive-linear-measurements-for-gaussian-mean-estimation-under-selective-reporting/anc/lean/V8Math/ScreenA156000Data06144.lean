import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows06144_06176 : List CellEndpoint := [
  ⟨3654944,3928066⟩,
  ⟨3654860,3927988⟩,
  ⟨3654776,3927910⟩,
  ⟨3654693,3927832⟩,
  ⟨3654609,3927753⟩,
  ⟨3654525,3927675⟩,
  ⟨3654442,3927597⟩,
  ⟨3654358,3927519⟩,
  ⟨3654274,3927440⟩,
  ⟨3654191,3927362⟩,
  ⟨3654107,3927284⟩,
  ⟨3654023,3927206⟩,
  ⟨3653940,3927128⟩,
  ⟨3653856,3927049⟩,
  ⟨3653773,3926971⟩,
  ⟨3653689,3926893⟩,
  ⟨3653605,3926815⟩,
  ⟨3653522,3926737⟩,
  ⟨3653438,3926659⟩,
  ⟨3653355,3926581⟩,
  ⟨3653271,3926503⟩,
  ⟨3653188,3926425⟩,
  ⟨3653104,3926346⟩,
  ⟨3653021,3926268⟩,
  ⟨3652937,3926190⟩,
  ⟨3652854,3926112⟩,
  ⟨3652770,3926034⟩,
  ⟨3652687,3925956⟩,
  ⟨3652604,3925878⟩,
  ⟨3652520,3925800⟩,
  ⟨3652437,3925722⟩,
  ⟨3652353,3925644⟩
]

theorem screenA156000Block06144_06176 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary06176 screenA156000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6144 screenA156000Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06176_06208 : List CellEndpoint := [
  ⟨3652270,3925566⟩,
  ⟨3652187,3925489⟩,
  ⟨3652103,3925411⟩,
  ⟨3652020,3925333⟩,
  ⟨3651937,3925255⟩,
  ⟨3651853,3925177⟩,
  ⟨3651770,3925099⟩,
  ⟨3651687,3925021⟩,
  ⟨3651603,3924943⟩,
  ⟨3651520,3924865⟩,
  ⟨3651437,3924788⟩,
  ⟨3651354,3924710⟩,
  ⟨3651270,3924632⟩,
  ⟨3651187,3924554⟩,
  ⟨3651104,3924476⟩,
  ⟨3651021,3924399⟩,
  ⟨3650937,3924321⟩,
  ⟨3650854,3924243⟩,
  ⟨3650771,3924165⟩,
  ⟨3650688,3924088⟩,
  ⟨3650605,3924010⟩,
  ⟨3650522,3923932⟩,
  ⟨3650439,3923854⟩,
  ⟨3650355,3923777⟩,
  ⟨3650272,3923699⟩,
  ⟨3650189,3923621⟩,
  ⟨3650106,3923544⟩,
  ⟨3650023,3923466⟩,
  ⟨3649940,3923388⟩,
  ⟨3649857,3923311⟩,
  ⟨3649774,3923233⟩,
  ⟨3649691,3923156⟩
]

theorem screenA156000Block06176_06208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06176 screenA156000Boundary06208 screenA156000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6176 screenA156000Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06208_06240 : List CellEndpoint := [
  ⟨3649608,3923078⟩,
  ⟨3649525,3923000⟩,
  ⟨3649442,3922923⟩,
  ⟨3649359,3922845⟩,
  ⟨3649276,3922768⟩,
  ⟨3649193,3922690⟩,
  ⟨3649110,3922613⟩,
  ⟨3649027,3922535⟩,
  ⟨3648944,3922458⟩,
  ⟨3648861,3922380⟩,
  ⟨3648778,3922303⟩,
  ⟨3648695,3922225⟩,
  ⟨3648612,3922148⟩,
  ⟨3648530,3922070⟩,
  ⟨3648447,3921993⟩,
  ⟨3648364,3921915⟩,
  ⟨3648281,3921838⟩,
  ⟨3648198,3921761⟩,
  ⟨3648115,3921683⟩,
  ⟨3648033,3921606⟩,
  ⟨3647950,3921528⟩,
  ⟨3647867,3921451⟩,
  ⟨3647784,3921374⟩,
  ⟨3647702,3921296⟩,
  ⟨3647619,3921219⟩,
  ⟨3647536,3921142⟩,
  ⟨3647453,3921065⟩,
  ⟨3647371,3920987⟩,
  ⟨3647288,3920910⟩,
  ⟨3647205,3920833⟩,
  ⟨3647123,3920755⟩,
  ⟨3647040,3920678⟩
]

theorem screenA156000Block06208_06240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06208 screenA156000Boundary06240 screenA156000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6208 screenA156000Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06240_06272 : List CellEndpoint := [
  ⟨3646957,3920601⟩,
  ⟨3646875,3920524⟩,
  ⟨3646792,3920446⟩,
  ⟨3646709,3920369⟩,
  ⟨3646627,3920292⟩,
  ⟨3646544,3920215⟩,
  ⟨3646462,3920138⟩,
  ⟨3646379,3920061⟩,
  ⟨3646297,3919983⟩,
  ⟨3646214,3919906⟩,
  ⟨3646131,3919829⟩,
  ⟨3646049,3919752⟩,
  ⟨3645966,3919675⟩,
  ⟨3645884,3919598⟩,
  ⟨3645801,3919521⟩,
  ⟨3645719,3919444⟩,
  ⟨3645636,3919367⟩,
  ⟨3645554,3919290⟩,
  ⟨3645472,3919213⟩,
  ⟨3645389,3919135⟩,
  ⟨3645307,3919058⟩,
  ⟨3645224,3918981⟩,
  ⟨3645142,3918904⟩,
  ⟨3645060,3918827⟩,
  ⟨3644977,3918750⟩,
  ⟨3644895,3918674⟩,
  ⟨3644812,3918597⟩,
  ⟨3644730,3918520⟩,
  ⟨3644648,3918443⟩,
  ⟨3644565,3918366⟩,
  ⟨3644483,3918289⟩,
  ⟨3644401,3918212⟩
]

theorem screenA156000Block06240_06272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06240 screenA156000Boundary06272 screenA156000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6240 screenA156000Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06272_06304 : List CellEndpoint := [
  ⟨3644319,3918135⟩,
  ⟨3644236,3918058⟩,
  ⟨3644154,3917981⟩,
  ⟨3644072,3917904⟩,
  ⟨3643990,3917828⟩,
  ⟨3643907,3917751⟩,
  ⟨3643825,3917674⟩,
  ⟨3643743,3917597⟩,
  ⟨3643661,3917520⟩,
  ⟨3643579,3917444⟩,
  ⟨3643496,3917367⟩,
  ⟨3643414,3917290⟩,
  ⟨3643332,3917213⟩,
  ⟨3643250,3917137⟩,
  ⟨3643168,3917060⟩,
  ⟨3643086,3916983⟩,
  ⟨3643004,3916906⟩,
  ⟨3642922,3916830⟩,
  ⟨3642839,3916753⟩,
  ⟨3642757,3916676⟩,
  ⟨3642675,3916600⟩,
  ⟨3642593,3916523⟩,
  ⟨3642511,3916446⟩,
  ⟨3642429,3916370⟩,
  ⟨3642347,3916293⟩,
  ⟨3642265,3916216⟩,
  ⟨3642183,3916140⟩,
  ⟨3642101,3916063⟩,
  ⟨3642019,3915987⟩,
  ⟨3641937,3915910⟩,
  ⟨3641855,3915834⟩,
  ⟨3641773,3915757⟩
]

theorem screenA156000Block06272_06304 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06272 screenA156000Boundary06304 screenA156000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6272 screenA156000Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06304_06336 : List CellEndpoint := [
  ⟨3641691,3915680⟩,
  ⟨3641609,3915604⟩,
  ⟨3641528,3915527⟩,
  ⟨3641446,3915451⟩,
  ⟨3641364,3915374⟩,
  ⟨3641282,3915298⟩,
  ⟨3641200,3915221⟩,
  ⟨3641118,3915145⟩,
  ⟨3641036,3915068⟩,
  ⟨3640954,3914992⟩,
  ⟨3640873,3914916⟩,
  ⟨3640791,3914839⟩,
  ⟨3640709,3914763⟩,
  ⟨3640627,3914686⟩,
  ⟨3640545,3914610⟩,
  ⟨3640464,3914534⟩,
  ⟨3640382,3914457⟩,
  ⟨3640300,3914381⟩,
  ⟨3640218,3914305⟩,
  ⟨3640137,3914228⟩,
  ⟨3640055,3914152⟩,
  ⟨3639973,3914076⟩,
  ⟨3639892,3913999⟩,
  ⟨3639810,3913923⟩,
  ⟨3639728,3913847⟩,
  ⟨3639647,3913770⟩,
  ⟨3639565,3913694⟩,
  ⟨3639483,3913618⟩,
  ⟨3639402,3913542⟩,
  ⟨3639320,3913465⟩,
  ⟨3639239,3913389⟩,
  ⟨3639157,3913313⟩
]

theorem screenA156000Block06304_06336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06304 screenA156000Boundary06336 screenA156000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6304 screenA156000Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06336_06368 : List CellEndpoint := [
  ⟨3639075,3913237⟩,
  ⟨3638994,3913161⟩,
  ⟨3638912,3913084⟩,
  ⟨3638831,3913008⟩,
  ⟨3638749,3912932⟩,
  ⟨3638668,3912856⟩,
  ⟨3638586,3912780⟩,
  ⟨3638505,3912704⟩,
  ⟨3638423,3912628⟩,
  ⟨3638342,3912552⟩,
  ⟨3638260,3912475⟩,
  ⟨3638179,3912399⟩,
  ⟨3638097,3912323⟩,
  ⟨3638016,3912247⟩,
  ⟨3637935,3912171⟩,
  ⟨3637853,3912095⟩,
  ⟨3637772,3912019⟩,
  ⟨3637690,3911943⟩,
  ⟨3637609,3911867⟩,
  ⟨3637528,3911791⟩,
  ⟨3637446,3911715⟩,
  ⟨3637365,3911639⟩,
  ⟨3637284,3911563⟩,
  ⟨3637202,3911487⟩,
  ⟨3637121,3911411⟩,
  ⟨3637040,3911335⟩,
  ⟨3636958,3911259⟩,
  ⟨3636877,3911184⟩,
  ⟨3636796,3911108⟩,
  ⟨3636715,3911032⟩,
  ⟨3636633,3910956⟩,
  ⟨3636552,3910880⟩
]

theorem screenA156000Block06336_06368 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06336 screenA156000Boundary06368 screenA156000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6336 screenA156000Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06368_06400 : List CellEndpoint := [
  ⟨3636471,3910804⟩,
  ⟨3636390,3910728⟩,
  ⟨3636308,3910652⟩,
  ⟨3636227,3910577⟩,
  ⟨3636146,3910501⟩,
  ⟨3636065,3910425⟩,
  ⟨3635984,3910349⟩,
  ⟨3635903,3910273⟩,
  ⟨3635822,3910198⟩,
  ⟨3635740,3910122⟩,
  ⟨3635659,3910046⟩,
  ⟨3635578,3909970⟩,
  ⟨3635497,3909895⟩,
  ⟨3635416,3909819⟩,
  ⟨3635335,3909743⟩,
  ⟨3635254,3909668⟩,
  ⟨3635173,3909592⟩,
  ⟨3635092,3909516⟩,
  ⟨3635011,3909441⟩,
  ⟨3634930,3909365⟩,
  ⟨3634849,3909289⟩,
  ⟨3634768,3909214⟩,
  ⟨3634687,3909138⟩,
  ⟨3634606,3909062⟩,
  ⟨3634525,3908987⟩,
  ⟨3634444,3908911⟩,
  ⟨3634363,3908836⟩,
  ⟨3634282,3908760⟩,
  ⟨3634201,3908684⟩,
  ⟨3634120,3908609⟩,
  ⟨3634039,3908533⟩,
  ⟨3633958,3908458⟩
]

theorem screenA156000Block06368_06400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06368 screenA156000Boundary06400 screenA156000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6368 screenA156000Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06400_06432 : List CellEndpoint := [
  ⟨3633877,3908382⟩,
  ⟨3633797,3908307⟩,
  ⟨3633716,3908231⟩,
  ⟨3633635,3908156⟩,
  ⟨3633554,3908080⟩,
  ⟨3633473,3908005⟩,
  ⟨3633392,3907929⟩,
  ⟨3633312,3907854⟩,
  ⟨3633231,3907779⟩,
  ⟨3633150,3907703⟩,
  ⟨3633069,3907628⟩,
  ⟨3632989,3907552⟩,
  ⟨3632908,3907477⟩,
  ⟨3632827,3907402⟩,
  ⟨3632746,3907326⟩,
  ⟨3632666,3907251⟩,
  ⟨3632585,3907175⟩,
  ⟨3632504,3907100⟩,
  ⟨3632423,3907025⟩,
  ⟨3632343,3906949⟩,
  ⟨3632262,3906874⟩,
  ⟨3632181,3906799⟩,
  ⟨3632101,3906724⟩,
  ⟨3632020,3906648⟩,
  ⟨3631940,3906573⟩,
  ⟨3631859,3906498⟩,
  ⟨3631778,3906423⟩,
  ⟨3631698,3906347⟩,
  ⟨3631617,3906272⟩,
  ⟨3631537,3906197⟩,
  ⟨3631456,3906122⟩,
  ⟨3631376,3906046⟩
]

theorem screenA156000Block06400_06432 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06400 screenA156000Boundary06432 screenA156000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6400 screenA156000Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06432_06464 : List CellEndpoint := [
  ⟨3631295,3905971⟩,
  ⟨3631215,3905896⟩,
  ⟨3631134,3905821⟩,
  ⟨3631054,3905746⟩,
  ⟨3630973,3905671⟩,
  ⟨3630893,3905596⟩,
  ⟨3630812,3905520⟩,
  ⟨3630732,3905445⟩,
  ⟨3630651,3905370⟩,
  ⟨3630571,3905295⟩,
  ⟨3630490,3905220⟩,
  ⟨3630410,3905145⟩,
  ⟨3630330,3905070⟩,
  ⟨3630249,3904995⟩,
  ⟨3630169,3904920⟩,
  ⟨3630088,3904845⟩,
  ⟨3630008,3904770⟩,
  ⟨3629928,3904695⟩,
  ⟨3629847,3904620⟩,
  ⟨3629767,3904545⟩,
  ⟨3629687,3904470⟩,
  ⟨3629606,3904395⟩,
  ⟨3629526,3904320⟩,
  ⟨3629446,3904245⟩,
  ⟨3629365,3904170⟩,
  ⟨3629285,3904095⟩,
  ⟨3629205,3904020⟩,
  ⟨3629125,3903945⟩,
  ⟨3629045,3903870⟩,
  ⟨3628964,3903795⟩,
  ⟨3628884,3903721⟩,
  ⟨3628804,3903646⟩
]

theorem screenA156000Block06432_06464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06432 screenA156000Boundary06464 screenA156000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6432 screenA156000Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06464_06496 : List CellEndpoint := [
  ⟨3628724,3903571⟩,
  ⟨3628644,3903496⟩,
  ⟨3628563,3903421⟩,
  ⟨3628483,3903346⟩,
  ⟨3628403,3903272⟩,
  ⟨3628323,3903197⟩,
  ⟨3628243,3903122⟩,
  ⟨3628163,3903047⟩,
  ⟨3628083,3902972⟩,
  ⟨3628002,3902898⟩,
  ⟨3627922,3902823⟩,
  ⟨3627842,3902748⟩,
  ⟨3627762,3902673⟩,
  ⟨3627682,3902599⟩,
  ⟨3627602,3902524⟩,
  ⟨3627522,3902449⟩,
  ⟨3627442,3902375⟩,
  ⟨3627362,3902300⟩,
  ⟨3627282,3902225⟩,
  ⟨3627202,3902151⟩,
  ⟨3627122,3902076⟩,
  ⟨3627042,3902001⟩,
  ⟨3626962,3901927⟩,
  ⟨3626882,3901852⟩,
  ⟨3626802,3901777⟩,
  ⟨3626722,3901703⟩,
  ⟨3626642,3901628⟩,
  ⟨3626563,3901554⟩,
  ⟨3626483,3901479⟩,
  ⟨3626403,3901405⟩,
  ⟨3626323,3901330⟩,
  ⟨3626243,3901255⟩
]

theorem screenA156000Block06464_06496 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06464 screenA156000Boundary06496 screenA156000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6464 screenA156000Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06496_06528 : List CellEndpoint := [
  ⟨3626163,3901181⟩,
  ⟨3626083,3901106⟩,
  ⟨3626003,3901032⟩,
  ⟨3625924,3900957⟩,
  ⟨3625844,3900883⟩,
  ⟨3625764,3900808⟩,
  ⟨3625684,3900734⟩,
  ⟨3625604,3900660⟩,
  ⟨3625525,3900585⟩,
  ⟨3625445,3900511⟩,
  ⟨3625365,3900436⟩,
  ⟨3625285,3900362⟩,
  ⟨3625206,3900287⟩,
  ⟨3625126,3900213⟩,
  ⟨3625046,3900139⟩,
  ⟨3624967,3900064⟩,
  ⟨3624887,3899990⟩,
  ⟨3624807,3899916⟩,
  ⟨3624727,3899841⟩,
  ⟨3624648,3899767⟩,
  ⟨3624568,3899693⟩,
  ⟨3624489,3899618⟩,
  ⟨3624409,3899544⟩,
  ⟨3624329,3899470⟩,
  ⟨3624250,3899395⟩,
  ⟨3624170,3899321⟩,
  ⟨3624090,3899247⟩,
  ⟨3624011,3899173⟩,
  ⟨3623931,3899098⟩,
  ⟨3623852,3899024⟩,
  ⟨3623772,3898950⟩,
  ⟨3623693,3898876⟩
]

theorem screenA156000Block06496_06528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06496 screenA156000Boundary06528 screenA156000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6496 screenA156000Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06528_06560 : List CellEndpoint := [
  ⟨3623613,3898801⟩,
  ⟨3623534,3898727⟩,
  ⟨3623454,3898653⟩,
  ⟨3623375,3898579⟩,
  ⟨3623295,3898505⟩,
  ⟨3623216,3898431⟩,
  ⟨3623136,3898356⟩,
  ⟨3623057,3898282⟩,
  ⟨3622977,3898208⟩,
  ⟨3622898,3898134⟩,
  ⟨3622819,3898060⟩,
  ⟨3622739,3897986⟩,
  ⟨3622660,3897912⟩,
  ⟨3622580,3897838⟩,
  ⟨3622501,3897764⟩,
  ⟨3622422,3897690⟩,
  ⟨3622342,3897616⟩,
  ⟨3622263,3897542⟩,
  ⟨3622184,3897468⟩,
  ⟨3622104,3897394⟩,
  ⟨3622025,3897320⟩,
  ⟨3621946,3897246⟩,
  ⟨3621866,3897172⟩,
  ⟨3621787,3897098⟩,
  ⟨3621708,3897024⟩,
  ⟨3621629,3896950⟩,
  ⟨3621549,3896876⟩,
  ⟨3621470,3896802⟩,
  ⟨3621391,3896728⟩,
  ⟨3621312,3896654⟩,
  ⟨3621232,3896580⟩,
  ⟨3621153,3896506⟩
]

theorem screenA156000Block06528_06560 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06528 screenA156000Boundary06560 screenA156000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6528 screenA156000Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06560_06592 : List CellEndpoint := [
  ⟨3621074,3896432⟩,
  ⟨3620995,3896358⟩,
  ⟨3620916,3896285⟩,
  ⟨3620837,3896211⟩,
  ⟨3620757,3896137⟩,
  ⟨3620678,3896063⟩,
  ⟨3620599,3895989⟩,
  ⟨3620520,3895915⟩,
  ⟨3620441,3895842⟩,
  ⟨3620362,3895768⟩,
  ⟨3620283,3895694⟩,
  ⟨3620204,3895620⟩,
  ⟨3620125,3895547⟩,
  ⟨3620046,3895473⟩,
  ⟨3619967,3895399⟩,
  ⟨3619887,3895325⟩,
  ⟨3619808,3895252⟩,
  ⟨3619729,3895178⟩,
  ⟨3619650,3895104⟩,
  ⟨3619571,3895031⟩,
  ⟨3619492,3894957⟩,
  ⟨3619413,3894883⟩,
  ⟨3619335,3894810⟩,
  ⟨3619256,3894736⟩,
  ⟨3619177,3894662⟩,
  ⟨3619098,3894589⟩,
  ⟨3619019,3894515⟩,
  ⟨3618940,3894441⟩,
  ⟨3618861,3894368⟩,
  ⟨3618782,3894294⟩,
  ⟨3618703,3894221⟩,
  ⟨3618624,3894147⟩
]

theorem screenA156000Block06560_06592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06560 screenA156000Boundary06592 screenA156000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6560 screenA156000Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06592_06624 : List CellEndpoint := [
  ⟨3618545,3894073⟩,
  ⟨3618467,3894000⟩,
  ⟨3618388,3893926⟩,
  ⟨3618309,3893853⟩,
  ⟨3618230,3893779⟩,
  ⟨3618151,3893706⟩,
  ⟨3618072,3893632⟩,
  ⟨3617994,3893559⟩,
  ⟨3617915,3893485⟩,
  ⟨3617836,3893412⟩,
  ⟨3617757,3893338⟩,
  ⟨3617679,3893265⟩,
  ⟨3617600,3893192⟩,
  ⟨3617521,3893118⟩,
  ⟨3617442,3893045⟩,
  ⟨3617364,3892971⟩,
  ⟨3617285,3892898⟩,
  ⟨3617206,3892824⟩,
  ⟨3617128,3892751⟩,
  ⟨3617049,3892678⟩,
  ⟨3616970,3892604⟩,
  ⟨3616892,3892531⟩,
  ⟨3616813,3892458⟩,
  ⟨3616734,3892384⟩,
  ⟨3616656,3892311⟩,
  ⟨3616577,3892238⟩,
  ⟨3616499,3892164⟩,
  ⟨3616420,3892091⟩,
  ⟨3616341,3892018⟩,
  ⟨3616263,3891945⟩,
  ⟨3616184,3891871⟩,
  ⟨3616106,3891798⟩
]

theorem screenA156000Block06592_06624 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06592 screenA156000Boundary06624 screenA156000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6592 screenA156000Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06624_06656 : List CellEndpoint := [
  ⟨3616027,3891725⟩,
  ⟨3615949,3891652⟩,
  ⟨3615870,3891578⟩,
  ⟨3615792,3891505⟩,
  ⟨3615713,3891432⟩,
  ⟨3615635,3891359⟩,
  ⟨3615556,3891285⟩,
  ⟨3615478,3891212⟩,
  ⟨3615399,3891139⟩,
  ⟨3615321,3891066⟩,
  ⟨3615242,3890993⟩,
  ⟨3615164,3890920⟩,
  ⟨3615085,3890847⟩,
  ⟨3615007,3890773⟩,
  ⟨3614929,3890700⟩,
  ⟨3614850,3890627⟩,
  ⟨3614772,3890554⟩,
  ⟨3614693,3890481⟩,
  ⟨3614615,3890408⟩,
  ⟨3614537,3890335⟩,
  ⟨3614458,3890262⟩,
  ⟨3614380,3890189⟩,
  ⟨3614302,3890116⟩,
  ⟨3614224,3890043⟩,
  ⟨3614145,3889970⟩,
  ⟨3614067,3889897⟩,
  ⟨3613989,3889824⟩,
  ⟨3613910,3889751⟩,
  ⟨3613832,3889678⟩,
  ⟨3613754,3889605⟩,
  ⟨3613676,3889532⟩,
  ⟨3613597,3889459⟩
]

theorem screenA156000Block06624_06656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06624 screenA156000Boundary06656 screenA156000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6624 screenA156000Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06144_06208 : List CellEndpoint := screenA156000Rows06144_06176++screenA156000Rows06176_06208
theorem screenA156000Block06144_06208 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary06208 screenA156000Rows06144_06208 :=
  screenA156000Block06144_06176.append screenA156000Block06176_06208

def screenA156000Rows06208_06272 : List CellEndpoint := screenA156000Rows06208_06240++screenA156000Rows06240_06272
theorem screenA156000Block06208_06272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06208 screenA156000Boundary06272 screenA156000Rows06208_06272 :=
  screenA156000Block06208_06240.append screenA156000Block06240_06272

def screenA156000Rows06144_06272 : List CellEndpoint := screenA156000Rows06144_06208++screenA156000Rows06208_06272
theorem screenA156000Block06144_06272 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary06272 screenA156000Rows06144_06272 :=
  screenA156000Block06144_06208.append screenA156000Block06208_06272

def screenA156000Rows06272_06336 : List CellEndpoint := screenA156000Rows06272_06304++screenA156000Rows06304_06336
theorem screenA156000Block06272_06336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06272 screenA156000Boundary06336 screenA156000Rows06272_06336 :=
  screenA156000Block06272_06304.append screenA156000Block06304_06336

def screenA156000Rows06336_06400 : List CellEndpoint := screenA156000Rows06336_06368++screenA156000Rows06368_06400
theorem screenA156000Block06336_06400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06336 screenA156000Boundary06400 screenA156000Rows06336_06400 :=
  screenA156000Block06336_06368.append screenA156000Block06368_06400

def screenA156000Rows06272_06400 : List CellEndpoint := screenA156000Rows06272_06336++screenA156000Rows06336_06400
theorem screenA156000Block06272_06400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06272 screenA156000Boundary06400 screenA156000Rows06272_06400 :=
  screenA156000Block06272_06336.append screenA156000Block06336_06400

def screenA156000Rows06144_06400 : List CellEndpoint := screenA156000Rows06144_06272++screenA156000Rows06272_06400
theorem screenA156000Block06144_06400 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary06400 screenA156000Rows06144_06400 :=
  screenA156000Block06144_06272.append screenA156000Block06272_06400

def screenA156000Rows06400_06464 : List CellEndpoint := screenA156000Rows06400_06432++screenA156000Rows06432_06464
theorem screenA156000Block06400_06464 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06400 screenA156000Boundary06464 screenA156000Rows06400_06464 :=
  screenA156000Block06400_06432.append screenA156000Block06432_06464

def screenA156000Rows06464_06528 : List CellEndpoint := screenA156000Rows06464_06496++screenA156000Rows06496_06528
theorem screenA156000Block06464_06528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06464 screenA156000Boundary06528 screenA156000Rows06464_06528 :=
  screenA156000Block06464_06496.append screenA156000Block06496_06528

def screenA156000Rows06400_06528 : List CellEndpoint := screenA156000Rows06400_06464++screenA156000Rows06464_06528
theorem screenA156000Block06400_06528 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06400 screenA156000Boundary06528 screenA156000Rows06400_06528 :=
  screenA156000Block06400_06464.append screenA156000Block06464_06528

def screenA156000Rows06528_06592 : List CellEndpoint := screenA156000Rows06528_06560++screenA156000Rows06560_06592
theorem screenA156000Block06528_06592 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06528 screenA156000Boundary06592 screenA156000Rows06528_06592 :=
  screenA156000Block06528_06560.append screenA156000Block06560_06592

def screenA156000Rows06592_06656 : List CellEndpoint := screenA156000Rows06592_06624++screenA156000Rows06624_06656
theorem screenA156000Block06592_06656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06592 screenA156000Boundary06656 screenA156000Rows06592_06656 :=
  screenA156000Block06592_06624.append screenA156000Block06624_06656

def screenA156000Rows06528_06656 : List CellEndpoint := screenA156000Rows06528_06592++screenA156000Rows06592_06656
theorem screenA156000Block06528_06656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06528 screenA156000Boundary06656 screenA156000Rows06528_06656 :=
  screenA156000Block06528_06592.append screenA156000Block06592_06656

def screenA156000Rows06400_06656 : List CellEndpoint := screenA156000Rows06400_06528++screenA156000Rows06528_06656
theorem screenA156000Block06400_06656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06400 screenA156000Boundary06656 screenA156000Rows06400_06656 :=
  screenA156000Block06400_06528.append screenA156000Block06528_06656

def screenA156000Rows06144_06656 : List CellEndpoint := screenA156000Rows06144_06400++screenA156000Rows06400_06656
theorem screenA156000Block06144_06656 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary06656 screenA156000Rows06144_06656 :=
  screenA156000Block06144_06400.append screenA156000Block06400_06656

end V8.RealModel.ScreenGrid
