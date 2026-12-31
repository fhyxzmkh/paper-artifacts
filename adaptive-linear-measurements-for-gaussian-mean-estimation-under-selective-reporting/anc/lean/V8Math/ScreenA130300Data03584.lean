import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows03584_03616 : List CellEndpoint := [
  ⟨3875947,4135732⟩,
  ⟨3875811,4135604⟩,
  ⟨3875676,4135476⟩,
  ⟨3875540,4135348⟩,
  ⟨3875404,4135220⟩,
  ⟨3875268,4135092⟩,
  ⟨3875133,4134964⟩,
  ⟨3874997,4134836⟩,
  ⟨3874862,4134708⟩,
  ⟨3874726,4134580⟩,
  ⟨3874591,4134452⟩,
  ⟨3874455,4134325⟩,
  ⟨3874320,4134197⟩,
  ⟨3874184,4134069⟩,
  ⟨3874049,4133941⟩,
  ⟨3873914,4133814⟩,
  ⟨3873778,4133686⟩,
  ⟨3873643,4133559⟩,
  ⟨3873508,4133431⟩,
  ⟨3873372,4133303⟩,
  ⟨3873237,4133176⟩,
  ⟨3873102,4133048⟩,
  ⟨3872967,4132921⟩,
  ⟨3872832,4132794⟩,
  ⟨3872697,4132666⟩,
  ⟨3872562,4132539⟩,
  ⟨3872427,4132412⟩,
  ⟨3872292,4132284⟩,
  ⟨3872157,4132157⟩,
  ⟨3872022,4132030⟩,
  ⟨3871887,4131903⟩,
  ⟨3871752,4131775⟩
]

theorem screenA130300Block03584_03616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03584 screenA130300Boundary03616 screenA130300Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3584 screenA130300Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03616_03648 : List CellEndpoint := [
  ⟨3871618,4131648⟩,
  ⟨3871483,4131521⟩,
  ⟨3871348,4131394⟩,
  ⟨3871214,4131267⟩,
  ⟨3871079,4131140⟩,
  ⟨3870944,4131013⟩,
  ⟨3870810,4130886⟩,
  ⟨3870675,4130759⟩,
  ⟨3870541,4130632⟩,
  ⟨3870406,4130506⟩,
  ⟨3870272,4130379⟩,
  ⟨3870137,4130252⟩,
  ⟨3870003,4130125⟩,
  ⟨3869869,4129999⟩,
  ⟨3869734,4129872⟩,
  ⟨3869600,4129745⟩,
  ⟨3869466,4129619⟩,
  ⟨3869331,4129492⟩,
  ⟨3869197,4129365⟩,
  ⟨3869063,4129239⟩,
  ⟨3868929,4129112⟩,
  ⟨3868795,4128986⟩,
  ⟨3868661,4128859⟩,
  ⟨3868527,4128733⟩,
  ⟨3868393,4128607⟩,
  ⟨3868259,4128480⟩,
  ⟨3868125,4128354⟩,
  ⟨3867991,4128228⟩,
  ⟨3867857,4128102⟩,
  ⟨3867723,4127975⟩,
  ⟨3867589,4127849⟩,
  ⟨3867456,4127723⟩
]

theorem screenA130300Block03616_03648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03616 screenA130300Boundary03648 screenA130300Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3616 screenA130300Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03648_03680 : List CellEndpoint := [
  ⟨3867322,4127597⟩,
  ⟨3867188,4127471⟩,
  ⟨3867055,4127345⟩,
  ⟨3866921,4127219⟩,
  ⟨3866787,4127093⟩,
  ⟨3866654,4126967⟩,
  ⟨3866520,4126841⟩,
  ⟨3866387,4126715⟩,
  ⟨3866253,4126589⟩,
  ⟨3866120,4126463⟩,
  ⟨3865986,4126337⟩,
  ⟨3865853,4126211⟩,
  ⟨3865720,4126086⟩,
  ⟨3865586,4125960⟩,
  ⟨3865453,4125834⟩,
  ⟨3865320,4125709⟩,
  ⟨3865187,4125583⟩,
  ⟨3865053,4125457⟩,
  ⟨3864920,4125332⟩,
  ⟨3864787,4125206⟩,
  ⟨3864654,4125081⟩,
  ⟨3864521,4124955⟩,
  ⟨3864388,4124830⟩,
  ⟨3864255,4124704⟩,
  ⟨3864122,4124579⟩,
  ⟨3863989,4124454⟩,
  ⟨3863856,4124328⟩,
  ⟨3863723,4124203⟩,
  ⟨3863591,4124078⟩,
  ⟨3863458,4123953⟩,
  ⟨3863325,4123827⟩,
  ⟨3863192,4123702⟩
]

theorem screenA130300Block03648_03680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03648 screenA130300Boundary03680 screenA130300Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3648 screenA130300Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03680_03712 : List CellEndpoint := [
  ⟨3863060,4123577⟩,
  ⟨3862927,4123452⟩,
  ⟨3862794,4123327⟩,
  ⟨3862662,4123202⟩,
  ⟨3862529,4123077⟩,
  ⟨3862396,4122952⟩,
  ⟨3862264,4122827⟩,
  ⟨3862132,4122702⟩,
  ⟨3861999,4122577⟩,
  ⟨3861867,4122452⟩,
  ⟨3861734,4122327⟩,
  ⟨3861602,4122203⟩,
  ⟨3861470,4122078⟩,
  ⟨3861337,4121953⟩,
  ⟨3861205,4121828⟩,
  ⟨3861073,4121704⟩,
  ⟨3860941,4121579⟩,
  ⟨3860808,4121454⟩,
  ⟨3860676,4121330⟩,
  ⟨3860544,4121205⟩,
  ⟨3860412,4121081⟩,
  ⟨3860280,4120956⟩,
  ⟨3860148,4120832⟩,
  ⟨3860016,4120707⟩,
  ⟨3859884,4120583⟩,
  ⟨3859752,4120459⟩,
  ⟨3859620,4120334⟩,
  ⟨3859489,4120210⟩,
  ⟨3859357,4120086⟩,
  ⟨3859225,4119961⟩,
  ⟨3859093,4119837⟩,
  ⟨3858961,4119713⟩
]

theorem screenA130300Block03680_03712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03680 screenA130300Boundary03712 screenA130300Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3680 screenA130300Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03712_03744 : List CellEndpoint := [
  ⟨3858830,4119589⟩,
  ⟨3858698,4119465⟩,
  ⟨3858566,4119341⟩,
  ⟨3858435,4119216⟩,
  ⟨3858303,4119092⟩,
  ⟨3858172,4118968⟩,
  ⟨3858040,4118844⟩,
  ⟨3857909,4118720⟩,
  ⟨3857777,4118596⟩,
  ⟨3857646,4118473⟩,
  ⟨3857515,4118349⟩,
  ⟨3857383,4118225⟩,
  ⟨3857252,4118101⟩,
  ⟨3857121,4117977⟩,
  ⟨3856989,4117854⟩,
  ⟨3856858,4117730⟩,
  ⟨3856727,4117606⟩,
  ⟨3856596,4117482⟩,
  ⟨3856465,4117359⟩,
  ⟨3856334,4117235⟩,
  ⟨3856203,4117112⟩,
  ⟨3856072,4116988⟩,
  ⟨3855941,4116865⟩,
  ⟨3855810,4116741⟩,
  ⟨3855679,4116618⟩,
  ⟨3855548,4116494⟩,
  ⟨3855417,4116371⟩,
  ⟨3855286,4116248⟩,
  ⟨3855155,4116124⟩,
  ⟨3855024,4116001⟩,
  ⟨3854894,4115878⟩,
  ⟨3854763,4115754⟩
]

theorem screenA130300Block03712_03744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03712 screenA130300Boundary03744 screenA130300Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3712 screenA130300Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03744_03776 : List CellEndpoint := [
  ⟨3854632,4115631⟩,
  ⟨3854502,4115508⟩,
  ⟨3854371,4115385⟩,
  ⟨3854240,4115262⟩,
  ⟨3854110,4115139⟩,
  ⟨3853979,4115016⟩,
  ⟨3853849,4114892⟩,
  ⟨3853718,4114769⟩,
  ⟨3853588,4114647⟩,
  ⟨3853457,4114524⟩,
  ⟨3853327,4114401⟩,
  ⟨3853197,4114278⟩,
  ⟨3853066,4114155⟩,
  ⟨3852936,4114032⟩,
  ⟨3852806,4113909⟩,
  ⟨3852675,4113786⟩,
  ⟨3852545,4113664⟩,
  ⟨3852415,4113541⟩,
  ⟨3852285,4113418⟩,
  ⟨3852155,4113296⟩,
  ⟨3852025,4113173⟩,
  ⟨3851895,4113050⟩,
  ⟨3851765,4112928⟩,
  ⟨3851635,4112805⟩,
  ⟨3851505,4112683⟩,
  ⟨3851375,4112560⟩,
  ⟨3851245,4112438⟩,
  ⟨3851115,4112315⟩,
  ⟨3850985,4112193⟩,
  ⟨3850855,4112071⟩,
  ⟨3850726,4111948⟩,
  ⟨3850596,4111826⟩
]

theorem screenA130300Block03744_03776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03744 screenA130300Boundary03776 screenA130300Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3744 screenA130300Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03776_03808 : List CellEndpoint := [
  ⟨3850466,4111704⟩,
  ⟨3850337,4111582⟩,
  ⟨3850207,4111459⟩,
  ⟨3850077,4111337⟩,
  ⟨3849948,4111215⟩,
  ⟨3849818,4111093⟩,
  ⟨3849689,4110971⟩,
  ⟨3849559,4110849⟩,
  ⟨3849430,4110727⟩,
  ⟨3849300,4110605⟩,
  ⟨3849171,4110483⟩,
  ⟨3849041,4110361⟩,
  ⟨3848912,4110239⟩,
  ⟨3848783,4110117⟩,
  ⟨3848653,4109995⟩,
  ⟨3848524,4109873⟩,
  ⟨3848395,4109751⟩,
  ⟨3848266,4109630⟩,
  ⟨3848137,4109508⟩,
  ⟨3848007,4109386⟩,
  ⟨3847878,4109264⟩,
  ⟨3847749,4109143⟩,
  ⟨3847620,4109021⟩,
  ⟨3847491,4108899⟩,
  ⟨3847362,4108778⟩,
  ⟨3847233,4108656⟩,
  ⟨3847104,4108535⟩,
  ⟨3846975,4108413⟩,
  ⟨3846847,4108292⟩,
  ⟨3846718,4108170⟩,
  ⟨3846589,4108049⟩,
  ⟨3846460,4107928⟩
]

theorem screenA130300Block03776_03808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03776 screenA130300Boundary03808 screenA130300Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3776 screenA130300Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03808_03840 : List CellEndpoint := [
  ⟨3846331,4107806⟩,
  ⟨3846203,4107685⟩,
  ⟨3846074,4107564⟩,
  ⟨3845945,4107442⟩,
  ⟨3845817,4107321⟩,
  ⟨3845688,4107200⟩,
  ⟨3845560,4107079⟩,
  ⟨3845431,4106958⟩,
  ⟨3845302,4106836⟩,
  ⟨3845174,4106715⟩,
  ⟨3845046,4106594⟩,
  ⟨3844917,4106473⟩,
  ⟨3844789,4106352⟩,
  ⟨3844660,4106231⟩,
  ⟨3844532,4106110⟩,
  ⟨3844404,4105989⟩,
  ⟨3844275,4105869⟩,
  ⟨3844147,4105748⟩,
  ⟨3844019,4105627⟩,
  ⟨3843891,4105506⟩,
  ⟨3843763,4105385⟩,
  ⟨3843635,4105264⟩,
  ⟨3843506,4105144⟩,
  ⟨3843378,4105023⟩,
  ⟨3843250,4104902⟩,
  ⟨3843122,4104782⟩,
  ⟨3842994,4104661⟩,
  ⟨3842866,4104541⟩,
  ⟨3842739,4104420⟩,
  ⟨3842611,4104299⟩,
  ⟨3842483,4104179⟩,
  ⟨3842355,4104058⟩
]

theorem screenA130300Block03808_03840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03808 screenA130300Boundary03840 screenA130300Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3808 screenA130300Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03840_03872 : List CellEndpoint := [
  ⟨3842227,4103938⟩,
  ⟨3842099,4103818⟩,
  ⟨3841972,4103697⟩,
  ⟨3841844,4103577⟩,
  ⟨3841716,4103457⟩,
  ⟨3841589,4103336⟩,
  ⟨3841461,4103216⟩,
  ⟨3841333,4103096⟩,
  ⟨3841206,4102975⟩,
  ⟨3841078,4102855⟩,
  ⟨3840951,4102735⟩,
  ⟨3840823,4102615⟩,
  ⟨3840696,4102495⟩,
  ⟨3840568,4102375⟩,
  ⟨3840441,4102255⟩,
  ⟨3840314,4102135⟩,
  ⟨3840186,4102015⟩,
  ⟨3840059,4101895⟩,
  ⟨3839932,4101775⟩,
  ⟨3839805,4101655⟩,
  ⟨3839677,4101535⟩,
  ⟨3839550,4101415⟩,
  ⟨3839423,4101295⟩,
  ⟨3839296,4101176⟩,
  ⟨3839169,4101056⟩,
  ⟨3839042,4100936⟩,
  ⟨3838915,4100816⟩,
  ⟨3838788,4100697⟩,
  ⟨3838661,4100577⟩,
  ⟨3838534,4100457⟩,
  ⟨3838407,4100338⟩,
  ⟨3838280,4100218⟩
]

theorem screenA130300Block03840_03872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03840 screenA130300Boundary03872 screenA130300Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3840 screenA130300Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03872_03904 : List CellEndpoint := [
  ⟨3838153,4100099⟩,
  ⟨3838026,4099979⟩,
  ⟨3837899,4099860⟩,
  ⟨3837773,4099740⟩,
  ⟨3837646,4099621⟩,
  ⟨3837519,4099501⟩,
  ⟨3837392,4099382⟩,
  ⟨3837266,4099263⟩,
  ⟨3837139,4099143⟩,
  ⟨3837013,4099024⟩,
  ⟨3836886,4098905⟩,
  ⟨3836759,4098785⟩,
  ⟨3836633,4098666⟩,
  ⟨3836506,4098547⟩,
  ⟨3836380,4098428⟩,
  ⟨3836254,4098309⟩,
  ⟨3836127,4098190⟩,
  ⟨3836001,4098070⟩,
  ⟨3835874,4097951⟩,
  ⟨3835748,4097832⟩,
  ⟨3835622,4097713⟩,
  ⟨3835496,4097594⟩,
  ⟨3835369,4097476⟩,
  ⟨3835243,4097357⟩,
  ⟨3835117,4097238⟩,
  ⟨3834991,4097119⟩,
  ⟨3834865,4097000⟩,
  ⟨3834739,4096881⟩,
  ⟨3834613,4096762⟩,
  ⟨3834487,4096644⟩,
  ⟨3834361,4096525⟩,
  ⟨3834235,4096406⟩
]

theorem screenA130300Block03872_03904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03872 screenA130300Boundary03904 screenA130300Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3872 screenA130300Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03904_03936 : List CellEndpoint := [
  ⟨3834109,4096288⟩,
  ⟨3833983,4096169⟩,
  ⟨3833857,4096050⟩,
  ⟨3833731,4095932⟩,
  ⟨3833605,4095813⟩,
  ⟨3833479,4095695⟩,
  ⟨3833354,4095576⟩,
  ⟨3833228,4095458⟩,
  ⟨3833102,4095339⟩,
  ⟨3832976,4095221⟩,
  ⟨3832851,4095102⟩,
  ⟨3832725,4094984⟩,
  ⟨3832599,4094866⟩,
  ⟨3832474,4094747⟩,
  ⟨3832348,4094629⟩,
  ⟨3832223,4094511⟩,
  ⟨3832097,4094393⟩,
  ⟨3831972,4094274⟩,
  ⟨3831846,4094156⟩,
  ⟨3831721,4094038⟩,
  ⟨3831596,4093920⟩,
  ⟨3831470,4093802⟩,
  ⟨3831345,4093684⟩,
  ⟨3831220,4093566⟩,
  ⟨3831094,4093448⟩,
  ⟨3830969,4093330⟩,
  ⟨3830844,4093212⟩,
  ⟨3830719,4093094⟩,
  ⟨3830594,4092976⟩,
  ⟨3830469,4092858⟩,
  ⟨3830343,4092740⟩,
  ⟨3830218,4092622⟩
]

theorem screenA130300Block03904_03936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03904 screenA130300Boundary03936 screenA130300Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3904 screenA130300Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03936_03968 : List CellEndpoint := [
  ⟨3830093,4092504⟩,
  ⟨3829968,4092387⟩,
  ⟨3829843,4092269⟩,
  ⟨3829718,4092151⟩,
  ⟨3829593,4092034⟩,
  ⟨3829469,4091916⟩,
  ⟨3829344,4091798⟩,
  ⟨3829219,4091681⟩,
  ⟨3829094,4091563⟩,
  ⟨3828969,4091445⟩,
  ⟨3828845,4091328⟩,
  ⟨3828720,4091210⟩,
  ⟨3828595,4091093⟩,
  ⟨3828470,4090975⟩,
  ⟨3828346,4090858⟩,
  ⟨3828221,4090741⟩,
  ⟨3828097,4090623⟩,
  ⟨3827972,4090506⟩,
  ⟨3827847,4090389⟩,
  ⟨3827723,4090271⟩,
  ⟨3827598,4090154⟩,
  ⟨3827474,4090037⟩,
  ⟨3827350,4089920⟩,
  ⟨3827225,4089802⟩,
  ⟨3827101,4089685⟩,
  ⟨3826976,4089568⟩,
  ⟨3826852,4089451⟩,
  ⟨3826728,4089334⟩,
  ⟨3826604,4089217⟩,
  ⟨3826479,4089100⟩,
  ⟨3826355,4088983⟩,
  ⟨3826231,4088866⟩
]

theorem screenA130300Block03936_03968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03936 screenA130300Boundary03968 screenA130300Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3936 screenA130300Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03968_04000 : List CellEndpoint := [
  ⟨3826107,4088749⟩,
  ⟨3825983,4088632⟩,
  ⟨3825859,4088515⟩,
  ⟨3825735,4088398⟩,
  ⟨3825611,4088281⟩,
  ⟨3825487,4088165⟩,
  ⟨3825363,4088048⟩,
  ⟨3825239,4087931⟩,
  ⟨3825115,4087814⟩,
  ⟨3824991,4087698⟩,
  ⟨3824867,4087581⟩,
  ⟨3824743,4087464⟩,
  ⟨3824619,4087348⟩,
  ⟨3824495,4087231⟩,
  ⟨3824372,4087114⟩,
  ⟨3824248,4086998⟩,
  ⟨3824124,4086881⟩,
  ⟨3824001,4086765⟩,
  ⟨3823877,4086648⟩,
  ⟨3823753,4086532⟩,
  ⟨3823630,4086415⟩,
  ⟨3823506,4086299⟩,
  ⟨3823383,4086183⟩,
  ⟨3823259,4086066⟩,
  ⟨3823136,4085950⟩,
  ⟨3823012,4085834⟩,
  ⟨3822889,4085717⟩,
  ⟨3822765,4085601⟩,
  ⟨3822642,4085485⟩,
  ⟨3822519,4085369⟩,
  ⟨3822395,4085253⟩,
  ⟨3822272,4085136⟩
]

theorem screenA130300Block03968_04000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03968 screenA130300Boundary04000 screenA130300Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 3968 screenA130300Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04000_04032 : List CellEndpoint := [
  ⟨3822149,4085020⟩,
  ⟨3822025,4084904⟩,
  ⟨3821902,4084788⟩,
  ⟨3821779,4084672⟩,
  ⟨3821656,4084556⟩,
  ⟨3821533,4084440⟩,
  ⟨3821410,4084324⟩,
  ⟨3821286,4084208⟩,
  ⟨3821163,4084092⟩,
  ⟨3821040,4083977⟩,
  ⟨3820917,4083861⟩,
  ⟨3820794,4083745⟩,
  ⟨3820672,4083629⟩,
  ⟨3820549,4083513⟩,
  ⟨3820426,4083398⟩,
  ⟨3820303,4083282⟩,
  ⟨3820180,4083166⟩,
  ⟨3820057,4083050⟩,
  ⟨3819934,4082935⟩,
  ⟨3819812,4082819⟩,
  ⟨3819689,4082704⟩,
  ⟨3819566,4082588⟩,
  ⟨3819444,4082472⟩,
  ⟨3819321,4082357⟩,
  ⟨3819198,4082241⟩,
  ⟨3819076,4082126⟩,
  ⟨3818953,4082011⟩,
  ⟨3818831,4081895⟩,
  ⟨3818708,4081780⟩,
  ⟨3818586,4081664⟩,
  ⟨3818463,4081549⟩,
  ⟨3818341,4081434⟩
]

theorem screenA130300Block04000_04032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04000 screenA130300Boundary04032 screenA130300Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4000 screenA130300Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04032_04064 : List CellEndpoint := [
  ⟨3818218,4081319⟩,
  ⟨3818096,4081203⟩,
  ⟨3817974,4081088⟩,
  ⟨3817851,4080973⟩,
  ⟨3817729,4080858⟩,
  ⟨3817607,4080742⟩,
  ⟨3817484,4080627⟩,
  ⟨3817362,4080512⟩,
  ⟨3817240,4080397⟩,
  ⟨3817118,4080282⟩,
  ⟨3816996,4080167⟩,
  ⟨3816874,4080052⟩,
  ⟨3816751,4079937⟩,
  ⟨3816629,4079822⟩,
  ⟨3816507,4079707⟩,
  ⟨3816385,4079592⟩,
  ⟨3816263,4079477⟩,
  ⟨3816141,4079363⟩,
  ⟨3816020,4079248⟩,
  ⟨3815898,4079133⟩,
  ⟨3815776,4079018⟩,
  ⟨3815654,4078903⟩,
  ⟨3815532,4078789⟩,
  ⟨3815410,4078674⟩,
  ⟨3815289,4078559⟩,
  ⟨3815167,4078445⟩,
  ⟨3815045,4078330⟩,
  ⟨3814923,4078215⟩,
  ⟨3814802,4078101⟩,
  ⟨3814680,4077986⟩,
  ⟨3814559,4077872⟩,
  ⟨3814437,4077757⟩
]

theorem screenA130300Block04032_04064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04032 screenA130300Boundary04064 screenA130300Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4032 screenA130300Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04064_04096 : List CellEndpoint := [
  ⟨3814315,4077643⟩,
  ⟨3814194,4077528⟩,
  ⟨3814072,4077414⟩,
  ⟨3813951,4077300⟩,
  ⟨3813829,4077185⟩,
  ⟨3813708,4077071⟩,
  ⟨3813587,4076957⟩,
  ⟨3813465,4076842⟩,
  ⟨3813344,4076728⟩,
  ⟨3813223,4076614⟩,
  ⟨3813101,4076500⟩,
  ⟨3812980,4076385⟩,
  ⟨3812859,4076271⟩,
  ⟨3812738,4076157⟩,
  ⟨3812616,4076043⟩,
  ⟨3812495,4075929⟩,
  ⟨3812374,4075815⟩,
  ⟨3812253,4075701⟩,
  ⟨3812132,4075587⟩,
  ⟨3812011,4075473⟩,
  ⟨3811890,4075359⟩,
  ⟨3811769,4075245⟩,
  ⟨3811648,4075131⟩,
  ⟨3811527,4075017⟩,
  ⟨3811406,4074903⟩,
  ⟨3811285,4074789⟩,
  ⟨3811164,4074676⟩,
  ⟨3811043,4074562⟩,
  ⟨3810922,4074448⟩,
  ⟨3810802,4074334⟩,
  ⟨3810681,4074221⟩,
  ⟨3810560,4074107⟩
]

theorem screenA130300Block04064_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04064 screenA130300Boundary04096 screenA130300Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4064 screenA130300Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows03584_03648 : List CellEndpoint := screenA130300Rows03584_03616++screenA130300Rows03616_03648
theorem screenA130300Block03584_03648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03584 screenA130300Boundary03648 screenA130300Rows03584_03648 :=
  screenA130300Block03584_03616.append screenA130300Block03616_03648

def screenA130300Rows03648_03712 : List CellEndpoint := screenA130300Rows03648_03680++screenA130300Rows03680_03712
theorem screenA130300Block03648_03712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03648 screenA130300Boundary03712 screenA130300Rows03648_03712 :=
  screenA130300Block03648_03680.append screenA130300Block03680_03712

def screenA130300Rows03584_03712 : List CellEndpoint := screenA130300Rows03584_03648++screenA130300Rows03648_03712
theorem screenA130300Block03584_03712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03584 screenA130300Boundary03712 screenA130300Rows03584_03712 :=
  screenA130300Block03584_03648.append screenA130300Block03648_03712

def screenA130300Rows03712_03776 : List CellEndpoint := screenA130300Rows03712_03744++screenA130300Rows03744_03776
theorem screenA130300Block03712_03776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03712 screenA130300Boundary03776 screenA130300Rows03712_03776 :=
  screenA130300Block03712_03744.append screenA130300Block03744_03776

def screenA130300Rows03776_03840 : List CellEndpoint := screenA130300Rows03776_03808++screenA130300Rows03808_03840
theorem screenA130300Block03776_03840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03776 screenA130300Boundary03840 screenA130300Rows03776_03840 :=
  screenA130300Block03776_03808.append screenA130300Block03808_03840

def screenA130300Rows03712_03840 : List CellEndpoint := screenA130300Rows03712_03776++screenA130300Rows03776_03840
theorem screenA130300Block03712_03840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03712 screenA130300Boundary03840 screenA130300Rows03712_03840 :=
  screenA130300Block03712_03776.append screenA130300Block03776_03840

def screenA130300Rows03584_03840 : List CellEndpoint := screenA130300Rows03584_03712++screenA130300Rows03712_03840
theorem screenA130300Block03584_03840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03584 screenA130300Boundary03840 screenA130300Rows03584_03840 :=
  screenA130300Block03584_03712.append screenA130300Block03712_03840

def screenA130300Rows03840_03904 : List CellEndpoint := screenA130300Rows03840_03872++screenA130300Rows03872_03904
theorem screenA130300Block03840_03904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03840 screenA130300Boundary03904 screenA130300Rows03840_03904 :=
  screenA130300Block03840_03872.append screenA130300Block03872_03904

def screenA130300Rows03904_03968 : List CellEndpoint := screenA130300Rows03904_03936++screenA130300Rows03936_03968
theorem screenA130300Block03904_03968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03904 screenA130300Boundary03968 screenA130300Rows03904_03968 :=
  screenA130300Block03904_03936.append screenA130300Block03936_03968

def screenA130300Rows03840_03968 : List CellEndpoint := screenA130300Rows03840_03904++screenA130300Rows03904_03968
theorem screenA130300Block03840_03968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03840 screenA130300Boundary03968 screenA130300Rows03840_03968 :=
  screenA130300Block03840_03904.append screenA130300Block03904_03968

def screenA130300Rows03968_04032 : List CellEndpoint := screenA130300Rows03968_04000++screenA130300Rows04000_04032
theorem screenA130300Block03968_04032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03968 screenA130300Boundary04032 screenA130300Rows03968_04032 :=
  screenA130300Block03968_04000.append screenA130300Block04000_04032

def screenA130300Rows04032_04096 : List CellEndpoint := screenA130300Rows04032_04064++screenA130300Rows04064_04096
theorem screenA130300Block04032_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04032 screenA130300Boundary04096 screenA130300Rows04032_04096 :=
  screenA130300Block04032_04064.append screenA130300Block04064_04096

def screenA130300Rows03968_04096 : List CellEndpoint := screenA130300Rows03968_04032++screenA130300Rows04032_04096
theorem screenA130300Block03968_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03968 screenA130300Boundary04096 screenA130300Rows03968_04096 :=
  screenA130300Block03968_04032.append screenA130300Block04032_04096

def screenA130300Rows03840_04096 : List CellEndpoint := screenA130300Rows03840_03968++screenA130300Rows03968_04096
theorem screenA130300Block03840_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03840 screenA130300Boundary04096 screenA130300Rows03840_04096 :=
  screenA130300Block03840_03968.append screenA130300Block03968_04096

def screenA130300Rows03584_04096 : List CellEndpoint := screenA130300Rows03584_03840++screenA130300Rows03840_04096
theorem screenA130300Block03584_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03584 screenA130300Boundary04096 screenA130300Rows03584_04096 :=
  screenA130300Block03584_03840.append screenA130300Block03840_04096

end V8.RealModel.ScreenGrid
