import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows07680_07712 : List CellEndpoint := [
  ⟨3685977,3957244⟩,
  ⟨3685910,3957181⟩,
  ⟨3685844,3957119⟩,
  ⟨3685777,3957057⟩,
  ⟨3685710,3956995⟩,
  ⟨3685644,3956933⟩,
  ⟨3685577,3956870⟩,
  ⟨3685511,3956808⟩,
  ⟨3685444,3956746⟩,
  ⟨3685378,3956684⟩,
  ⟨3685311,3956622⟩,
  ⟨3685245,3956560⟩,
  ⟨3685178,3956497⟩,
  ⟨3685112,3956435⟩,
  ⟨3685045,3956373⟩,
  ⟨3684979,3956311⟩,
  ⟨3684912,3956249⟩,
  ⟨3684846,3956187⟩,
  ⟨3684779,3956125⟩,
  ⟨3684713,3956063⟩,
  ⟨3684646,3956000⟩,
  ⟨3684580,3955938⟩,
  ⟨3684513,3955876⟩,
  ⟨3684447,3955814⟩,
  ⟨3684381,3955752⟩,
  ⟨3684314,3955690⟩,
  ⟨3684248,3955628⟩,
  ⟨3684181,3955566⟩,
  ⟨3684115,3955504⟩,
  ⟨3684048,3955442⟩,
  ⟨3683982,3955380⟩,
  ⟨3683916,3955318⟩
]

theorem screenA268900Block07680_07712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07680 screenA268900Boundary07712 screenA268900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7680 screenA268900Rows07680_07712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07712_07744 : List CellEndpoint := [
  ⟨3683849,3955256⟩,
  ⟨3683783,3955194⟩,
  ⟨3683717,3955132⟩,
  ⟨3683650,3955070⟩,
  ⟨3683584,3955008⟩,
  ⟨3683518,3954946⟩,
  ⟨3683451,3954884⟩,
  ⟨3683385,3954822⟩,
  ⟨3683319,3954760⟩,
  ⟨3683252,3954698⟩,
  ⟨3683186,3954636⟩,
  ⟨3683120,3954574⟩,
  ⟨3683053,3954513⟩,
  ⟨3682987,3954451⟩,
  ⟨3682921,3954389⟩,
  ⟨3682855,3954327⟩,
  ⟨3682788,3954265⟩,
  ⟨3682722,3954203⟩,
  ⟨3682656,3954141⟩,
  ⟨3682590,3954079⟩,
  ⟨3682523,3954017⟩,
  ⟨3682457,3953956⟩,
  ⟨3682391,3953894⟩,
  ⟨3682325,3953832⟩,
  ⟨3682259,3953770⟩,
  ⟨3682192,3953708⟩,
  ⟨3682126,3953646⟩,
  ⟨3682060,3953585⟩,
  ⟨3681994,3953523⟩,
  ⟨3681928,3953461⟩,
  ⟨3681862,3953399⟩,
  ⟨3681795,3953337⟩
]

theorem screenA268900Block07712_07744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07712 screenA268900Boundary07744 screenA268900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7712 screenA268900Rows07712_07744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07744_07776 : List CellEndpoint := [
  ⟨3681729,3953276⟩,
  ⟨3681663,3953214⟩,
  ⟨3681597,3953152⟩,
  ⟨3681531,3953090⟩,
  ⟨3681465,3953029⟩,
  ⟨3681399,3952967⟩,
  ⟨3681333,3952905⟩,
  ⟨3681267,3952844⟩,
  ⟨3681201,3952782⟩,
  ⟨3681134,3952720⟩,
  ⟨3681068,3952658⟩,
  ⟨3681002,3952597⟩,
  ⟨3680936,3952535⟩,
  ⟨3680870,3952473⟩,
  ⟨3680804,3952412⟩,
  ⟨3680738,3952350⟩,
  ⟨3680672,3952288⟩,
  ⟨3680606,3952227⟩,
  ⟨3680540,3952165⟩,
  ⟨3680474,3952103⟩,
  ⟨3680408,3952042⟩,
  ⟨3680342,3951980⟩,
  ⟨3680276,3951919⟩,
  ⟨3680210,3951857⟩,
  ⟨3680144,3951795⟩,
  ⟨3680078,3951734⟩,
  ⟨3680012,3951672⟩,
  ⟨3679946,3951611⟩,
  ⟨3679881,3951549⟩,
  ⟨3679815,3951487⟩,
  ⟨3679749,3951426⟩,
  ⟨3679683,3951364⟩
]

theorem screenA268900Block07744_07776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07744 screenA268900Boundary07776 screenA268900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7744 screenA268900Rows07744_07776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07776_07808 : List CellEndpoint := [
  ⟨3679617,3951303⟩,
  ⟨3679551,3951241⟩,
  ⟨3679485,3951180⟩,
  ⟨3679419,3951118⟩,
  ⟨3679353,3951057⟩,
  ⟨3679287,3950995⟩,
  ⟨3679222,3950934⟩,
  ⟨3679156,3950872⟩,
  ⟨3679090,3950811⟩,
  ⟨3679024,3950749⟩,
  ⟨3678958,3950688⟩,
  ⟨3678892,3950626⟩,
  ⟨3678827,3950565⟩,
  ⟨3678761,3950503⟩,
  ⟨3678695,3950442⟩,
  ⟨3678629,3950380⟩,
  ⟨3678563,3950319⟩,
  ⟨3678498,3950258⟩,
  ⟨3678432,3950196⟩,
  ⟨3678366,3950135⟩,
  ⟨3678300,3950073⟩,
  ⟨3678235,3950012⟩,
  ⟨3678169,3949950⟩,
  ⟨3678103,3949889⟩,
  ⟨3678037,3949828⟩,
  ⟨3677972,3949766⟩,
  ⟨3677906,3949705⟩,
  ⟨3677840,3949644⟩,
  ⟨3677775,3949582⟩,
  ⟨3677709,3949521⟩,
  ⟨3677643,3949460⟩,
  ⟨3677577,3949398⟩
]

theorem screenA268900Block07776_07808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07776 screenA268900Boundary07808 screenA268900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7776 screenA268900Rows07776_07808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07808_07840 : List CellEndpoint := [
  ⟨3677512,3949337⟩,
  ⟨3677446,3949276⟩,
  ⟨3677380,3949214⟩,
  ⟨3677315,3949153⟩,
  ⟨3677249,3949092⟩,
  ⟨3677184,3949030⟩,
  ⟨3677118,3948969⟩,
  ⟨3677052,3948908⟩,
  ⟨3676987,3948847⟩,
  ⟨3676921,3948785⟩,
  ⟨3676855,3948724⟩,
  ⟨3676790,3948663⟩,
  ⟨3676724,3948602⟩,
  ⟨3676659,3948540⟩,
  ⟨3676593,3948479⟩,
  ⟨3676528,3948418⟩,
  ⟨3676462,3948357⟩,
  ⟨3676396,3948296⟩,
  ⟨3676331,3948234⟩,
  ⟨3676265,3948173⟩,
  ⟨3676200,3948112⟩,
  ⟨3676134,3948051⟩,
  ⟨3676069,3947990⟩,
  ⟨3676003,3947928⟩,
  ⟨3675938,3947867⟩,
  ⟨3675872,3947806⟩,
  ⟨3675807,3947745⟩,
  ⟨3675741,3947684⟩,
  ⟨3675676,3947623⟩,
  ⟨3675610,3947562⟩,
  ⟨3675545,3947501⟩,
  ⟨3675479,3947439⟩
]

theorem screenA268900Block07808_07840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07808 screenA268900Boundary07840 screenA268900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7808 screenA268900Rows07808_07840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07840_07872 : List CellEndpoint := [
  ⟨3675414,3947378⟩,
  ⟨3675349,3947317⟩,
  ⟨3675283,3947256⟩,
  ⟨3675218,3947195⟩,
  ⟨3675152,3947134⟩,
  ⟨3675087,3947073⟩,
  ⟨3675021,3947012⟩,
  ⟨3674956,3946951⟩,
  ⟨3674891,3946890⟩,
  ⟨3674825,3946829⟩,
  ⟨3674760,3946768⟩,
  ⟨3674695,3946707⟩,
  ⟨3674629,3946646⟩,
  ⟨3674564,3946585⟩,
  ⟨3674498,3946524⟩,
  ⟨3674433,3946463⟩,
  ⟨3674368,3946402⟩,
  ⟨3674302,3946341⟩,
  ⟨3674237,3946280⟩,
  ⟨3674172,3946219⟩,
  ⟨3674107,3946158⟩,
  ⟨3674041,3946097⟩,
  ⟨3673976,3946036⟩,
  ⟨3673911,3945975⟩,
  ⟨3673845,3945914⟩,
  ⟨3673780,3945853⟩,
  ⟨3673715,3945792⟩,
  ⟨3673650,3945731⟩,
  ⟨3673584,3945670⟩,
  ⟨3673519,3945609⟩,
  ⟨3673454,3945549⟩,
  ⟨3673389,3945488⟩
]

theorem screenA268900Block07840_07872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07840 screenA268900Boundary07872 screenA268900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7840 screenA268900Rows07840_07872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07872_07904 : List CellEndpoint := [
  ⟨3673323,3945427⟩,
  ⟨3673258,3945366⟩,
  ⟨3673193,3945305⟩,
  ⟨3673128,3945244⟩,
  ⟨3673063,3945183⟩,
  ⟨3672997,3945123⟩,
  ⟨3672932,3945062⟩,
  ⟨3672867,3945001⟩,
  ⟨3672802,3944940⟩,
  ⟨3672737,3944879⟩,
  ⟨3672672,3944818⟩,
  ⟨3672606,3944758⟩,
  ⟨3672541,3944697⟩,
  ⟨3672476,3944636⟩,
  ⟨3672411,3944575⟩,
  ⟨3672346,3944514⟩,
  ⟨3672281,3944454⟩,
  ⟨3672216,3944393⟩,
  ⟨3672151,3944332⟩,
  ⟨3672086,3944271⟩,
  ⟨3672020,3944211⟩,
  ⟨3671955,3944150⟩,
  ⟨3671890,3944089⟩,
  ⟨3671825,3944029⟩,
  ⟨3671760,3943968⟩,
  ⟨3671695,3943907⟩,
  ⟨3671630,3943846⟩,
  ⟨3671565,3943786⟩,
  ⟨3671500,3943725⟩,
  ⟨3671435,3943664⟩,
  ⟨3671370,3943604⟩,
  ⟨3671305,3943543⟩
]

theorem screenA268900Block07872_07904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07872 screenA268900Boundary07904 screenA268900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7872 screenA268900Rows07872_07904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07904_07936 : List CellEndpoint := [
  ⟨3671240,3943482⟩,
  ⟨3671175,3943422⟩,
  ⟨3671110,3943361⟩,
  ⟨3671045,3943300⟩,
  ⟨3670980,3943240⟩,
  ⟨3670915,3943179⟩,
  ⟨3670850,3943119⟩,
  ⟨3670785,3943058⟩,
  ⟨3670720,3942997⟩,
  ⟨3670655,3942937⟩,
  ⟨3670590,3942876⟩,
  ⟨3670526,3942816⟩,
  ⟨3670461,3942755⟩,
  ⟨3670396,3942694⟩,
  ⟨3670331,3942634⟩,
  ⟨3670266,3942573⟩,
  ⟨3670201,3942513⟩,
  ⟨3670136,3942452⟩,
  ⟨3670071,3942392⟩,
  ⟨3670006,3942331⟩,
  ⟨3669942,3942271⟩,
  ⟨3669877,3942210⟩,
  ⟨3669812,3942150⟩,
  ⟨3669747,3942089⟩,
  ⟨3669682,3942029⟩,
  ⟨3669617,3941968⟩,
  ⟨3669553,3941908⟩,
  ⟨3669488,3941847⟩,
  ⟨3669423,3941787⟩,
  ⟨3669358,3941726⟩,
  ⟨3669293,3941666⟩,
  ⟨3669229,3941605⟩
]

theorem screenA268900Block07904_07936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07904 screenA268900Boundary07936 screenA268900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7904 screenA268900Rows07904_07936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07680_07744 : List CellEndpoint := screenA268900Rows07680_07712++screenA268900Rows07712_07744
theorem screenA268900Block07680_07744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07680 screenA268900Boundary07744 screenA268900Rows07680_07744 :=
  screenA268900Block07680_07712.append screenA268900Block07712_07744

def screenA268900Rows07744_07808 : List CellEndpoint := screenA268900Rows07744_07776++screenA268900Rows07776_07808
theorem screenA268900Block07744_07808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07744 screenA268900Boundary07808 screenA268900Rows07744_07808 :=
  screenA268900Block07744_07776.append screenA268900Block07776_07808

def screenA268900Rows07680_07808 : List CellEndpoint := screenA268900Rows07680_07744++screenA268900Rows07744_07808
theorem screenA268900Block07680_07808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07680 screenA268900Boundary07808 screenA268900Rows07680_07808 :=
  screenA268900Block07680_07744.append screenA268900Block07744_07808

def screenA268900Rows07808_07872 : List CellEndpoint := screenA268900Rows07808_07840++screenA268900Rows07840_07872
theorem screenA268900Block07808_07872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07808 screenA268900Boundary07872 screenA268900Rows07808_07872 :=
  screenA268900Block07808_07840.append screenA268900Block07840_07872

def screenA268900Rows07872_07936 : List CellEndpoint := screenA268900Rows07872_07904++screenA268900Rows07904_07936
theorem screenA268900Block07872_07936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07872 screenA268900Boundary07936 screenA268900Rows07872_07936 :=
  screenA268900Block07872_07904.append screenA268900Block07904_07936

def screenA268900Rows07808_07936 : List CellEndpoint := screenA268900Rows07808_07872++screenA268900Rows07872_07936
theorem screenA268900Block07808_07936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07808 screenA268900Boundary07936 screenA268900Rows07808_07936 :=
  screenA268900Block07808_07872.append screenA268900Block07872_07936

def screenA268900Rows07680_07936 : List CellEndpoint := screenA268900Rows07680_07808++screenA268900Rows07808_07936
theorem screenA268900Block07680_07936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07680 screenA268900Boundary07936 screenA268900Rows07680_07936 :=
  screenA268900Block07680_07808.append screenA268900Block07808_07936

end V8.RealModel.ScreenGrid
