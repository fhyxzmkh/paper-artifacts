import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows04864_04896 : List CellEndpoint := [
  ⟨3653095,3926183⟩,
  ⟨3652990,3926084⟩,
  ⟨3652884,3925985⟩,
  ⟨3652778,3925886⟩,
  ⟨3652673,3925787⟩,
  ⟨3652567,3925688⟩,
  ⟨3652462,3925589⟩,
  ⟨3652356,3925491⟩,
  ⟨3652251,3925392⟩,
  ⟨3652145,3925293⟩,
  ⟨3652040,3925194⟩,
  ⟨3651935,3925095⟩,
  ⟨3651829,3924997⟩,
  ⟨3651724,3924898⟩,
  ⟨3651618,3924799⟩,
  ⟨3651513,3924701⟩,
  ⟨3651408,3924602⟩,
  ⟨3651302,3924503⟩,
  ⟨3651197,3924405⟩,
  ⟨3651092,3924306⟩,
  ⟨3650987,3924207⟩,
  ⟨3650881,3924109⟩,
  ⟨3650776,3924010⟩,
  ⟨3650671,3923912⟩,
  ⟨3650566,3923813⟩,
  ⟨3650461,3923715⟩,
  ⟨3650355,3923616⟩,
  ⟨3650250,3923518⟩,
  ⟨3650145,3923419⟩,
  ⟨3650040,3923321⟩,
  ⟨3649935,3923222⟩,
  ⟨3649830,3923124⟩
]

theorem screenExample100000Block04864_04896 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04864 screenExample100000Boundary04896 screenExample100000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4864 screenExample100000Rows04864_04896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04896_04928 : List CellEndpoint := [
  ⟨3649725,3923026⟩,
  ⟨3649620,3922927⟩,
  ⟨3649515,3922829⟩,
  ⟨3649410,3922730⟩,
  ⟨3649305,3922632⟩,
  ⟨3649200,3922534⟩,
  ⟨3649095,3922436⟩,
  ⟨3648990,3922337⟩,
  ⟨3648885,3922239⟩,
  ⟨3648780,3922141⟩,
  ⟨3648676,3922043⟩,
  ⟨3648571,3921944⟩,
  ⟨3648466,3921846⟩,
  ⟨3648361,3921748⟩,
  ⟨3648256,3921650⟩,
  ⟨3648152,3921552⟩,
  ⟨3648047,3921454⟩,
  ⟨3647942,3921356⟩,
  ⟨3647838,3921258⟩,
  ⟨3647733,3921160⟩,
  ⟨3647628,3921062⟩,
  ⟨3647524,3920964⟩,
  ⟨3647419,3920866⟩,
  ⟨3647314,3920768⟩,
  ⟨3647210,3920670⟩,
  ⟨3647105,3920572⟩,
  ⟨3647001,3920474⟩,
  ⟨3646896,3920376⟩,
  ⟨3646792,3920278⟩,
  ⟨3646687,3920180⟩,
  ⟨3646583,3920082⟩,
  ⟨3646478,3919984⟩
]

theorem screenExample100000Block04896_04928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04896 screenExample100000Boundary04928 screenExample100000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4896 screenExample100000Rows04896_04928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04928_04960 : List CellEndpoint := [
  ⟨3646374,3919887⟩,
  ⟨3646269,3919789⟩,
  ⟨3646165,3919691⟩,
  ⟨3646061,3919593⟩,
  ⟨3645956,3919495⟩,
  ⟨3645852,3919398⟩,
  ⟨3645747,3919300⟩,
  ⟨3645643,3919202⟩,
  ⟨3645539,3919105⟩,
  ⟨3645435,3919007⟩,
  ⟨3645330,3918909⟩,
  ⟨3645226,3918812⟩,
  ⟨3645122,3918714⟩,
  ⟨3645018,3918616⟩,
  ⟨3644914,3918519⟩,
  ⟨3644809,3918421⟩,
  ⟨3644705,3918324⟩,
  ⟨3644601,3918226⟩,
  ⟨3644497,3918129⟩,
  ⟨3644393,3918031⟩,
  ⟨3644289,3917934⟩,
  ⟨3644185,3917836⟩,
  ⟨3644081,3917739⟩,
  ⟨3643977,3917642⟩,
  ⟨3643873,3917544⟩,
  ⟨3643769,3917447⟩,
  ⟨3643665,3917349⟩,
  ⟨3643561,3917252⟩,
  ⟨3643457,3917155⟩,
  ⟨3643353,3917057⟩,
  ⟨3643249,3916960⟩,
  ⟨3643145,3916863⟩
]

theorem screenExample100000Block04928_04960 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04928 screenExample100000Boundary04960 screenExample100000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4928 screenExample100000Rows04928_04960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04960_04992 : List CellEndpoint := [
  ⟨3643041,3916766⟩,
  ⟨3642938,3916668⟩,
  ⟨3642834,3916571⟩,
  ⟨3642730,3916474⟩,
  ⟨3642626,3916377⟩,
  ⟨3642522,3916280⟩,
  ⟨3642419,3916182⟩,
  ⟨3642315,3916085⟩,
  ⟨3642211,3915988⟩,
  ⟨3642108,3915891⟩,
  ⟨3642004,3915794⟩,
  ⟨3641900,3915697⟩,
  ⟨3641797,3915600⟩,
  ⟨3641693,3915503⟩,
  ⟨3641589,3915406⟩,
  ⟨3641486,3915309⟩,
  ⟨3641382,3915212⟩,
  ⟨3641279,3915115⟩,
  ⟨3641175,3915018⟩,
  ⟨3641072,3914921⟩,
  ⟨3640968,3914824⟩,
  ⟨3640865,3914727⟩,
  ⟨3640761,3914630⟩,
  ⟨3640658,3914533⟩,
  ⟨3640554,3914437⟩,
  ⟨3640451,3914340⟩,
  ⟨3640348,3914243⟩,
  ⟨3640244,3914146⟩,
  ⟨3640141,3914049⟩,
  ⟨3640038,3913953⟩,
  ⟨3639934,3913856⟩,
  ⟨3639831,3913759⟩
]

theorem screenExample100000Block04960_04992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04960 screenExample100000Boundary04992 screenExample100000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4960 screenExample100000Rows04960_04992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04992_05024 : List CellEndpoint := [
  ⟨3639728,3913662⟩,
  ⟨3639624,3913566⟩,
  ⟨3639521,3913469⟩,
  ⟨3639418,3913372⟩,
  ⟨3639315,3913276⟩,
  ⟨3639212,3913179⟩,
  ⟨3639108,3913083⟩,
  ⟨3639005,3912986⟩,
  ⟨3638902,3912889⟩,
  ⟨3638799,3912793⟩,
  ⟨3638696,3912696⟩,
  ⟨3638593,3912600⟩,
  ⟨3638490,3912503⟩,
  ⟨3638387,3912407⟩,
  ⟨3638284,3912310⟩,
  ⟨3638181,3912214⟩,
  ⟨3638078,3912118⟩,
  ⟨3637975,3912021⟩,
  ⟨3637872,3911925⟩,
  ⟨3637769,3911828⟩,
  ⟨3637666,3911732⟩,
  ⟨3637563,3911636⟩,
  ⟨3637460,3911539⟩,
  ⟨3637357,3911443⟩,
  ⟨3637254,3911347⟩,
  ⟨3637152,3911250⟩,
  ⟨3637049,3911154⟩,
  ⟨3636946,3911058⟩,
  ⟨3636843,3910962⟩,
  ⟨3636740,3910866⟩,
  ⟨3636638,3910769⟩,
  ⟨3636535,3910673⟩
]

theorem screenExample100000Block04992_05024 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04992 screenExample100000Boundary05024 screenExample100000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4992 screenExample100000Rows04992_05024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05024_05056 : List CellEndpoint := [
  ⟨3636432,3910577⟩,
  ⟨3636330,3910481⟩,
  ⟨3636227,3910385⟩,
  ⟨3636124,3910289⟩,
  ⟨3636022,3910193⟩,
  ⟨3635919,3910097⟩,
  ⟨3635816,3910000⟩,
  ⟨3635714,3909904⟩,
  ⟨3635611,3909808⟩,
  ⟨3635509,3909712⟩,
  ⟨3635406,3909616⟩,
  ⟨3635304,3909520⟩,
  ⟨3635201,3909425⟩,
  ⟨3635099,3909329⟩,
  ⟨3634996,3909233⟩,
  ⟨3634894,3909137⟩,
  ⟨3634791,3909041⟩,
  ⟨3634689,3908945⟩,
  ⟨3634587,3908849⟩,
  ⟨3634484,3908753⟩,
  ⟨3634382,3908658⟩,
  ⟨3634280,3908562⟩,
  ⟨3634177,3908466⟩,
  ⟨3634075,3908370⟩,
  ⟨3633973,3908274⟩,
  ⟨3633870,3908179⟩,
  ⟨3633768,3908083⟩,
  ⟨3633666,3907987⟩,
  ⟨3633564,3907892⟩,
  ⟨3633461,3907796⟩,
  ⟨3633359,3907700⟩,
  ⟨3633257,3907605⟩
]

theorem screenExample100000Block05024_05056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05024 screenExample100000Boundary05056 screenExample100000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5024 screenExample100000Rows05024_05056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05056_05088 : List CellEndpoint := [
  ⟨3633155,3907509⟩,
  ⟨3633053,3907413⟩,
  ⟨3632951,3907318⟩,
  ⟨3632849,3907222⟩,
  ⟨3632747,3907127⟩,
  ⟨3632645,3907031⟩,
  ⟨3632543,3906936⟩,
  ⟨3632441,3906840⟩,
  ⟨3632339,3906745⟩,
  ⟨3632237,3906649⟩,
  ⟨3632135,3906554⟩,
  ⟨3632033,3906458⟩,
  ⟨3631931,3906363⟩,
  ⟨3631829,3906268⟩,
  ⟨3631727,3906172⟩,
  ⟨3631625,3906077⟩,
  ⟨3631523,3905981⟩,
  ⟨3631421,3905886⟩,
  ⟨3631319,3905791⟩,
  ⟨3631218,3905696⟩,
  ⟨3631116,3905600⟩,
  ⟨3631014,3905505⟩,
  ⟨3630912,3905410⟩,
  ⟨3630811,3905315⟩,
  ⟨3630709,3905219⟩,
  ⟨3630607,3905124⟩,
  ⟨3630505,3905029⟩,
  ⟨3630404,3904934⟩,
  ⟨3630302,3904839⟩,
  ⟨3630200,3904744⟩,
  ⟨3630099,3904648⟩,
  ⟨3629997,3904553⟩
]

theorem screenExample100000Block05056_05088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05056 screenExample100000Boundary05088 screenExample100000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5056 screenExample100000Rows05056_05088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05088_05120 : List CellEndpoint := [
  ⟨3629896,3904458⟩,
  ⟨3629794,3904363⟩,
  ⟨3629693,3904268⟩,
  ⟨3629591,3904173⟩,
  ⟨3629489,3904078⟩,
  ⟨3629388,3903983⟩,
  ⟨3629286,3903888⟩,
  ⟨3629185,3903793⟩,
  ⟨3629084,3903698⟩,
  ⟨3628982,3903603⟩,
  ⟨3628881,3903508⟩,
  ⟨3628779,3903413⟩,
  ⟨3628678,3903319⟩,
  ⟨3628577,3903224⟩,
  ⟨3628475,3903129⟩,
  ⟨3628374,3903034⟩,
  ⟨3628273,3902939⟩,
  ⟨3628171,3902844⟩,
  ⟨3628070,3902750⟩,
  ⟨3627969,3902655⟩,
  ⟨3627868,3902560⟩,
  ⟨3627766,3902465⟩,
  ⟨3627665,3902371⟩,
  ⟨3627564,3902276⟩,
  ⟨3627463,3902181⟩,
  ⟨3627362,3902087⟩,
  ⟨3627260,3901992⟩,
  ⟨3627159,3901897⟩,
  ⟨3627058,3901803⟩,
  ⟨3626957,3901708⟩,
  ⟨3626856,3901614⟩,
  ⟨3626755,3901519⟩
]

theorem screenExample100000Block05088_05120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05088 screenExample100000Boundary05120 screenExample100000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5088 screenExample100000Rows05088_05120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04864_04928 : List CellEndpoint := screenExample100000Rows04864_04896++screenExample100000Rows04896_04928
theorem screenExample100000Block04864_04928 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04864 screenExample100000Boundary04928 screenExample100000Rows04864_04928 :=
  screenExample100000Block04864_04896.append screenExample100000Block04896_04928

def screenExample100000Rows04928_04992 : List CellEndpoint := screenExample100000Rows04928_04960++screenExample100000Rows04960_04992
theorem screenExample100000Block04928_04992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04928 screenExample100000Boundary04992 screenExample100000Rows04928_04992 :=
  screenExample100000Block04928_04960.append screenExample100000Block04960_04992

def screenExample100000Rows04864_04992 : List CellEndpoint := screenExample100000Rows04864_04928++screenExample100000Rows04928_04992
theorem screenExample100000Block04864_04992 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04864 screenExample100000Boundary04992 screenExample100000Rows04864_04992 :=
  screenExample100000Block04864_04928.append screenExample100000Block04928_04992

def screenExample100000Rows04992_05056 : List CellEndpoint := screenExample100000Rows04992_05024++screenExample100000Rows05024_05056
theorem screenExample100000Block04992_05056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04992 screenExample100000Boundary05056 screenExample100000Rows04992_05056 :=
  screenExample100000Block04992_05024.append screenExample100000Block05024_05056

def screenExample100000Rows05056_05120 : List CellEndpoint := screenExample100000Rows05056_05088++screenExample100000Rows05088_05120
theorem screenExample100000Block05056_05120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05056 screenExample100000Boundary05120 screenExample100000Rows05056_05120 :=
  screenExample100000Block05056_05088.append screenExample100000Block05088_05120

def screenExample100000Rows04992_05120 : List CellEndpoint := screenExample100000Rows04992_05056++screenExample100000Rows05056_05120
theorem screenExample100000Block04992_05120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04992 screenExample100000Boundary05120 screenExample100000Rows04992_05120 :=
  screenExample100000Block04992_05056.append screenExample100000Block05056_05120

def screenExample100000Rows04864_05120 : List CellEndpoint := screenExample100000Rows04864_04992++screenExample100000Rows04992_05120
theorem screenExample100000Block04864_05120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04864 screenExample100000Boundary05120 screenExample100000Rows04864_05120 :=
  screenExample100000Block04864_04992.append screenExample100000Block04992_05120

end V8.RealModel.ScreenGrid
