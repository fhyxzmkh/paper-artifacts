import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows01792_01824 : List CellEndpoint := [
  ⟨4137028,4382835⟩,
  ⟨4136772,4382592⟩,
  ⟨4136517,4382350⟩,
  ⟨4136261,4382107⟩,
  ⟨4136005,4381864⟩,
  ⟨4135750,4381622⟩,
  ⟨4135494,4381379⟩,
  ⟨4135239,4381137⟩,
  ⟨4134984,4380895⟩,
  ⟨4134729,4380653⟩,
  ⟨4134474,4380411⟩,
  ⟨4134220,4380169⟩,
  ⟨4133965,4379928⟩,
  ⟨4133711,4379686⟩,
  ⟨4133456,4379445⟩,
  ⟨4133202,4379203⟩,
  ⟨4132948,4378962⟩,
  ⟨4132694,4378721⟩,
  ⟨4132440,4378480⟩,
  ⟨4132187,4378239⟩,
  ⟨4131933,4377999⟩,
  ⟨4131680,4377758⟩,
  ⟨4131426,4377518⟩,
  ⟨4131173,4377277⟩,
  ⟨4130920,4377037⟩,
  ⟨4130667,4376797⟩,
  ⟨4130414,4376557⟩,
  ⟨4130162,4376317⟩,
  ⟨4129909,4376078⟩,
  ⟨4129657,4375838⟩,
  ⟨4129404,4375599⟩,
  ⟨4129152,4375359⟩
]

theorem screenExample100000Block01792_01824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01792 screenExample100000Boundary01824 screenExample100000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1792 screenExample100000Rows01792_01824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01824_01856 : List CellEndpoint := [
  ⟨4128900,4375120⟩,
  ⟨4128648,4374881⟩,
  ⟨4128396,4374642⟩,
  ⟨4128144,4374403⟩,
  ⟨4127893,4374164⟩,
  ⟨4127641,4373926⟩,
  ⟨4127390,4373687⟩,
  ⟨4127139,4373449⟩,
  ⟨4126888,4373210⟩,
  ⟨4126637,4372972⟩,
  ⟨4126386,4372734⟩,
  ⟨4126135,4372496⟩,
  ⟨4125885,4372258⟩,
  ⟨4125634,4372021⟩,
  ⟨4125384,4371783⟩,
  ⟨4125134,4371546⟩,
  ⟨4124884,4371308⟩,
  ⟨4124634,4371071⟩,
  ⟨4124384,4370834⟩,
  ⟨4124134,4370597⟩,
  ⟨4123884,4370360⟩,
  ⟨4123635,4370123⟩,
  ⟨4123386,4369887⟩,
  ⟨4123136,4369650⟩,
  ⟨4122887,4369414⟩,
  ⟨4122638,4369177⟩,
  ⟨4122389,4368941⟩,
  ⟨4122141,4368705⟩,
  ⟨4121892,4368469⟩,
  ⟨4121643,4368233⟩,
  ⟨4121395,4367998⟩,
  ⟨4121147,4367762⟩
]

theorem screenExample100000Block01824_01856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01824 screenExample100000Boundary01856 screenExample100000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1824 screenExample100000Rows01824_01856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01856_01888 : List CellEndpoint := [
  ⟨4120899,4367527⟩,
  ⟨4120651,4367291⟩,
  ⟨4120403,4367056⟩,
  ⟨4120155,4366821⟩,
  ⟨4119907,4366586⟩,
  ⟨4119660,4366351⟩,
  ⟨4119412,4366116⟩,
  ⟨4119165,4365881⟩,
  ⟨4118918,4365647⟩,
  ⟨4118670,4365412⟩,
  ⟨4118424,4365178⟩,
  ⟨4118177,4364944⟩,
  ⟨4117930,4364710⟩,
  ⟨4117683,4364476⟩,
  ⟨4117437,4364242⟩,
  ⟨4117190,4364008⟩,
  ⟨4116944,4363774⟩,
  ⟨4116698,4363541⟩,
  ⟨4116452,4363307⟩,
  ⟨4116206,4363074⟩,
  ⟨4115960,4362841⟩,
  ⟨4115715,4362608⟩,
  ⟨4115469,4362375⟩,
  ⟨4115224,4362142⟩,
  ⟨4114978,4361909⟩,
  ⟨4114733,4361677⟩,
  ⟨4114488,4361444⟩,
  ⟨4114243,4361212⟩,
  ⟨4113998,4360979⟩,
  ⟨4113754,4360747⟩,
  ⟨4113509,4360515⟩,
  ⟨4113264,4360283⟩
]

theorem screenExample100000Block01856_01888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01856 screenExample100000Boundary01888 screenExample100000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1856 screenExample100000Rows01856_01888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01888_01920 : List CellEndpoint := [
  ⟨4113020,4360051⟩,
  ⟨4112776,4359819⟩,
  ⟨4112532,4359588⟩,
  ⟨4112288,4359356⟩,
  ⟨4112044,4359125⟩,
  ⟨4111800,4358894⟩,
  ⟨4111556,4358662⟩,
  ⟨4111313,4358431⟩,
  ⟨4111069,4358200⟩,
  ⟨4110826,4357969⟩,
  ⟨4110583,4357739⟩,
  ⟨4110340,4357508⟩,
  ⟨4110097,4357278⟩,
  ⟨4109854,4357047⟩,
  ⟨4109611,4356817⟩,
  ⟨4109368,4356587⟩,
  ⟨4109126,4356357⟩,
  ⟨4108883,4356127⟩,
  ⟨4108641,4355897⟩,
  ⟨4108399,4355667⟩,
  ⟨4108157,4355437⟩,
  ⟨4107915,4355208⟩,
  ⟨4107673,4354978⟩,
  ⟨4107431,4354749⟩,
  ⟨4107190,4354520⟩,
  ⟨4106948,4354291⟩,
  ⟨4106707,4354062⟩,
  ⟨4106465,4353833⟩,
  ⟨4106224,4353604⟩,
  ⟨4105983,4353375⟩,
  ⟨4105742,4353147⟩,
  ⟨4105501,4352918⟩
]

theorem screenExample100000Block01888_01920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01888 screenExample100000Boundary01920 screenExample100000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1888 screenExample100000Rows01888_01920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01920_01952 : List CellEndpoint := [
  ⟨4105261,4352690⟩,
  ⟨4105020,4352462⟩,
  ⟨4104780,4352234⟩,
  ⟨4104539,4352006⟩,
  ⟨4104299,4351778⟩,
  ⟨4104059,4351550⟩,
  ⟨4103819,4351322⟩,
  ⟨4103579,4351095⟩,
  ⟨4103339,4350867⟩,
  ⟨4103099,4350640⟩,
  ⟨4102860,4350412⟩,
  ⟨4102620,4350185⟩,
  ⟨4102381,4349958⟩,
  ⟨4102141,4349731⟩,
  ⟨4101902,4349504⟩,
  ⟨4101663,4349278⟩,
  ⟨4101424,4349051⟩,
  ⟨4101186,4348825⟩,
  ⟨4100947,4348598⟩,
  ⟨4100708,4348372⟩,
  ⟨4100470,4348146⟩,
  ⟨4100231,4347920⟩,
  ⟨4099993,4347694⟩,
  ⟨4099755,4347468⟩,
  ⟨4099517,4347242⟩,
  ⟨4099279,4347016⟩,
  ⟨4099041,4346791⟩,
  ⟨4098803,4346565⟩,
  ⟨4098566,4346340⟩,
  ⟨4098328,4346114⟩,
  ⟨4098091,4345889⟩,
  ⟨4097854,4345664⟩
]

theorem screenExample100000Block01920_01952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01920 screenExample100000Boundary01952 screenExample100000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1920 screenExample100000Rows01920_01952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01952_01984 : List CellEndpoint := [
  ⟨4097616,4345439⟩,
  ⟨4097379,4345215⟩,
  ⟨4097142,4344990⟩,
  ⟨4096906,4344765⟩,
  ⟨4096669,4344541⟩,
  ⟨4096432,4344316⟩,
  ⟨4096196,4344092⟩,
  ⟨4095959,4343868⟩,
  ⟨4095723,4343644⟩,
  ⟨4095487,4343420⟩,
  ⟨4095251,4343196⟩,
  ⟨4095015,4342972⟩,
  ⟨4094779,4342748⟩,
  ⟨4094543,4342525⟩,
  ⟨4094307,4342301⟩,
  ⟨4094072,4342078⟩,
  ⟨4093836,4341854⟩,
  ⟨4093601,4341631⟩,
  ⟨4093366,4341408⟩,
  ⟨4093131,4341185⟩,
  ⟨4092896,4340962⟩,
  ⟨4092661,4340740⟩,
  ⟨4092426,4340517⟩,
  ⟨4092191,4340294⟩,
  ⟨4091957,4340072⟩,
  ⟨4091722,4339849⟩,
  ⟨4091488,4339627⟩,
  ⟨4091254,4339405⟩,
  ⟨4091019,4339183⟩,
  ⟨4090785,4338961⟩,
  ⟨4090551,4338739⟩,
  ⟨4090317,4338517⟩
]

theorem screenExample100000Block01952_01984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01952 screenExample100000Boundary01984 screenExample100000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1952 screenExample100000Rows01952_01984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01984_02016 : List CellEndpoint := [
  ⟨4090084,4338296⟩,
  ⟨4089850,4338074⟩,
  ⟨4089617,4337853⟩,
  ⟨4089383,4337631⟩,
  ⟨4089150,4337410⟩,
  ⟨4088917,4337189⟩,
  ⟨4088684,4336968⟩,
  ⟨4088451,4336747⟩,
  ⟨4088218,4336526⟩,
  ⟨4087985,4336306⟩,
  ⟨4087752,4336085⟩,
  ⟨4087520,4335864⟩,
  ⟨4087287,4335644⟩,
  ⟨4087055,4335424⟩,
  ⟨4086822,4335203⟩,
  ⟨4086590,4334983⟩,
  ⟨4086358,4334763⟩,
  ⟨4086126,4334543⟩,
  ⟨4085894,4334323⟩,
  ⟨4085663,4334104⟩,
  ⟨4085431,4333884⟩,
  ⟨4085199,4333664⟩,
  ⟨4084968,4333445⟩,
  ⟨4084737,4333226⟩,
  ⟨4084505,4333006⟩,
  ⟨4084274,4332787⟩,
  ⟨4084043,4332568⟩,
  ⟨4083812,4332349⟩,
  ⟨4083582,4332130⟩,
  ⟨4083351,4331912⟩,
  ⟨4083120,4331693⟩,
  ⟨4082890,4331474⟩
]

theorem screenExample100000Block01984_02016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01984 screenExample100000Boundary02016 screenExample100000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1984 screenExample100000Rows01984_02016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02016_02048 : List CellEndpoint := [
  ⟨4082659,4331256⟩,
  ⟨4082429,4331038⟩,
  ⟨4082199,4330819⟩,
  ⟨4081969,4330601⟩,
  ⟨4081739,4330383⟩,
  ⟨4081509,4330165⟩,
  ⟨4081279,4329947⟩,
  ⟨4081049,4329730⟩,
  ⟨4080820,4329512⟩,
  ⟨4080590,4329294⟩,
  ⟨4080361,4329077⟩,
  ⟨4080132,4328860⟩,
  ⟨4079902,4328642⟩,
  ⟨4079673,4328425⟩,
  ⟨4079444,4328208⟩,
  ⟨4079215,4327991⟩,
  ⟨4078987,4327774⟩,
  ⟨4078758,4327557⟩,
  ⟨4078529,4327341⟩,
  ⟨4078301,4327124⟩,
  ⟨4078072,4326907⟩,
  ⟨4077844,4326691⟩,
  ⟨4077616,4326475⟩,
  ⟨4077388,4326259⟩,
  ⟨4077160,4326042⟩,
  ⟨4076932,4325826⟩,
  ⟨4076704,4325610⟩,
  ⟨4076477,4325395⟩,
  ⟨4076249,4325179⟩,
  ⟨4076022,4324963⟩,
  ⟨4075794,4324748⟩,
  ⟨4075567,4324532⟩
]

theorem screenExample100000Block02016_02048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02016 screenExample100000Boundary02048 screenExample100000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2016 screenExample100000Rows02016_02048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01792_01856 : List CellEndpoint := screenExample100000Rows01792_01824++screenExample100000Rows01824_01856
theorem screenExample100000Block01792_01856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01792 screenExample100000Boundary01856 screenExample100000Rows01792_01856 :=
  screenExample100000Block01792_01824.append screenExample100000Block01824_01856

def screenExample100000Rows01856_01920 : List CellEndpoint := screenExample100000Rows01856_01888++screenExample100000Rows01888_01920
theorem screenExample100000Block01856_01920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01856 screenExample100000Boundary01920 screenExample100000Rows01856_01920 :=
  screenExample100000Block01856_01888.append screenExample100000Block01888_01920

def screenExample100000Rows01792_01920 : List CellEndpoint := screenExample100000Rows01792_01856++screenExample100000Rows01856_01920
theorem screenExample100000Block01792_01920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01792 screenExample100000Boundary01920 screenExample100000Rows01792_01920 :=
  screenExample100000Block01792_01856.append screenExample100000Block01856_01920

def screenExample100000Rows01920_01984 : List CellEndpoint := screenExample100000Rows01920_01952++screenExample100000Rows01952_01984
theorem screenExample100000Block01920_01984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01920 screenExample100000Boundary01984 screenExample100000Rows01920_01984 :=
  screenExample100000Block01920_01952.append screenExample100000Block01952_01984

def screenExample100000Rows01984_02048 : List CellEndpoint := screenExample100000Rows01984_02016++screenExample100000Rows02016_02048
theorem screenExample100000Block01984_02048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01984 screenExample100000Boundary02048 screenExample100000Rows01984_02048 :=
  screenExample100000Block01984_02016.append screenExample100000Block02016_02048

def screenExample100000Rows01920_02048 : List CellEndpoint := screenExample100000Rows01920_01984++screenExample100000Rows01984_02048
theorem screenExample100000Block01920_02048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01920 screenExample100000Boundary02048 screenExample100000Rows01920_02048 :=
  screenExample100000Block01920_01984.append screenExample100000Block01984_02048

def screenExample100000Rows01792_02048 : List CellEndpoint := screenExample100000Rows01792_01920++screenExample100000Rows01920_02048
theorem screenExample100000Block01792_02048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01792 screenExample100000Boundary02048 screenExample100000Rows01792_02048 :=
  screenExample100000Block01792_01920.append screenExample100000Block01920_02048

end V8.RealModel.ScreenGrid
