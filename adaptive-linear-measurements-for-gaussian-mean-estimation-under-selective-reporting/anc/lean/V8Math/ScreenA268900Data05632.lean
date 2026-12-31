import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows05632_05664 : List CellEndpoint := [
  ⟨3841303,4103049⟩,
  ⟨3841216,4102967⟩,
  ⟨3841128,4102885⟩,
  ⟨3841041,4102803⟩,
  ⟨3840954,4102721⟩,
  ⟨3840867,4102639⟩,
  ⟨3840780,4102556⟩,
  ⟨3840693,4102474⟩,
  ⟨3840606,4102392⟩,
  ⟨3840519,4102310⟩,
  ⟨3840432,4102228⟩,
  ⟨3840345,4102146⟩,
  ⟨3840257,4102064⟩,
  ⟨3840170,4101982⟩,
  ⟨3840083,4101901⟩,
  ⟨3839996,4101819⟩,
  ⟨3839909,4101737⟩,
  ⟨3839823,4101655⟩,
  ⟨3839736,4101573⟩,
  ⟨3839649,4101491⟩,
  ⟨3839562,4101409⟩,
  ⟨3839475,4101327⟩,
  ⟨3839388,4101245⟩,
  ⟨3839301,4101164⟩,
  ⟨3839214,4101082⟩,
  ⟨3839127,4101000⟩,
  ⟨3839040,4100918⟩,
  ⟨3838954,4100836⟩,
  ⟨3838867,4100755⟩,
  ⟨3838780,4100673⟩,
  ⟨3838693,4100591⟩,
  ⟨3838606,4100509⟩
]

theorem screenA268900Block05632_05664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05632 screenA268900Boundary05664 screenA268900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5632 screenA268900Rows05632_05664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05664_05696 : List CellEndpoint := [
  ⟨3838520,4100428⟩,
  ⟨3838433,4100346⟩,
  ⟨3838346,4100264⟩,
  ⟨3838260,4100183⟩,
  ⟨3838173,4100101⟩,
  ⟨3838086,4100019⟩,
  ⟨3837999,4099938⟩,
  ⟨3837913,4099856⟩,
  ⟨3837826,4099774⟩,
  ⟨3837739,4099693⟩,
  ⟨3837653,4099611⟩,
  ⟨3837566,4099530⟩,
  ⟨3837480,4099448⟩,
  ⟨3837393,4099366⟩,
  ⟨3837307,4099285⟩,
  ⟨3837220,4099203⟩,
  ⟨3837133,4099122⟩,
  ⟨3837047,4099040⟩,
  ⟨3836960,4098959⟩,
  ⟨3836874,4098877⟩,
  ⟨3836787,4098796⟩,
  ⟨3836701,4098715⟩,
  ⟨3836614,4098633⟩,
  ⟨3836528,4098552⟩,
  ⟨3836442,4098470⟩,
  ⟨3836355,4098389⟩,
  ⟨3836269,4098307⟩,
  ⟨3836182,4098226⟩,
  ⟨3836096,4098145⟩,
  ⟨3836010,4098063⟩,
  ⟨3835923,4097982⟩,
  ⟨3835837,4097901⟩
]

theorem screenA268900Block05664_05696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05664 screenA268900Boundary05696 screenA268900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5664 screenA268900Rows05664_05696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05696_05728 : List CellEndpoint := [
  ⟨3835751,4097819⟩,
  ⟨3835664,4097738⟩,
  ⟨3835578,4097657⟩,
  ⟨3835492,4097576⟩,
  ⟨3835405,4097494⟩,
  ⟨3835319,4097413⟩,
  ⟨3835233,4097332⟩,
  ⟨3835147,4097251⟩,
  ⟨3835060,4097169⟩,
  ⟨3834974,4097088⟩,
  ⟨3834888,4097007⟩,
  ⟨3834802,4096926⟩,
  ⟨3834716,4096845⟩,
  ⟨3834630,4096764⟩,
  ⟨3834543,4096683⟩,
  ⟨3834457,4096601⟩,
  ⟨3834371,4096520⟩,
  ⟨3834285,4096439⟩,
  ⟨3834199,4096358⟩,
  ⟨3834113,4096277⟩,
  ⟨3834027,4096196⟩,
  ⟨3833941,4096115⟩,
  ⟨3833855,4096034⟩,
  ⟨3833769,4095953⟩,
  ⟨3833683,4095872⟩,
  ⟨3833597,4095791⟩,
  ⟨3833511,4095710⟩,
  ⟨3833425,4095629⟩,
  ⟨3833339,4095548⟩,
  ⟨3833253,4095467⟩,
  ⟨3833167,4095386⟩,
  ⟨3833081,4095305⟩
]

theorem screenA268900Block05696_05728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05696 screenA268900Boundary05728 screenA268900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5696 screenA268900Rows05696_05728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05728_05760 : List CellEndpoint := [
  ⟨3832995,4095224⟩,
  ⟨3832909,4095144⟩,
  ⟨3832823,4095063⟩,
  ⟨3832737,4094982⟩,
  ⟨3832652,4094901⟩,
  ⟨3832566,4094820⟩,
  ⟨3832480,4094739⟩,
  ⟨3832394,4094659⟩,
  ⟨3832308,4094578⟩,
  ⟨3832223,4094497⟩,
  ⟨3832137,4094416⟩,
  ⟨3832051,4094335⟩,
  ⟨3831965,4094255⟩,
  ⟨3831880,4094174⟩,
  ⟨3831794,4094093⟩,
  ⟨3831708,4094013⟩,
  ⟨3831622,4093932⟩,
  ⟨3831537,4093851⟩,
  ⟨3831451,4093770⟩,
  ⟨3831365,4093690⟩,
  ⟨3831280,4093609⟩,
  ⟨3831194,4093529⟩,
  ⟨3831109,4093448⟩,
  ⟨3831023,4093367⟩,
  ⟨3830937,4093287⟩,
  ⟨3830852,4093206⟩,
  ⟨3830766,4093126⟩,
  ⟨3830681,4093045⟩,
  ⟨3830595,4092964⟩,
  ⟨3830510,4092884⟩,
  ⟨3830424,4092803⟩,
  ⟨3830339,4092723⟩
]

theorem screenA268900Block05728_05760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05728 screenA268900Boundary05760 screenA268900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5728 screenA268900Rows05728_05760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05760_05792 : List CellEndpoint := [
  ⟨3830253,4092642⟩,
  ⟨3830168,4092562⟩,
  ⟨3830082,4092481⟩,
  ⟨3829997,4092401⟩,
  ⟨3829911,4092321⟩,
  ⟨3829826,4092240⟩,
  ⟨3829740,4092160⟩,
  ⟨3829655,4092079⟩,
  ⟨3829570,4091999⟩,
  ⟨3829484,4091919⟩,
  ⟨3829399,4091838⟩,
  ⟨3829314,4091758⟩,
  ⟨3829228,4091677⟩,
  ⟨3829143,4091597⟩,
  ⟨3829058,4091517⟩,
  ⟨3828972,4091437⟩,
  ⟨3828887,4091356⟩,
  ⟨3828802,4091276⟩,
  ⟨3828717,4091196⟩,
  ⟨3828631,4091115⟩,
  ⟨3828546,4091035⟩,
  ⟨3828461,4090955⟩,
  ⟨3828376,4090875⟩,
  ⟨3828291,4090795⟩,
  ⟨3828205,4090714⟩,
  ⟨3828120,4090634⟩,
  ⟨3828035,4090554⟩,
  ⟨3827950,4090474⟩,
  ⟨3827865,4090394⟩,
  ⟨3827780,4090314⟩,
  ⟨3827695,4090233⟩,
  ⟨3827610,4090153⟩
]

theorem screenA268900Block05760_05792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05760 screenA268900Boundary05792 screenA268900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5760 screenA268900Rows05760_05792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05792_05824 : List CellEndpoint := [
  ⟨3827524,4090073⟩,
  ⟨3827439,4089993⟩,
  ⟨3827354,4089913⟩,
  ⟨3827269,4089833⟩,
  ⟨3827184,4089753⟩,
  ⟨3827099,4089673⟩,
  ⟨3827014,4089593⟩,
  ⟨3826929,4089513⟩,
  ⟨3826844,4089433⟩,
  ⟨3826759,4089353⟩,
  ⟨3826674,4089273⟩,
  ⟨3826590,4089193⟩,
  ⟨3826505,4089113⟩,
  ⟨3826420,4089033⟩,
  ⟨3826335,4088953⟩,
  ⟨3826250,4088873⟩,
  ⟨3826165,4088793⟩,
  ⟨3826080,4088714⟩,
  ⟨3825995,4088634⟩,
  ⟨3825911,4088554⟩,
  ⟨3825826,4088474⟩,
  ⟨3825741,4088394⟩,
  ⟨3825656,4088314⟩,
  ⟨3825571,4088234⟩,
  ⟨3825487,4088155⟩,
  ⟨3825402,4088075⟩,
  ⟨3825317,4087995⟩,
  ⟨3825232,4087915⟩,
  ⟨3825148,4087836⟩,
  ⟨3825063,4087756⟩,
  ⟨3824978,4087676⟩,
  ⟨3824894,4087596⟩
]

theorem screenA268900Block05792_05824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05792 screenA268900Boundary05824 screenA268900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5792 screenA268900Rows05792_05824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05824_05856 : List CellEndpoint := [
  ⟨3824809,4087517⟩,
  ⟨3824724,4087437⟩,
  ⟨3824640,4087357⟩,
  ⟨3824555,4087278⟩,
  ⟨3824471,4087198⟩,
  ⟨3824386,4087118⟩,
  ⟨3824301,4087039⟩,
  ⟨3824217,4086959⟩,
  ⟨3824132,4086880⟩,
  ⟨3824048,4086800⟩,
  ⟨3823963,4086720⟩,
  ⟨3823879,4086641⟩,
  ⟨3823794,4086561⟩,
  ⟨3823710,4086482⟩,
  ⟨3823625,4086402⟩,
  ⟨3823541,4086323⟩,
  ⟨3823456,4086243⟩,
  ⟨3823372,4086164⟩,
  ⟨3823287,4086084⟩,
  ⟨3823203,4086005⟩,
  ⟨3823119,4085925⟩,
  ⟨3823034,4085846⟩,
  ⟨3822950,4085766⟩,
  ⟨3822865,4085687⟩,
  ⟨3822781,4085608⟩,
  ⟨3822697,4085528⟩,
  ⟨3822612,4085449⟩,
  ⟨3822528,4085369⟩,
  ⟨3822444,4085290⟩,
  ⟨3822360,4085211⟩,
  ⟨3822275,4085131⟩,
  ⟨3822191,4085052⟩
]

theorem screenA268900Block05824_05856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05824 screenA268900Boundary05856 screenA268900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5824 screenA268900Rows05824_05856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05856_05888 : List CellEndpoint := [
  ⟨3822107,4084973⟩,
  ⟨3822023,4084894⟩,
  ⟨3821938,4084814⟩,
  ⟨3821854,4084735⟩,
  ⟨3821770,4084656⟩,
  ⟨3821686,4084576⟩,
  ⟨3821602,4084497⟩,
  ⟨3821517,4084418⟩,
  ⟨3821433,4084339⟩,
  ⟨3821349,4084260⟩,
  ⟨3821265,4084180⟩,
  ⟨3821181,4084101⟩,
  ⟨3821097,4084022⟩,
  ⟨3821013,4083943⟩,
  ⟨3820929,4083864⟩,
  ⟨3820845,4083785⟩,
  ⟨3820760,4083706⟩,
  ⟨3820676,4083626⟩,
  ⟨3820592,4083547⟩,
  ⟨3820508,4083468⟩,
  ⟨3820424,4083389⟩,
  ⟨3820340,4083310⟩,
  ⟨3820256,4083231⟩,
  ⟨3820172,4083152⟩,
  ⟨3820089,4083073⟩,
  ⟨3820005,4082994⟩,
  ⟨3819921,4082915⟩,
  ⟨3819837,4082836⟩,
  ⟨3819753,4082757⟩,
  ⟨3819669,4082678⟩,
  ⟨3819585,4082599⟩,
  ⟨3819501,4082520⟩
]

theorem screenA268900Block05856_05888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05856 screenA268900Boundary05888 screenA268900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5856 screenA268900Rows05856_05888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05632_05696 : List CellEndpoint := screenA268900Rows05632_05664++screenA268900Rows05664_05696
theorem screenA268900Block05632_05696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05632 screenA268900Boundary05696 screenA268900Rows05632_05696 :=
  screenA268900Block05632_05664.append screenA268900Block05664_05696

def screenA268900Rows05696_05760 : List CellEndpoint := screenA268900Rows05696_05728++screenA268900Rows05728_05760
theorem screenA268900Block05696_05760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05696 screenA268900Boundary05760 screenA268900Rows05696_05760 :=
  screenA268900Block05696_05728.append screenA268900Block05728_05760

def screenA268900Rows05632_05760 : List CellEndpoint := screenA268900Rows05632_05696++screenA268900Rows05696_05760
theorem screenA268900Block05632_05760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05632 screenA268900Boundary05760 screenA268900Rows05632_05760 :=
  screenA268900Block05632_05696.append screenA268900Block05696_05760

def screenA268900Rows05760_05824 : List CellEndpoint := screenA268900Rows05760_05792++screenA268900Rows05792_05824
theorem screenA268900Block05760_05824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05760 screenA268900Boundary05824 screenA268900Rows05760_05824 :=
  screenA268900Block05760_05792.append screenA268900Block05792_05824

def screenA268900Rows05824_05888 : List CellEndpoint := screenA268900Rows05824_05856++screenA268900Rows05856_05888
theorem screenA268900Block05824_05888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05824 screenA268900Boundary05888 screenA268900Rows05824_05888 :=
  screenA268900Block05824_05856.append screenA268900Block05856_05888

def screenA268900Rows05760_05888 : List CellEndpoint := screenA268900Rows05760_05824++screenA268900Rows05824_05888
theorem screenA268900Block05760_05888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05760 screenA268900Boundary05888 screenA268900Rows05760_05888 :=
  screenA268900Block05760_05824.append screenA268900Block05824_05888

def screenA268900Rows05632_05888 : List CellEndpoint := screenA268900Rows05632_05760++screenA268900Rows05760_05888
theorem screenA268900Block05632_05888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05632 screenA268900Boundary05888 screenA268900Rows05632_05888 :=
  screenA268900Block05632_05760.append screenA268900Block05760_05888

end V8.RealModel.ScreenGrid
