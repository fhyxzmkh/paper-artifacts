import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows07680_07712 : List CellEndpoint := [
  ⟨3410477,3700513⟩,
  ⟨3410405,3700447⟩,
  ⟨3410333,3700381⟩,
  ⟨3410262,3700315⟩,
  ⟨3410190,3700249⟩,
  ⟨3410118,3700183⟩,
  ⟨3410046,3700117⟩,
  ⟨3409975,3700051⟩,
  ⟨3409903,3699985⟩,
  ⟨3409831,3699919⟩,
  ⟨3409760,3699853⟩,
  ⟨3409688,3699787⟩,
  ⟨3409616,3699721⟩,
  ⟨3409545,3699655⟩,
  ⟨3409473,3699589⟩,
  ⟨3409401,3699523⟩,
  ⟨3409330,3699457⟩,
  ⟨3409258,3699391⟩,
  ⟨3409186,3699325⟩,
  ⟨3409115,3699259⟩,
  ⟨3409043,3699193⟩,
  ⟨3408971,3699127⟩,
  ⟨3408900,3699061⟩,
  ⟨3408828,3698995⟩,
  ⟨3408756,3698930⟩,
  ⟨3408685,3698864⟩,
  ⟨3408613,3698798⟩,
  ⟨3408542,3698732⟩,
  ⟨3408470,3698666⟩,
  ⟨3408399,3698600⟩,
  ⟨3408327,3698534⟩,
  ⟨3408255,3698468⟩
]

theorem screenExample100000Block07680_07712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07680 screenExample100000Boundary07712 screenExample100000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7680 screenExample100000Rows07680_07712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07712_07744 : List CellEndpoint := [
  ⟨3408184,3698403⟩,
  ⟨3408112,3698337⟩,
  ⟨3408041,3698271⟩,
  ⟨3407969,3698205⟩,
  ⟨3407898,3698139⟩,
  ⟨3407826,3698074⟩,
  ⟨3407755,3698008⟩,
  ⟨3407683,3697942⟩,
  ⟨3407612,3697876⟩,
  ⟨3407540,3697810⟩,
  ⟨3407469,3697745⟩,
  ⟨3407397,3697679⟩,
  ⟨3407326,3697613⟩,
  ⟨3407255,3697547⟩,
  ⟨3407183,3697482⟩,
  ⟨3407112,3697416⟩,
  ⟨3407040,3697350⟩,
  ⟨3406969,3697284⟩,
  ⟨3406897,3697219⟩,
  ⟨3406826,3697153⟩,
  ⟨3406755,3697087⟩,
  ⟨3406683,3697022⟩,
  ⟨3406612,3696956⟩,
  ⟨3406541,3696890⟩,
  ⟨3406469,3696825⟩,
  ⟨3406398,3696759⟩,
  ⟨3406326,3696693⟩,
  ⟨3406255,3696628⟩,
  ⟨3406184,3696562⟩,
  ⟨3406112,3696496⟩,
  ⟨3406041,3696431⟩,
  ⟨3405970,3696365⟩
]

theorem screenExample100000Block07712_07744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07712 screenExample100000Boundary07744 screenExample100000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7712 screenExample100000Rows07712_07744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07744_07776 : List CellEndpoint := [
  ⟨3405899,3696300⟩,
  ⟨3405827,3696234⟩,
  ⟨3405756,3696168⟩,
  ⟨3405685,3696103⟩,
  ⟨3405613,3696037⟩,
  ⟨3405542,3695972⟩,
  ⟨3405471,3695906⟩,
  ⟨3405400,3695841⟩,
  ⟨3405328,3695775⟩,
  ⟨3405257,3695709⟩,
  ⟨3405186,3695644⟩,
  ⟨3405115,3695578⟩,
  ⟨3405043,3695513⟩,
  ⟨3404972,3695447⟩,
  ⟨3404901,3695382⟩,
  ⟨3404830,3695316⟩,
  ⟨3404759,3695251⟩,
  ⟨3404687,3695185⟩,
  ⟨3404616,3695120⟩,
  ⟨3404545,3695055⟩,
  ⟨3404474,3694989⟩,
  ⟨3404403,3694924⟩,
  ⟨3404332,3694858⟩,
  ⟨3404261,3694793⟩,
  ⟨3404189,3694727⟩,
  ⟨3404118,3694662⟩,
  ⟨3404047,3694596⟩,
  ⟨3403976,3694531⟩,
  ⟨3403905,3694466⟩,
  ⟨3403834,3694400⟩,
  ⟨3403763,3694335⟩,
  ⟨3403692,3694270⟩
]

theorem screenExample100000Block07744_07776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07744 screenExample100000Boundary07776 screenExample100000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7744 screenExample100000Rows07744_07776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07776_07808 : List CellEndpoint := [
  ⟨3403621,3694204⟩,
  ⟨3403550,3694139⟩,
  ⟨3403479,3694073⟩,
  ⟨3403408,3694008⟩,
  ⟨3403337,3693943⟩,
  ⟨3403266,3693877⟩,
  ⟨3403194,3693812⟩,
  ⟨3403123,3693747⟩,
  ⟨3403052,3693682⟩,
  ⟨3402981,3693616⟩,
  ⟨3402910,3693551⟩,
  ⟨3402840,3693486⟩,
  ⟨3402769,3693420⟩,
  ⟨3402698,3693355⟩,
  ⟨3402627,3693290⟩,
  ⟨3402556,3693225⟩,
  ⟨3402485,3693159⟩,
  ⟨3402414,3693094⟩,
  ⟨3402343,3693029⟩,
  ⟨3402272,3692964⟩,
  ⟨3402201,3692898⟩,
  ⟨3402130,3692833⟩,
  ⟨3402059,3692768⟩,
  ⟨3401988,3692703⟩,
  ⟨3401917,3692638⟩,
  ⟨3401847,3692572⟩,
  ⟨3401776,3692507⟩,
  ⟨3401705,3692442⟩,
  ⟨3401634,3692377⟩,
  ⟨3401563,3692312⟩,
  ⟨3401492,3692247⟩,
  ⟨3401421,3692181⟩
]

theorem screenExample100000Block07776_07808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07776 screenExample100000Boundary07808 screenExample100000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7776 screenExample100000Rows07776_07808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07808_07840 : List CellEndpoint := [
  ⟨3401351,3692116⟩,
  ⟨3401280,3692051⟩,
  ⟨3401209,3691986⟩,
  ⟨3401138,3691921⟩,
  ⟨3401067,3691856⟩,
  ⟨3400997,3691791⟩,
  ⟨3400926,3691726⟩,
  ⟨3400855,3691661⟩,
  ⟨3400784,3691596⟩,
  ⟨3400713,3691530⟩,
  ⟨3400643,3691465⟩,
  ⟨3400572,3691400⟩,
  ⟨3400501,3691335⟩,
  ⟨3400431,3691270⟩,
  ⟨3400360,3691205⟩,
  ⟨3400289,3691140⟩,
  ⟨3400218,3691075⟩,
  ⟨3400148,3691010⟩,
  ⟨3400077,3690945⟩,
  ⟨3400006,3690880⟩,
  ⟨3399936,3690815⟩,
  ⟨3399865,3690750⟩,
  ⟨3399794,3690685⟩,
  ⟨3399724,3690620⟩,
  ⟨3399653,3690555⟩,
  ⟨3399582,3690490⟩,
  ⟨3399512,3690425⟩,
  ⟨3399441,3690361⟩,
  ⟨3399370,3690296⟩,
  ⟨3399300,3690231⟩,
  ⟨3399229,3690166⟩,
  ⟨3399159,3690101⟩
]

theorem screenExample100000Block07808_07840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07808 screenExample100000Boundary07840 screenExample100000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7808 screenExample100000Rows07808_07840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07840_07872 : List CellEndpoint := [
  ⟨3399088,3690036⟩,
  ⟨3399017,3689971⟩,
  ⟨3398947,3689906⟩,
  ⟨3398876,3689841⟩,
  ⟨3398806,3689776⟩,
  ⟨3398735,3689712⟩,
  ⟨3398665,3689647⟩,
  ⟨3398594,3689582⟩,
  ⟨3398524,3689517⟩,
  ⟨3398453,3689452⟩,
  ⟨3398382,3689387⟩,
  ⟨3398312,3689323⟩,
  ⟨3398241,3689258⟩,
  ⟨3398171,3689193⟩,
  ⟨3398100,3689128⟩,
  ⟨3398030,3689063⟩,
  ⟨3397959,3688999⟩,
  ⟨3397889,3688934⟩,
  ⟨3397819,3688869⟩,
  ⟨3397748,3688804⟩,
  ⟨3397678,3688740⟩,
  ⟨3397607,3688675⟩,
  ⟨3397537,3688610⟩,
  ⟨3397466,3688545⟩,
  ⟨3397396,3688481⟩,
  ⟨3397325,3688416⟩,
  ⟨3397255,3688351⟩,
  ⟨3397185,3688286⟩,
  ⟨3397114,3688222⟩,
  ⟨3397044,3688157⟩,
  ⟨3396973,3688092⟩,
  ⟨3396903,3688028⟩
]

theorem screenExample100000Block07840_07872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07840 screenExample100000Boundary07872 screenExample100000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7840 screenExample100000Rows07840_07872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07872_07904 : List CellEndpoint := [
  ⟨3396833,3687963⟩,
  ⟨3396762,3687898⟩,
  ⟨3396692,3687834⟩,
  ⟨3396622,3687769⟩,
  ⟨3396551,3687704⟩,
  ⟨3396481,3687640⟩,
  ⟨3396411,3687575⟩,
  ⟨3396340,3687511⟩,
  ⟨3396270,3687446⟩,
  ⟨3396200,3687381⟩,
  ⟨3396130,3687317⟩,
  ⟨3396059,3687252⟩,
  ⟨3395989,3687188⟩,
  ⟨3395919,3687123⟩,
  ⟨3395848,3687058⟩,
  ⟨3395778,3686994⟩,
  ⟨3395708,3686929⟩,
  ⟨3395638,3686865⟩,
  ⟨3395568,3686800⟩,
  ⟨3395497,3686736⟩,
  ⟨3395427,3686671⟩,
  ⟨3395357,3686607⟩,
  ⟨3395287,3686542⟩,
  ⟨3395216,3686478⟩,
  ⟨3395146,3686413⟩,
  ⟨3395076,3686349⟩,
  ⟨3395006,3686284⟩,
  ⟨3394936,3686220⟩,
  ⟨3394866,3686155⟩,
  ⟨3394795,3686091⟩,
  ⟨3394725,3686026⟩,
  ⟨3394655,3685962⟩
]

theorem screenExample100000Block07872_07904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07872 screenExample100000Boundary07904 screenExample100000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7872 screenExample100000Rows07872_07904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07904_07936 : List CellEndpoint := [
  ⟨3394585,3685898⟩,
  ⟨3394515,3685833⟩,
  ⟨3394445,3685769⟩,
  ⟨3394375,3685704⟩,
  ⟨3394305,3685640⟩,
  ⟨3394234,3685575⟩,
  ⟨3394164,3685511⟩,
  ⟨3394094,3685447⟩,
  ⟨3394024,3685382⟩,
  ⟨3393954,3685318⟩,
  ⟨3393884,3685254⟩,
  ⟨3393814,3685189⟩,
  ⟨3393744,3685125⟩,
  ⟨3393674,3685060⟩,
  ⟨3393604,3684996⟩,
  ⟨3393534,3684932⟩,
  ⟨3393464,3684867⟩,
  ⟨3393394,3684803⟩,
  ⟨3393324,3684739⟩,
  ⟨3393254,3684675⟩,
  ⟨3393184,3684610⟩,
  ⟨3393114,3684546⟩,
  ⟨3393044,3684482⟩,
  ⟨3392974,3684417⟩,
  ⟨3392904,3684353⟩,
  ⟨3392834,3684289⟩,
  ⟨3392764,3684225⟩,
  ⟨3392694,3684160⟩,
  ⟨3392624,3684096⟩,
  ⟨3392554,3684032⟩,
  ⟨3392484,3683968⟩,
  ⟨3392415,3683904⟩
]

theorem screenExample100000Block07904_07936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07904 screenExample100000Boundary07936 screenExample100000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7904 screenExample100000Rows07904_07936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07680_07744 : List CellEndpoint := screenExample100000Rows07680_07712++screenExample100000Rows07712_07744
theorem screenExample100000Block07680_07744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07680 screenExample100000Boundary07744 screenExample100000Rows07680_07744 :=
  screenExample100000Block07680_07712.append screenExample100000Block07712_07744

def screenExample100000Rows07744_07808 : List CellEndpoint := screenExample100000Rows07744_07776++screenExample100000Rows07776_07808
theorem screenExample100000Block07744_07808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07744 screenExample100000Boundary07808 screenExample100000Rows07744_07808 :=
  screenExample100000Block07744_07776.append screenExample100000Block07776_07808

def screenExample100000Rows07680_07808 : List CellEndpoint := screenExample100000Rows07680_07744++screenExample100000Rows07744_07808
theorem screenExample100000Block07680_07808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07680 screenExample100000Boundary07808 screenExample100000Rows07680_07808 :=
  screenExample100000Block07680_07744.append screenExample100000Block07744_07808

def screenExample100000Rows07808_07872 : List CellEndpoint := screenExample100000Rows07808_07840++screenExample100000Rows07840_07872
theorem screenExample100000Block07808_07872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07808 screenExample100000Boundary07872 screenExample100000Rows07808_07872 :=
  screenExample100000Block07808_07840.append screenExample100000Block07840_07872

def screenExample100000Rows07872_07936 : List CellEndpoint := screenExample100000Rows07872_07904++screenExample100000Rows07904_07936
theorem screenExample100000Block07872_07936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07872 screenExample100000Boundary07936 screenExample100000Rows07872_07936 :=
  screenExample100000Block07872_07904.append screenExample100000Block07904_07936

def screenExample100000Rows07808_07936 : List CellEndpoint := screenExample100000Rows07808_07872++screenExample100000Rows07872_07936
theorem screenExample100000Block07808_07936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07808 screenExample100000Boundary07936 screenExample100000Rows07808_07936 :=
  screenExample100000Block07808_07872.append screenExample100000Block07872_07936

def screenExample100000Rows07680_07936 : List CellEndpoint := screenExample100000Rows07680_07808++screenExample100000Rows07808_07936
theorem screenExample100000Block07680_07936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07680 screenExample100000Boundary07936 screenExample100000Rows07680_07936 :=
  screenExample100000Block07680_07808.append screenExample100000Block07808_07936

end V8.RealModel.ScreenGrid
